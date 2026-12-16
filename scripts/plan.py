#!/usr/bin/env python3
"""Read-only dispatcher, except for the explicit render command. Python 3.9+."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PLAN = ROOT / "plan"
INDEX = ROOT / "docs/work-packages.md"
LANES = {
    "inputs": "Source interfaces and the KSZ model",
    "lattice": "Lattice estimates and tightness",
    "reference": "Reference landscape",
    "comparison": "Copies, drift and one-sided comparison",
    "assembly": "Finite sources, assembly and review",
}
FIELDS = {"id", "title", "source", "start", "needs", "deliver", "check"}
ID = r"(?:IN|LAT|REF|CMP|FIN|END)-[0-9]{2}"


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def modules():
    return {".".join(p.relative_to(ROOT / "Lean").with_suffix("").parts): p
            for p in (ROOT / "Lean/KSZ").rglob("*.lean")}


def check_inputs():
    source = read(PLAN / "source.json")
    pins = {"ksz.tex", "Lean/lean-toolchain", "Lean/lake-manifest.json", "Lean/lakefile.toml"}
    require(pins == set(source["sha256"]), "Missing source or toolchain pin")
    for name, expected in source["sha256"].items():
        actual = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        require(actual == expected, f"{name} changed ({actual}). Review and update plan/source.json separately.")
    require(("\\label{" + source["target"] + "}") in (ROOT / "ksz.tex").read_text(),
            "Headline manuscript label missing")
    return source


def validate(rows, names, final):
    tasks = {}
    for task in rows:
        key = task["id"]
        require(set(task) == FIELDS and re.fullmatch(ID, key), f"Invalid package {key}")
        require(key not in tasks, f"Duplicate ID {key}")
        for field in FIELDS - {"start", "needs"}:
            require(isinstance(task[field], str) and task[field].strip(), f"{key}: empty {field}")
        for field in ("start", "needs"):
            items = task[field]
            require(isinstance(items, list) and len(items) == len(set(items)), f"{key}: invalid {field}")
        require(task["start"], f"{key}: missing reading list")
        for mod in task["start"]:
            require("KSZ." + mod in names, f"{key}: unknown KSZ.{mod}")
        tasks[key] = task

    visited = set()

    def visit(key, path):
        require(key in tasks, f"Unknown dependency {key} via {path}")
        require(key not in path, f"Cycle through {key} via {path}")
        if key not in visited:
            for dep in tasks[key]["needs"]:
                visit(dep, path + [key])
            visited.add(key)

    visit(final, [])
    require(visited == set(tasks), f"No path to {final} from {sorted(set(tasks) - visited)}")
    return tasks


def records(tasks, names):
    landed = {}
    for path in sorted((PLAN / "landed").glob("*.json")):
        key, record = path.stem, read(path)
        require(key in tasks, f"Unknown result {key}")
        require(set(record) == {"module", "exports", "review"}, f"Invalid result for {key}")
        require(record["module"] in names, f"{key}: module missing")
        if key == "END-99":
            require((ROOT / owner(key)).is_file(), "Missing release review")
        else:
            require(record["module"] == work_module(key), f"{key}: expected {work_module(key)}")
        exports = record["exports"]
        require(isinstance(exports, list) and exports and len(exports) == len(set(exports)) and
                all(re.fullmatch(r"[\w'.₀-₉]+", name) for name in exports), f"{key}: invalid exports")
        require(isinstance(record["review"], str) and record["review"].strip(), f"{key}: review missing")
        landed[key] = record
    for key in landed:
        missing = set(tasks[key]["needs"]) - landed.keys()
        require(not missing, f"{key}: unrecorded dependencies {sorted(missing)}")
    if "END-99" in landed:
        for field in ("module", "exports"):
            require(landed["END-99"][field] == landed["END-04"][field],
                    f"Release review must cover END-04 {field}")
    return landed


def load():
    source, names = check_inputs(), modules()
    lanes = {lane: read(PLAN / f"{lane}.json") for lane in LANES}
    tasks = validate([row for rows in lanes.values() for row in rows], names, source["final"])
    require(set(source["external"]) <= tasks.keys(), "Unknown external boundary")
    return lanes, tasks, records(tasks, names)


def work_module(key):
    return "KSZ.Work." + key.replace("-", "")


def owner(key):
    if key == "END-99":
        return "docs/release-review.md"
    return "Lean/" + work_module(key).replace(".", "/") + ".lean"


def ready(tasks, landed):
    return [k for k, row in tasks.items() if k not in landed and set(row["needs"]) <= landed.keys()]


def claims():
    # A GitHub read failure must never masquerade as an empty queue.
    held = {}
    for kind in ("issue", "pr"):
        cmd = ["gh", kind, "list", "--repo", "EvSorensen/DL-convergence-generalized-lattice-models",
               "--state", "open", "--limit", "1000", "--json", "title,url"]
        items = json.loads(subprocess.check_output(cmd, cwd=ROOT, text=True))
        require(len(items) < 1000, f"Too many open {kind}s for a complete query")
        for item in items:
            for key in re.findall(r"\[(" + ID + r")\]", item["title"]):
                held.setdefault(key, []).append(item["url"])
    return held


def brief(key, tasks, landed):
    require(key in tasks, f"Unknown package {key}")
    task = tasks[key]
    base = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    print(f'[{key}] {task["title"]}\nCheckout: {base}\nSource: {task["source"]}')
    print("Read AGENTS.md, Lean/GOAL.md and", ", ".join("KSZ." + m for m in task["start"]))
    print("Own:", owner(key))
    print("Dependencies:", ", ".join(task["needs"]) or "none")
    for dep in task["needs"]:
        if dep in landed:
            print(dep, landed[dep]["module"], *landed[dep]["exports"])
    missing = set(task["needs"]) - landed.keys()
    print("Status:", "recorded" if key in landed else
          "waiting for " + ", ".join(sorted(missing)) if missing else "check open issues and PRs before claiming")
    print("Deliver:", task["deliver"], "\nReview:", task["check"])
    print("Consumers:", ", ".join(k for k, row in tasks.items() if key in row["needs"]) or "release")
    print("Verify with python3 scripts/verify.py. Report the exact exports and remaining assumptions.")


def render(lanes):
    lines = ["# Work packages for Theorem 1.1", "",
             "<!-- Generated with python3 scripts/plan.py render -->",
             "This is the dependency map. [Coordination](../CONTRIBUTING.md) explains claims and handoffs.",
             "Run `python3 scripts/plan.py ready --github` for availability and "
             "`python3 scripts/plan.py show LAT-05` for a copyable brief.", "",
             "The module links are existing starting points. Each proposed file belongs to one package. "
             "A dash means no planned prerequisite. A record of completion belongs in "
             "`plan/landed/` after review, never in this generated index.", ""]
    lines += [f"- [{title}](#{lane})" for lane, title in LANES.items()]
    for lane, rows in lanes.items():
        lines.extend(["", f'<a id="{lane}"></a>', f"## {LANES[lane]}", "",
                      f"[Edit the package specifications](../plan/{lane}.json)", ""])
        for task in rows:
            key = task["id"]
            deps = ", ".join(f"[{d}](#{d.lower()})" for d in task["needs"]) or "—"
            refs = ", ".join(f"[{m}](../Lean/KSZ/{m.replace('.', '/')}.lean)" for m in task["start"])
            lines += [f'<a id="{key.lower()}"></a>', f'### {key} · {task["title"]}', "",
                      f'{task["source"]} · **Requires** {deps}', "",
                      task["deliver"], "", "**Review** — " + task["check"], "",
                      f"**Start** {refs}", "", f"**Own** `{owner(key)}`", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["check", "ready", "show", "render"])
    parser.add_argument("id", nargs="?")
    parser.add_argument("--github", action="store_true", help="filter ready tasks by open [ID] issues and PRs")
    args = parser.parse_args()
    lanes, tasks, landed = load()
    if args.command == "render":
        INDEX.write_text(render(lanes), encoding="utf-8")
    elif args.command == "check":
        require(INDEX.read_text(encoding="utf-8") == render(lanes), "Run python3 scripts/plan.py render")
        print(f"{len(tasks)} packages, {len(landed)} recorded, {len(ready(tasks, landed))} dependency-ready")
    elif args.command == "ready":
        held = claims() if args.github else {}
        print("Open issues and PRs filtered." if args.github else "Offline. Check GitHub claims before starting.")
        for key in ready(tasks, landed):
            if key not in held:
                print(f'{key:8} {tasks[key]["title"]}')
    else:
        require(args.id, "Use show PACKAGE-ID")
        brief(args.id, tasks, landed)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as err:
        sys.exit(f"Plan check failed: {err}")
