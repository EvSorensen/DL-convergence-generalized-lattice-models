#!/usr/bin/env python3
"""Build the pinned project and inspect its entire Lean declaration closure."""

import argparse
from pathlib import Path
import re
import subprocess
import sys

import plan

LEAN = plan.ROOT / "Lean"


def cache_imports(paths):
    # Current KSZ headers use a single import per line. Fall back to the full
    # cache for a top-level Mathlib import or an unrecognized header.
    modules = set()
    for path in paths:
        for line in path.read_text(encoding="utf-8").splitlines():
            match = re.match(r"^\s*(?:(?:public|meta|private|all)\s+)*import\s+(Mathlib[\w.]*)", line)
            if match:
                modules.add(match[1])
    return [] if "Mathlib" in modules else sorted(modules)


def run(*args, **kwargs):
    return subprocess.run(args, cwd=LEAN, check=True, text=True, **kwargs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="fetch the compiled mathlib imports first")
    parser.add_argument("--report", type=Path, help="write the current root #print axioms output to a new file")
    args = parser.parse_args()
    _, _, landed = plan.load()
    names = plan.modules()
    root = LEAN / "KSZ.lean"
    if args.cache:
        run("lake", "exe", "cache", "get", *cache_imports([*names.values(), root]))
    run("lake", "build", "+KSZ", *("+" + name for name in sorted(names)))
    # Use every file as a module root, including the sources added after the archive.
    exports = [f"@{record['module']}={name}" for record in landed.values() for name in record["exports"]]
    run("lake", "env", "lean", "--run", "../scripts/Audit.lean", "KSZ", *sorted(names), *exports)
    live = run("lake", "env", "lean", "KSZ.lean", stdout=subprocess.PIPE).stdout
    expected = re.findall(r"^#print axioms (\S+)", root.read_text(), re.M)
    actual = re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)", live)
    if not expected or sorted(expected) != sorted(actual):
        sys.exit("Incomplete root axiom report. Inspect 'lake env lean KSZ.lean' in Lean/.")
    if args.report:
        with args.report.open("x", encoding="utf-8") as output:
            output.write(live)
    print(f"Checked {len(names)} library modules and {len(actual)} root reports.")
    print("Inspect theorem parameters separately. This audit cannot discharge mathematical inputs.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as err:
        sys.exit(f"Verification failed: {err}")
