"""Build the optional integration with the same toolchain and Mathlib as KSZ."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
KSZ = ROOT.parent / "Lean"
UPSTREAM = "https://github.com/scottnarmstrong/KPZ-directed-landscape.git"
REVISION = "48c6307aa2e2bf69ff05e8c5f919656dcc924e3f"
SUBDIR = "contrib/DirectedLandscapeDOV"


def packages(path):
    pkgs = json.loads((path / "lake-manifest.json").read_text("utf-8"))["packages"]
    indexed = {p["name"]: p for p in pkgs}
    if len(indexed) != len(pkgs):
        raise SystemExit("Duplicate dependency name in manifest")
    return indexed


def check_pins():
    if (ROOT / "lean-toolchain").read_text("utf-8") != (KSZ / "lean-toolchain").read_text("utf-8"):
        raise SystemExit("Toolchain differs from the KSZ project")
    base, combined = packages(KSZ), packages(ROOT)
    if set(combined) != set(base) | {"ksz", "DirectedLandscapeDOV"}:
        raise SystemExit("Unexpected integration dependency list")
    for name, pkg in base.items():
        for field in ("type", "rev", "url", "subDir"):
            if combined[name].get(field) != pkg.get(field):
                raise SystemExit(f"KSZ pin differs for {name}.{field}")
    dov = combined["DirectedLandscapeDOV"]
    if (dov["type"], dov["url"], dov["rev"], dov["subDir"]) != ("git", UPSTREAM, REVISION, SUBDIR):
        raise SystemExit("Unexpected DOV dependency")
    local = combined["ksz"]
    if local["type"] != "path" or (ROOT / local["dir"]).resolve() != KSZ.resolve():
        raise SystemExit("KSZ must be the local Lean project")
    print(f"Checked {len(base)} original pins and DOV {REVISION}", flush=True)


def run(*args, cwd=ROOT):
    print("+", *args, flush=True)
    subprocess.run(args, cwd=cwd, check=True)


def check_checkouts():
    """Compare the compiler and the shared dependencies with the locked inputs."""
    version = (ROOT / "lean-toolchain").read_text("utf-8").strip().split(":v")[-1]
    result = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=ROOT, text=True)
    if not result.strip().startswith(f"Lean (version {version},"):
        raise SystemExit(f"Expected Lean {version}, got {result.strip()}")
    print(result.strip(), flush=True)
    for name, pkg in packages(KSZ).items():
        path = ROOT / ".lake" / "packages" / name
        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
        if rev != pkg["rev"]:
            raise SystemExit(f"Unexpected Git revision for {name}")
        changes = subprocess.check_output(
            ["git", "status", "--porcelain", "--untracked-files=normal"], cwd=path,
        )
        if changes:
            raise SystemExit(f"Local changes in {name} would invalidate the build")
    print("Checked the compiler and all shared dependency checkouts", flush=True)


def apply_port():
    """Apply only exact, reviewed changes to the disposable Lake dependency."""
    package = ROOT / ".lake" / "packages" / "DirectedLandscapeDOV"
    head = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=package, text=True
    ).strip()
    if head != REVISION:
        raise SystemExit("Unexpected checkout of DirectedLandscapeDOV")
    source = (package / SUBDIR).resolve()
    edits = json.loads((ROOT / "compatibility.json").read_text("utf-8"))
    # A local change to a different source would invalidate the comparison to DOV.
    modified = subprocess.check_output(
        ["git", "diff", "--no-renames", "--name-only", "-z", "HEAD", "--", SUBDIR],
        cwd=package,
    )
    untracked = subprocess.check_output(
        ["git", "ls-files", "--others", "--exclude-standard", "-z", "--", SUBDIR],
        cwd=package,
    )
    allowed = {f"{SUBDIR}/{name}" for name in edits}
    for item in (modified + untracked).decode("utf-8").split("\0"):
        if item and item not in allowed:
            raise SystemExit(f"Unexpected local change in {item}")
    pending = []
    for name, change in edits.items():
        target = (source / name).resolve()
        if source not in target.parents or target.suffix != ".lean":
            raise SystemExit(f"Invalid port path {name}")
        text = target.read_text("utf-8")
        digest = hashlib.sha256(text.encode()).hexdigest()
        if digest == change["result"]:
            continue
        if digest != change["sha256"]:
            raise SystemExit(f"Unexpected local content in {name}")
        lines = text.splitlines(keepends=True)
        for edit in reversed(change["edits"]):
            start = edit["line"] - 1
            stop = start + len(edit["before"].splitlines())
            if "".join(lines[start:stop]) != edit["before"]:
                raise SystemExit(f"Port context mismatch in {name}")
            lines[start:stop] = edit["after"].splitlines(keepends=True)
        output = "".join(lines).encode()
        if hashlib.sha256(output).hexdigest() != change["result"]:
            raise SystemExit(f"Port result mismatch in {name}")
        pending.append((target, output))
    for target, output in pending:
        target.write_bytes(output)
    print(f"Checked {len(edits)} Lean 4.36 compatibility patches", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    opts = parser.add_mutually_exclusive_group()
    opts.add_argument("--cache", action="store_true", help="fetch the pinned Mathlib cache")
    opts.add_argument("--pins", action="store_true", help="check only the dependency manifest")
    args = parser.parse_args()
    check_pins()
    if args.pins:
        return
    if args.cache:
        run("lake", "exe", "cache", "get")
    check_checkouts()
    apply_port()
    run("lake", "build", "KSZDOV")
    check_pins()
    run("lake", "env", "lean", "--run", "Audit.lean")
    run("lake", "env", "lean", "KSZDOV.lean")


if __name__ == "__main__":
    main()
