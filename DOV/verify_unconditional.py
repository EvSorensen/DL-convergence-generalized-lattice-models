"""Build and audit the paper-free proof using the original KSZ and DOV pins."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tomllib

import verify

ROOT = verify.ROOT
PIN = "8161c07f773f84cf28ac802f5cd94ade7542357f"
DOV_TREE = "5c56433dcf2f620086d6deb0e385e445797db342"
DIRS = ("lean/KPZDirectedLandscape", "identification/KPZIdentification")
CONFIG = "unconditional.toml"


def git(repo, *args):
    return subprocess.check_output(["git", "-c", "core.autocrlf=false", *args], cwd=repo)


def get_source():
    repo = ROOT / ".lake" / "landscape-source.git"
    if not repo.exists():
        verify.run("git", "init", "--bare", str(repo))
    if git(repo, "rev-parse", "--is-bare-repository").strip() != b"true":
        raise SystemExit("Expected a separate bare repository for the source snapshot")
    if subprocess.run(
        ["git", "cat-file", "-e", PIN + "^{commit}"], cwd=repo, stderr=subprocess.DEVNULL
    ).returncode:
        verify.run("git", "fetch", "--depth=1", "--no-tags", verify.UPSTREAM, PIN, cwd=repo)
    return repo


def digest(data):
    return hashlib.sha256(data).hexdigest()


def change_source(name, original, spec):
    if digest(original) != spec["sha256"]:
        raise SystemExit(f"Unexpected source at {name}")
    lines = original.decode("utf-8").splitlines(keepends=True)
    for edit in reversed(spec["edits"]):
        start = edit["line"] - 1
        stop = start + len(edit["before"].splitlines())
        if start < 0 or start > len(lines) or "".join(lines[start:stop]) != edit["before"]:
            raise SystemExit(f"Patch context mismatch at {name}:{start + 1}")
        lines[start:stop] = edit["after"].splitlines(keepends=True)
    result = "".join(lines).encode("utf-8")
    if digest(result) != spec["result"]:
        raise SystemExit(f"Patch result mismatch at {name}")
    return result


def prepare(repo, dest):
    """Read the committed sources directly. Never patch a collaborator's checkout."""
    if git(repo, "rev-parse", PIN + ":" + verify.SUBDIR).decode().strip() != DOV_TREE:
        raise SystemExit("The upstream construction has changed")
    edits = json.loads((ROOT / "landscape436.json").read_text("utf-8"))
    data = git(repo, "archive", "--format=tar", PIN, "LICENSE", *DIRS)
    outputs = {}
    with tarfile.open(fileobj=io.BytesIO(data)) as tree:
        for entry in tree:
            name = entry.name
            if not entry.isfile() or not (name.endswith(".lean") or name == "LICENSE"):
                continue
            if name != "LICENSE" and not name.startswith(tuple(d + "/" for d in DIRS)):
                raise SystemExit(f"Invalid snapshot entry {name}")
            source = tree.extractfile(entry).read().replace(b"\r\n", b"\n")
            if name in edits:
                if "/Frozen/" in name:
                    raise SystemExit(f"Cannot patch a frozen interface at {name}")
                source = change_source(name, source, edits.pop(name))
            outputs[name] = source
    if edits:
        raise SystemExit(f"Unapplied patches: {list(edits)}")
    shim = "lean/KPZDirectedLandscape/TASEP/Uniform436.lean"
    if shim in outputs:
        raise SystemExit("Compatibility module collides with an upstream declaration file")
    outputs[shim] = (ROOT / "Uniform436.lean").read_text("utf-8").encode()
    if dest.is_symlink() or (hasattr(dest, "is_junction") and dest.is_junction()):
        raise SystemExit("The generated source directory must be local")
    dest = dest.resolve()
    state = dest / "source-hashes.json"
    previous = json.loads(state.read_text("utf-8")) if state.exists() else {}
    for path in dest.rglob("*.lean"):
        if path.relative_to(dest).as_posix() not in outputs:
            raise SystemExit(f"Unexpected source file {path}")
    pending = []
    for name, data in outputs.items():
        path = (dest / name).resolve()
        if dest not in path.parents:
            raise SystemExit(f"Invalid output path {path}")
        if path.exists():
            current = path.read_bytes()
            if current == data:
                continue
            if digest(current) != previous.get(name):
                raise SystemExit(f"Changed file in generated snapshot: {path}")
        pending.append((path, data))
    for path, data in pending:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    hashes = {name: digest(data) for name, data in outputs.items()}
    if hashes != previous:
        state.write_text(json.dumps(hashes, indent=2, sort_keys=True) + "\n", "utf-8")
    print(f"Checked {len(outputs)} files for {PIN}", flush=True)


def check_config():
    verify.check_pins()
    standard = tomllib.loads((ROOT / "lakefile.toml").read_text("utf-8"))
    extra = tomllib.loads((ROOT / CONFIG).read_text("utf-8"))
    if any(standard[key] != extra.get(key) for key in ("name", "require")):
        raise SystemExit("The unconditional build must use the original KSZ/DOV dependencies")
    if extra["lean_lib"][:len(standard["lean_lib"])] != standard["lean_lib"]:
        raise SystemExit("Changed DOV library settings")


def check_shared_tree():
    repo = ROOT / ".lake" / "packages" / "DirectedLandscapeDOV"
    pin = verify.REVISION + ":" + verify.SUBDIR
    if git(repo, "rev-parse", pin).decode().strip() != DOV_TREE:
        raise SystemExit("The two upstream revisions have different DOV trees")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="local Git repository containing the pinned revision")
    parser.add_argument("--cache", action="store_true", help="fetch the pinned Mathlib cache")
    parser.add_argument("--prepare", action="store_true", help="only check pins and prepare the Lean sources")
    args = parser.parse_args()
    check_config()
    prepare(args.source.resolve() if args.source else get_source(), ROOT / ".lake" / "landscape436")
    if args.prepare:
        return
    if args.cache:
        verify.run("lake", "exe", "cache", "get")
    verify.check_checkouts()
    check_shared_tree()
    verify.apply_port()
    lake = ["lake", "-f", CONFIG]
    verify.run(*lake, "build", "KSZUnconditional")
    check_config()
    verify.check_checkouts()
    check_shared_tree()
    verify.apply_port()
    verify.run(*lake, "env", "lean", "--run", "AuditUnconditional.lean")
    verify.run(*lake, "env", "lean", "KSZUnconditional.lean")


if __name__ == "__main__":
    main()
