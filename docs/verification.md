# Verification and statement review

Run commands from the repository root with Python 3.9+ and [Elan](https://github.com/leanprover/elan). Lake uses the [toolchain](../Lean/lean-toolchain) and [dependency manifest](../Lean/lake-manifest.json) in `Lean/`.

```sh
python3 scripts/plan.py check
python3 -m unittest discover -s scripts
python3 scripts/verify.py --cache
```

`--cache` fetches the Mathlib imports used here. On a warm checkout, run `python3 scripts/verify.py`. To iterate on one new file, run `lake build +KSZ.Work.LAT05` inside `Lean/` after creating that module. The [workflow](../.github/workflows/verify.yml) runs the full checks for pull requests and pushes to main with read-only repository permissions.

## What gets checked

1. [plan.py](../scripts/plan.py) checks source and dependency hashes, the theorem label, unique task IDs, known start modules and a cycle-free graph feeding END-99. It checks generated documentation, module ownership and the prerequisites of submitted records. The test suite also exercises GitHub claim filtering with simulated responses.
2. [verify.py](../scripts/verify.py) builds `KSZ.lean` and every module under `Lean/KSZ/` as an explicit Lake target. At [the baseline](../plan/source.json), 29 of the 234 library modules were outside the root import tree.
3. [Audit.lean](../scripts/Audit.lean) loads all of these compiled modules together, checks recorded exports against their declaring modules, and follows constant dependencies from the KSZ declarations, including private ones. It rejects axioms outside `propext`, `Classical.choice` and `Quot.sound`, including `sorryAx`. The baseline run covered 4,403 declarations. Declaration counts can change as the library grows.
4. The verifier runs `lake env lean KSZ.lean` and checks that every root `#print axioms` request produced a report. Use `python3 scripts/verify.py --report /path/to/new-report.txt` with a new filename to save the live report. The 293 baseline entries match [the earlier report](../Lean/axioms.txt) after normalizing line endings. This list covers only the named roots.

The audit tool is adapted from [lattice-growth-lean's checker](https://github.com/kolodziejek/lattice-growth-lean/blob/2c1e4ccb9109887d45d4531d14856012c2d60193/scripts/Audit.lean) under Apache 2.0. The all-module scan and per-package export checks address the layout of this repository.

## Test the public theorem

After the build, run `lake env lean ../scripts/ThreeSources.lean` from `Lean/`. This [client](../scripts/ThreeSources.lean) checks the closed proof of `IN01.Source` and applies the public theorem to the kernel and finite-source conclusions at the base law and at a fixed interior tilt. The [review](three-sources.md) records the scope of these checks.

## What a human or independent agent reviews

For each exported theorem, inspect its elaborated type and relevant definitions with `#check` and `#print`, then run `#print axioms` on that declaration. Compare it to the cited statement and the first place it is used. Record any new assumption, including implicit instances and fields of structures. The dependency audit cannot tell whether an implication has the intended premise or whether a package solves its assigned mathematical problem.

For the final review, start in a clean checkout of the exact candidate commit. Check the [three-paper boundary](assumptions.md), all three clauses of Theorem 1.1, the public import path and the archive contents. Record commands, versions, hashes, exports and unresolved differences in the END-99 review. Keep the earlier archive and report available as historical evidence.
