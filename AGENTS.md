# Working on KSZ

Read [Lean/GOAL.md](Lean/GOAL.md), [the assumptions](docs/assumptions.md), the relevant [guide](Lean/README.md) sections and the actual Lean signatures before editing. The target is Theorem 1.1 in `ksz.tex`. Preserve the existing checked proofs.

## Before starting

1. Use the coordinator's assigned ID and base SHA. Otherwise run `python3 scripts/plan.py ready --github` on current main. A local list without `--github` omits live claims.
2. Run `python3 scripts/plan.py show ID`. Check the source passage, prerequisites, owner file, consumer and review criterion. Search `Lean/KSZ/` for an existing proof and consult [reuse notes](docs/reuse.md).
3. Confirm one open claim per package with the coordinator. Use the bracketed ID in the issue and PR titles. If you have no GitHub write access, give the coordinator your brief. Only post or push when authorized. Keep repository contents within approved collaborators and services.

## During work

- One package, branch and working directory per worker. Write in its assigned `Lean/KSZ/Work/` file. Import the narrowest existing modules and merged prerequisites directly. Keep helper names private or scoped. Avoid shared root imports, unrelated formatting and edits to other workers' files.
- Agree on the exact signature with consumers before a shared change. Report a mismatch with the source, counterexample or missing hypothesis. Do not silently weaken a target or add an input.
- Use only the three permitted directed landscape inputs as visible typed parameters. No `sorry`, `admit`, local axioms, unreviewed oracle dependencies or circular assumptions. Check inherited assumptions in structures and typeclasses.
- Leave the manuscript, historical artifacts, pins and plan alone during proof work. Separate interface or dependency changes for review. Avoid `lake update`.

## When the proof differs from the manuscript

If Lean uses a different mathematical argument or changes which hypotheses or intermediate results are needed, add or update `docs/proof-routes/<ID>.md` in the same PR. This note belongs to your package. Follow the [proof route guide](docs/proof-routes/README.md) and link the note in your handoff. Skip routine implementation details. Flag any unresolved mismatch explicitly. Keep manuscript and plan edits separate.

## Handoff

Use [Option B](CONTRIBUTING.md#review-and-merge) for pull requests. Keep incomplete work in draft. Once the package is complete and its prerequisites are merged, mark it ready for review. Leave merging to the designated integration agent or a human maintainer.

The integration agent may merge routine work automatically after successful verification and independent mathematical statement review. Changes to external mathematical assumptions, shared foundational definitions, verification infrastructure or the final theorem statement require explicit human approval.

Run the [checks](docs/verification.md) from the root. Give the exact fully qualified exports, source correspondence, residual assumptions and test results. Include a [completion record](CONTRIBUTING.md#completion-records) only for finished work. If blocked, state the smallest missing lemma and leave the package open. A passing build alone cannot establish that the statement is correct.
