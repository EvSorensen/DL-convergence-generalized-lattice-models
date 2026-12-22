# Directed landscape convergence with the DOV law constructed in Lean

[Theorem 1.1](KSZDOV/Theorem.lean) in the original DOV integration takes two external results, [Dauvergne–Virág](../Lean/KSZ/Work/IN03.lean) and [Dauvergne–Zhang](../Lean/KSZ/Work/IN04.lean), for one landscape law constructed in Lean. It specializes the [original theorem](../Lean/KSZ/Work/END04.lean) without changing the model hypotheses, the result for each fixed interior tilt or the joint finite-source conclusion.

The optional project has its own [verification command](#reproduction) and [statement and compatibility review](REVIEW.md). The repository’s existing Verify workflow checks the original project. Run the command below to check this integration.

For the proof with both inputs discharged, see [Theorem 1.1 and the directed landscape](UNCONDITIONAL.md). The commands on this page reproduce the two-input version.

## Proof route

1. [Witness](KSZDOV/Witness.lean) uses the [standalone DOV formalization contributed by Christopher Janjigian](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/48c6307aa2e2bf69ff05e8c5f919656dcc924e3f/contrib/DirectedLandscapeDOV). It keeps the continuous field and the global parabolic estimate on the same probability space.
2. [Transport](KSZDOV/Transport.lean) takes the point `(x,y,s,t)` to `((x,s),(y,t))` and proves the equivalence of laws for the same unit sheet. The existing REF01 then puts time first.
3. [Symmetry](KSZDOV/Symmetry.lean) lifts the sheet identities to all five symmetries by fixed-sheet uniqueness. [Bound](KSZDOV/Bound.lean) pushes forward the field and the random constant together.
4. [Source](KSZDOV/Source.lean) supplies the three fields of [IN02.Source](../Lean/KSZ/Work/IN02.lean#L229-L232). The new corollary applies END04 with this proof. DV and DZ use one common reference law.

## Reproduction

From the repository root with Python 3.9+ and Elan installed, run `python3 DOV/verify.py --cache`. On a warm checkout omit `--cache`. Use `python3 DOV/verify.py --pins` for a manifest check alone.

The independent Lake project pins the upstream Git subdirectory and shares the original KSZ Mathlib revision (Lean 4.36.0). [compatibility.json](compatibility.json) records the changes to upstream proofs needed for Lean 4.36. The verifier applies them only inside the local Lake dependency, checking SHA-256 digests before and after each file change with newlines normalized to LF. A warning from Lake about local changes in DirectedLandscapeDOV is expected on subsequent builds.

For a separate baseline check, use a fresh checkout of the [pinned upstream revision](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/48c6307aa2e2bf69ff05e8c5f919656dcc924e3f). From `contrib/DirectedLandscapeDOV`, run `lake exe cache get` and then `lake build DirectedLandscapeDOV` with its original Lean 4.35.0-rc2 toolchain.

The verifier checks the active Lean version and the Git revisions and working trees of the nine shared dependencies. [KSZDOV.lean](KSZDOV.lean) requires the exact two-input convergence type and the identity of its reference law. [Audit.lean](Audit.lean) checks the ownership of nine exports and follows the dependencies of every KSZDOV declaration. Inspect the printed theorem type as well as its axioms to check which hypotheses remain.

The adapter follows [Dauvergne, Ortmann and Virág](https://arxiv.org/abs/1812.00309) and the upstream [construction](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/48c6307aa2e2bf69ff05e8c5f919656dcc924e3f/contrib/DirectedLandscapeDOV/PathLaws/Provider/DL/Headline/DirectedLandscapeExistsUnique.lean#L154-L181). The latter is distributed under Apache 2.0. The [license](LICENSE-DOV) accompanies the proof changes. Its [README](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/48c6307aa2e2bf69ff05e8c5f919656dcc924e3f/contrib/DirectedLandscapeDOV/README.md) records additional credits.
