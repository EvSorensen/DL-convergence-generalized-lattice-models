# Theorem 1.1 with three directed landscape inputs

The [public theorem](../Lean/KSZ/Work/END04.lean) now starts with the sheet law and the three results described in the [source guide](assumptions.md). Existing callers can remove the first argument from `END04.theorem_1_1 src dov dv dz pc e`. The new call is `END04.theorem_1_1 dov dv dz pc e`.

## Statement review

The original four-input source is preserved at `edfee69a63f057b044618facaf7ff7b912aa7e0d`. The proof and public interface are in commits `7783e8e` and `52ab3bf`. See the [original review](release-review.md) for the correspondence of the three remaining inputs with the cited papers.

* [LAT-16](proof-routes/LAT-16.md) proves `KSZ.Work.LAT16.rains_ejs : KSZ.Work.IN01.Source`. The statement of [Proposition 3.2](../Lean/KSZ/Work/IN01.lean#L447-L453) is unchanged. It permits zero-length sides and all four finite moment arguments, including endpoints.
* The proof uses the unconditional staircase result `LAT01.route_law`. It does not invoke the conditional mixed-transform lemmas in that module. The proof supplies `IN01.Source` to the existing base and tilt reductions in END-04.
* A separate AI source review compared this change with [the manuscript](../ksz.tex#L793-L805) and the original theorem. The model, scaling, curvature, kernel law, quantification over fixed tilts and joint finite-source conclusion are unchanged. The reference law is still shared by the three landscape inputs.

## Reproduction

Use the [repository checks](verification.md), then run `lake env lean ../scripts/ThreeSources.lean` from `Lean/`. The [client](../scripts/ThreeSources.lean) checks the exact type of the new proof, prints the public theorem and its logical dependencies, and applies it to the kernel and profiles at the base law and at a fixed interior tilt. The tests exercise transfer of the original rate to the tilted profile conclusion.

The original proof branch kept the Lean and Mathlib pins, manuscript, PDF and historical archive unchanged. The accompanying editorial revision updates the paper title and attribution placement while preserving all mathematical statements. The earlier review and its audit counts describe the four-input baseline.

## Local verification on 16 December 2026

The tested commit was `eca3fda20e974cc9ebcaaae9e82c66617a4a9df2`. The development worktree started with an empty KSZ build directory and a copy of the pinned third-party packages. Lake resumed the same build at lower parallelism. The preliminary checks using previously compiled KSZ imports were kept in a separate directory outside the build search path.

* Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Python 3.12.14 on Windows. All nine dependency repositories matched the pinned revisions and were clean before and after verification.
* The plan check passed for all 66 packages. All five script tests passed. Lake built 299 library modules and the historical root. Lake suggested using the newer module syntax for Mathlib imports, including the finite-product integral import in LAT-16.
* The repository audit checked 8,836 KSZ declarations across 300 roots and 1,303 recorded export entries. On Windows, error 206 prevented passing the full command line. As in the [earlier audit](release-review.md), a temporary driver passed all arguments through a UTF-8 file to the same audit function in one call. The checked-in verifier and audit code are unchanged. All 293 historical root reports matched after newline normalization.
* The direct client compiled all four applications. The axiom reports for `LAT16.rains_ejs`, `END04.theorem_1_1` and `END04.Joint` each listed exactly `propext`, `Classical.choice` and `Quot.sound`. The printed public theorem has only the three landscape inputs in addition to the model hypotheses.
* The local Git tar archive contained all 443 tracked files. Its SHA-256 was `7d16784a68e1d6f0c4d44bd8ed19a783a2e4dac5fa45b37f26ecbafcfd6fdfac`. Each file matched the tested checkout after accounting for text line endings. This was an archive comparison with the built sources.

These checks establish a Lean implication. They do not independently establish the three remaining landscape results.
