# Theorem 1.1 with three directed landscape inputs

The [public theorem](../Lean/KSZ/Work/END04.lean) now starts with the sheet law and the three results described in the [source guide](assumptions.md). Existing callers can remove the first argument from `END04.theorem_1_1 src dov dv dz pc e`. The new call is `END04.theorem_1_1 dov dv dz pc e`.

## Statement review

The original four-input source is preserved at `edfee69a63f057b044618facaf7ff7b912aa7e0d`. The proof and public interface are in commits `7783e8e` and `52ab3bf`. See the [original review](release-review.md) for the correspondence of the three remaining inputs with the cited papers.

* [LAT-16](proof-routes/LAT-16.md) proves `KSZ.Work.LAT16.rains_ejs : KSZ.Work.IN01.Source`. The statement of [Proposition 3.2](../Lean/KSZ/Work/IN01.lean#L447-L453) is unchanged. It permits zero-length sides and all four finite moment arguments, including endpoints.
* The proof uses the unconditional staircase result `LAT01.route_law`. It does not invoke the conditional mixed-transform lemmas in that module. The proof supplies `IN01.Source` to the existing base and tilt reductions in END-04.
* A separate AI source review compared this change with [the manuscript](../ksz.tex#L793-L805) and the original theorem. The model, scaling, curvature, kernel law, quantification over fixed tilts and joint finite-source conclusion are unchanged. The reference law is still shared by the three landscape inputs.

## Reproduction

Use the [repository checks](verification.md), then run `lake env lean ../scripts/ThreeSources.lean` from `Lean/`. The [client](../scripts/ThreeSources.lean) checks the exact type of the new proof, prints the public theorem and its logical dependencies, and applies it to the kernel and profiles at the base law and at a fixed interior tilt. The tests exercise transfer of the original rate to the tilted profile conclusion.

The Lean and Mathlib pins, manuscript, PDF and historical archive are unchanged. The earlier review and its audit counts describe the four-input baseline.
