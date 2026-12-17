# DOV integration • Independent AI statement review

17 December 2026

**Finding.** The six reviewed source files construct the DOV input internally. The proposed `KSZ.Work.DOV.theorem_1_1` retains the conclusions and model hypotheses of [Theorem 1.1](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/blob/faecd5811eef946893354dc25a93b3e524c7cfe1/ksz.tex#L222-L237). The only remaining external paper inputs in the statement are Dauvergne–Virág and Dauvergne–Zhang, both evaluated at the same law. This finding concerns the source and is pending machine verification.

## Sources reviewed

- [KSZ base](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/tree/faecd5811eef946893354dc25a93b3e524c7cfe1/Lean/KSZ/Work) at `faecd5811eef946893354dc25a93b3e524c7cfe1`, especially IN02–04, REF01 and END04.
- [DirectedLandscapeDOV](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/48c6307aa2e2bf69ff05e8c5f919656dcc924e3f/contrib/DirectedLandscapeDOV) at `48c6307aa2e2bf69ff05e8c5f919656dcc924e3f`, [contributed by Chris Janjigian](https://github.com/scottnarmstrong/KPZ-directed-landscape/pull/1). The mathematical source is Dauvergne, Ortmann and Virág, [*The directed landscape*](https://arxiv.org/abs/1812.00309), Definition 10.1, Lemma 10.2, Corollary 10.7 and Theorem 10.9.

## Source comparison

The SHA-256 prefixes use UTF-8 bytes with LF line endings, including the final newline. These bytes match the staged Git versions.

| Module in `DOV/KSZDOV` | SHA-256 prefix at review | Evidence |
| --- | --- | --- |
| Witness | `4925fdfb45` | Selects a unit law satisfying the upstream Airy sheet definition. Keeps the box estimate on the same dyadic extension that supplies the continuum field, then obtains the measurable global constant. |
| Transport | `0f47b8cb56` | Maps `(x,y,s,t)` to `((x,s),(y,t))`. Duration `a³` gives height factor `a` and spatial divisor `a²`. The inverse transport gives fixed-sheet uniqueness. Independence is for whole sheets, including adjacent intervals. Composition includes attainment simultaneously at all cuts. |
| Symmetry | `17daaf6ca0` | Checks all five full-law symmetries by uniqueness. Reversal exchanges and negates endpoints. The shear correction `2c(y−x)+c²(t−s)` adds across a cut. Dilation rescales both time and the maximizing location. |
| Bound | `383edc3873` | Pushes the field and its constant forward together. The Euclidean radius is unchanged, the logarithmic powers are 4/3 and 2/3, and the tail exponent is 3/2. One full-measure event controls all strict-time points. |
| Source | `4b2f13e172` | Uses fixed-sheet uniqueness to transfer the symmetries and random bound to every candidate for that sheet. `landscape_eq` identifies the single time-first law in REF01. This construction uses neither remaining paper input. |
| Theorem | `1c5cc086c6` | Specializes END04 with the constructed source. Both occurrences of `Joint`, the curvature and normalization conclusions, and every fixed interior tilt remain intact. The finite-source quantifiers are inherited unchanged. |

## Verification still required

Run the combined build on the pinned dependencies and inspect the elaborated theorem type. Check that the transitive audit explicitly includes the `KSZDOV` modules and allows only `propext`, `Classical.choice` and `Quot.sound`. Review any compatibility patches or changes to the statements against this snapshot. The present review does not independently certify the upstream proofs or discharge the two remaining paper inputs.
