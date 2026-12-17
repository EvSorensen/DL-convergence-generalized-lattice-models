# DOV integration • Independent AI statement review

17 December 2026

**Finding.** The six reviewed source files construct the DOV input internally. The proposed `KSZ.Work.DOV.theorem_1_1` retains the conclusions and model hypotheses of [Theorem 1.1](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/blob/faecd5811eef946893354dc25a93b3e524c7cfe1/ksz.tex#L222-L237). The only remaining external paper inputs in the statement are Dauvergne–Virág and Dauvergne–Zhang, both evaluated at the same law. The source review and local machine checks are described below.

## Sources reviewed

- [KSZ base](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/tree/faecd5811eef946893354dc25a93b3e524c7cfe1/Lean/KSZ/Work) at `faecd5811eef946893354dc25a93b3e524c7cfe1`, especially IN02–04, REF01 and END04.
- [DirectedLandscapeDOV](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/48c6307aa2e2bf69ff05e8c5f919656dcc924e3f/contrib/DirectedLandscapeDOV) at `48c6307aa2e2bf69ff05e8c5f919656dcc924e3f`, [contributed by Chris Janjigian](https://github.com/scottnarmstrong/KPZ-directed-landscape/pull/1). The mathematical source is Dauvergne, Ortmann and Virág, [*The directed landscape*](https://arxiv.org/abs/1812.00309), Definition 10.1, Lemma 10.2, Corollary 10.7 and Theorem 10.9.

## Source comparison

The SHA-256 prefixes use UTF-8 bytes with LF line endings, including the final newline. These bytes match the Git versions.

| Module in `DOV/KSZDOV` | SHA-256 prefix at review | Evidence |
| --- | --- | --- |
| Witness | `4925fdfb45` | Selects a unit law satisfying the upstream Airy sheet definition. Keeps the box estimate on the same dyadic extension that supplies the continuum field, then obtains the measurable global constant. |
| Transport | `0f47b8cb56` | Maps `(x,y,s,t)` to `((x,s),(y,t))`. Duration `a³` gives height factor `a` and spatial divisor `a²`. The inverse transport gives fixed-sheet uniqueness. Independence is for whole sheets, including adjacent intervals. Composition includes attainment simultaneously at all cuts. |
| Symmetry | `17daaf6ca0` | Checks all five full-law symmetries by uniqueness. Reversal exchanges and negates endpoints. The shear correction `2c(y−x)+c²(t−s)` adds across a cut. Dilation rescales both time and the maximizing location. |
| Bound | `383edc3873` | Pushes the field and its constant forward together. The Euclidean radius is unchanged, the logarithmic powers are 4/3 and 2/3, and the tail exponent is 3/2. One full-measure event controls all strict-time points. |
| Source | `4b2f13e172` | Uses fixed-sheet uniqueness to transfer the symmetries and random bound to every candidate for that sheet. `landscape_eq` identifies the single time-first law in REF01. This construction uses neither remaining paper input. |
| Theorem | `1c5cc086c6` | Specializes END04 with the constructed source. Both occurrences of `Joint`, the curvature and normalization conclusions, and every fixed interior tilt remain intact. The finite-source quantifiers are inherited unchanged. |

## Compatibility review

The independent AI source review covered all 150 edits in the 103 files listed in [compatibility.json](compatibility.json). It compared each original with the pinned Git blob and the 4.35.0-rc2 source. Replaying the edits reproduced every recorded output hash and the corresponding Lean 4.36 file. The other 1,357 Lean sources, excluding the Lake configuration, were unchanged. The reviewed patch file has SHA-256 digest `04552e3f3791f0cf6d3336bdf4eb7f3d40812679e5d0140cf5918f89d2c7fd9d` with LF line endings.

The changes include ten `noncomputable` annotations, five private imports, a local increase to the elaboration budget for one proof and adaptations to proof terms. The review found no change to a theorem statement, active hypothesis or mathematical formula, and no added axiom or placeholder. Three Mathlib changes deserve particular attention.

- The new ergodicity criterion concerns null-measurable events invariant up to null sets. In `GeneratingPiSystemMixing`, `Ergodic.of_preimage_eq` derives this criterion from the original argument and measure preservation.
- Almost-everywhere equality of sets now uses equivalence of membership propositions. Propositional extensionality gives the previous equality formulation.
- Existing measurable sets are null-measurable. The existing pointwise bound by a finite constant gives the supremum bound used for martingale convergence.

## Local machine checks

The 4.36 build of the pinned DOV package with these compatibility edits completed. Its three headline theorems use only `propext`, `Classical.choice` and `Quot.sound`. The six integration modules then compiled against this DOV build and the unchanged KSZ sources. The theorem has the same law in both external inputs and in both convergence conclusions.

[KSZDOV.lean](KSZDOV.lean) checks the full theorem type as a Lean term, including the absence of any free DOV input. The printed axiom lists for `sheet_spec`, `field_spec`, `source`, `landscape_eq` and `theorem_1_1` contain just those three standard axioms. [Audit.lean](Audit.lean) checked the owners of nine exports and audited the dependencies of all 82 integration declarations, including the root module.

On 17 December 2026, the direct check and the separate Lake project both passed locally on Lean 4.36.0. The latter ran `python DOV/verify.py` with a warm dependency cache, checked all nine shared Git revisions and 103 adapted files, and produced the same theorem type and axiom lists. The existing GitHub workflow covers the original project. The DOV checks are local.

These checks concern the formal statements above. DV and DZ remain typed hypotheses. The result retains the model assumptions of Theorem 1.1. It does not extend verification to the paper’s other examples or the general identification theorem.
