# Theorem 1.1 and the directed landscape

The target is [`KSZ.Unconditional.theorem_1_1`](KSZUnconditional/Conclusion.lean).
It has the model hypotheses of Theorem 1.1, with the same normalization,
joint kernel and finite-source conclusions, and the assertion for each
fixed interior tilt. The reference law is [`DOV.landscape`](KSZDOV/Source.lean).
The result for the additional examples beyond (PC) is outside this target.

**Verification result.** Lean checked the stated type of Theorem 1.1 with
no additional paper hypotheses. The axiom report contains only `propext`,
`Classical.choice` and `Quot.sound`. The dependency audit checked 20 named
exports and followed the dependencies of 488 local declarations.
The local check used Lean 4.36.0 directly with the pinned dependencies.
It covered the 746 modules needed from the additional upstream snapshot,
the 40 local proof modules and the final type check.

## How the inputs are discharged

* The DOV [construction and coordinate transport](README.md) produce a
  continuous random field and an estimate on the same probability space.
  [Coordinates](KSZUnconditional/Coordinates.lean) identifies its law after
  reindexing. This equality concerns the entire field.
* [Appendix A](../output/pdf/ksz.pdf) uses the [particle
  correspondence](../docs/proof-routes/PARTICLE-TARGETS.md) to compute the
  finite-wedge distributions of every exponential subsequential limit.
  The [reference proof](../docs/proof-routes/EXPONENTIAL-REFERENCE.md)
  explains the passage to moving observation sites and thresholds. It
  uses lattice tightness before comparing any general model with
  exponential last passage.
* [Reduction](KSZUnconditional/Reduction.lean) uses the exponential reference
  in the comparison for a general recursion. The finite-wedge
  characterization applies first to the exponential model and then to
  the general model. Neither application assumes convergence of exponential
  last passage or the old abstract uniqueness input.

## Upstream proofs and version checks

The two proofs come from the [KPZ-directed-landscape project](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/8161c07f773f84cf28ac802f5cd94ade7542357f).
The project includes the DOV formalization contributed by Christopher
Janjigian. The new source snapshot and the existing DOV pin have the same
Git tree for `contrib/DirectedLandscapeDOV`.

| Upstream theorem | Use here |
| --- | --- |
| [`tendsto_packedCdf_mqrCdf`](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/8161c07f773f84cf28ac802f5cd94ade7542357f/lean/KPZDirectedLandscape/KPZFixedPoint/Representation/FiniteWedgeCdf.lean) | Send the mesh to zero along the lattice sequence, indexing sites from right to left. |
| [`isDLLaw_iff_eq_dovFieldLaw`](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/8161c07f773f84cf28ac802f5cd94ade7542357f/identification/KPZIdentification/Frozen/Roots/IsDLLawIffEqDovFieldLaw.lean) | Identify the law from increment independence, composition and finite-wedge distributions. |

The [alternate Lake configuration](unconditional.toml) uses Lean 4.36.0
and the same dependencies as the DOV integration. The verifier prepares
the pinned sources and their license under `.lake/landscape436`. It checks
the hashes of each [source change](landscape436.json) and its result,
rejects edits to frozen interfaces and adds [a compatibility module](Uniform436.lean).
The original DOV verifier remains available.

## Running the checks

Use Python 3.11 or newer, Git and Elan. From the repository root, run

```sh
python3 DOV/verify_unconditional.py --cache
```

Omit `--cache` when the Mathlib cache is present. To supply an existing
upstream Git checkout, add `--source /path/to/KPZ-directed-landscape`.
The script reads the pinned commit directly and leaves that checkout alone.
Use `--prepare` to check the manifests and reconstruct the sources without
starting a build.

[KSZUnconditional.lean](KSZUnconditional.lean) compares the public theorem
with the exact convergence type and prints its axioms. Inspect both the
type and the axiom list. An extra theorem hypothesis would not appear in
the latter. [AuditUnconditional.lean](AuditUnconditional.lean) checks
which modules own the key declarations. It verifies that the final theorem
uses both upstream results, the DOV construction and the local exponential
and comparison arguments. It then checks the dependencies of every local
integration declaration. The permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.
