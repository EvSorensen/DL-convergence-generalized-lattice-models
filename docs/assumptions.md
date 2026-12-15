# What remains conditional

The target is [Theorem 1.1](../ksz.tex#L171-L185) relative to the four sources in [Lean/GOAL.md](../Lean/GOAL.md). The [written audit](../audit.md) covers more of the manuscript and reflects an earlier state of the proofs. For planning, use the goal and the current theorem types.

A source result can remain a **named theorem parameter** with its hypotheses visible. Each application in this project needs a proof that the parameter applies to the actual model, coordinates, law and range. Replace parameters by checked proofs where a suitable result is available. Review every field of a bundled hypothesis.

## External inputs for the first release

| Input | Leave conditional for now | Prove here |
| --- | --- | --- |
| [IN-01 · Original KSZ](#ksz) | Stationarity, mixed transform, supporting representations and the cited fluctuation bounds in their original ranges | Match rules, boundary conventions and tilt ranges. Derive higher moments, simultaneous box bounds, `VertexSharp` and the midpoint modulus. |
| [IN-02 · Dauvergne–Ortmann–Virág](https://arxiv.org/pdf/1812.00309) | Definition 10.1, Lemma 10.2, Corollary 10.7 and Theorem 10.9 for the reference landscape, including its composition, independent increments, symmetries and parabolic control | Realize a single reference law on the KSZ domain. Restrict to the required cuts, move both spatial coordinates and obtain uniform translated box bounds. |
| [IN-03 · Dauvergne–Virág](https://arxiv.org/pdf/2104.08210v4) | Corollary 16.1, rotated exponential last-passage convergence | Verify the symmetric exponential model, grid and endpoint convention. Pass from graph convergence to the required kernel law, then derive balance and local copies. |
| [IN-04 · Dauvergne–Zhang](https://arxiv.org/pdf/2412.13032v3) | Theorem 1.3 and (6), the uniqueness result and transition formula in the cited setting | Translate finite rational seeds and continuous outputs into the required state space. Check all hypotheses and recover one joint field law. |

### KSZ

Compare the [first manuscript, v6](https://github.com/kolodziejek/lattice-growth-lean/blob/2c1e4ccb9109887d45d4531d14856012c2d60193/manuscript/v6-arxiv1/manuscript.tex) and its [Lean development](https://github.com/kolodziejek/lattice-growth-lean/tree/2c1e4ccb9109887d45d4531d14856012c2d60193) with the edition cited by the standalone paper. The original source link in the goal pointed outside this repository. IN-01 should match by statement and record any renumbering before freezing the interface.

The goal points to §§2–7 and 9–11, especially Propositions 2.8–2.9, 3.2, 5.5–5.6, 6.3 and 7.2, Lemma 9.2, Theorems 9.1 and 10.1 and the applicable §11 results. A mean-square bound for a single fixed endpoint in Theorem 11.5 cannot supply the simultaneous two-endpoint bound of Lemma 4.3.

## How to read the current proof

Start with [`KSZ.Model.kszConvergence_of_landscape`](../Lean/KSZ/ExternalLandscape.lean#L51). It exposes the remaining proof obligations in one place.

| Current interface | Existing work to reuse | Remaining work |
| --- | --- | --- |
| `b.PC r` and the model | [Scales](../Lean/KSZ/Scales.lean), [Model](../Lean/KSZ/Model.lean) and [Tilts](../Lean/KSZ/Tilts.lean) | [IN-05](work-packages.md#in-05) compares the paper's assumptions, supported version, edge moments, interpolation and indexing to the actual Lean model. |
| `Midpoints` and `VertexSharp` | [Tightness](../Lean/KSZ/Tightness.lean) and [VertexSharp](../Lean/KSZ/VertexSharp.lean) use quantitative hypotheses | [LAT-80](work-packages.md#lat-80) supplies two-endpoint control. [LAT-90](work-packages.md#lat-90) and [LAT-91](work-packages.md#lat-91) discharge the two hypotheses. Keep the lattice limit before the depth limit. |
| `LandscapeInputs DL` | [SymmetricLimit](../Lean/KSZ/SymmetricLimit.lean) already derives the adjoint from a symmetric limit and a square tail. [ReferencePin](../Lean/KSZ/ReferencePin.lean) recovers pinned balance. | [REF](work-packages.md#reference) must instantiate all six fields for the same law, including `rotated` and `characterization`. Prove the exponential limit independently of the final identification. |
| `BarrierInputs μ DL` for every subsequential limit | The [comparison reductions](../Lean/README.md) already propagate estimates to identification. | [CMP](work-packages.md#comparison) constructs coupled copies, the moving-drift limit, the absolute mean, finite observations and regularity estimates. Keep the two transposes separate. Only the reference uses the adjoint. |
| Kernel, tilt and finite-source clauses | [Conclusion](../Lean/KSZ/Conclusion.lean) contains the conditional kernel and tilt theorems. [FiniteSources](../Lean/KSZ/FiniteSources.lean) supplies the deterministic sandwich and height error. | [FIN and END](work-packages.md#assembly) pass to a common limit with the kernel and any fixed finite family, recompute scales at each fixed tilt, and audit the assembled statement. |

Credit Bou-Rabee–Yang–Zhang for the comparison strategy. Their identification theorem, the reference coupling, candidate reversibility and the internal estimates above are all outside the permitted external inputs. The [reuse guide](reuse.md) distinguishes checked upstream lemmas from possible sources of proof ideas.

## Deferred work

The four-paper boundary lets us defer foundational constructions of the Airy sheet and directed landscape, a proof of the rotated exponential scaling limit, and the general KPZ fixed-point uniqueness theorem. Any later effort to remove one of these inputs can target the corresponding IN interface independently.

Three other parts of the standalone manuscript have separate goals. They are outside the current dependency graph.

| Later project | First independent steps |
| --- | --- |
| §2 obstruction | Specify the bounded example, verify the support and moments, then prove the stopped-walk identity and its obstruction. |
| Theorem 1.2 for arbitrary kernels | Isolate (T1)–(T4) as a standalone interface. Generalize the parts of the comparison proof that currently use a lattice subsequential limit. |
| §7 nonlinear families | Split the three laws and update identities, isolate the cutoff estimates and then tackle the removal of the cutoff and the gradient counts. |
