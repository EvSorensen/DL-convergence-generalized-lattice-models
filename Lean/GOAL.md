# KSZ formalization goal

The Lean goal is the directed landscape convergence of Theorem 1.1 of the [standalone KSZ paper](../ksz.tex) relative to the four input papers below. It includes convergence of the joint kernel, every fixed interior tilt and the finite-source conclusion. Verify the one-sided argument in the generality needed for these conclusions. A separate formalization of Theorem 1.2 for arbitrary kernels, the counterexample in §2 and the nonlinear extensions in §7 are outside the revised Lean goal. The [earlier written audit](../archive/audit.md) covers the earlier draft and predates the added examples. Keep all work in the KSZ project. The original manuscript, research log and directed polymer work are outside the edit scope.

## Inputs used by Theorem 1.1

The [public theorem](KSZ/Work/END04.lean) takes [IN01.Source](KSZ/Work/IN01.lean), [IN02.Source S](KSZ/Work/IN02.lean), [IN03.Source](KSZ/Work/IN03.lean) and [IN04.Source](KSZ/Work/IN04.lean). The first input uses only the mixed transform in [KSZ Proposition 3.2](https://arxiv.org/pdf/2612.24334v1#page=19). The last two use the same reference law, `REF01.DL dov`. See [the source guide](../docs/assumptions.md) for the exact boundary.

## Allowed external mathematical results

The original plan below lists the full range approved for this project. The actual KSZ input is narrower.

Use the standard Lean and Mathlib foundations and exactly four papers for mathematical inputs outside this project. Each input needs a precise statement, a source location, and a check that its hypotheses apply. Use typed theorem parameters. Keep proofs already verified locally.

| Source | What can be assumed | Work assigned to this project |
|---|---|---|
| [Dauvergne–Ortmann–Virág](https://arxiv.org/pdf/1812.00309v7), Definition 10.1, Lemma 10.2, Corollary 10.7 and Theorem 10.9 | Continuous reference, independent increments, composition, symmetries and parabolic tail control | Specialize to rational sections and translated unit boxes. Skew stationarity moves both spatial coordinates separately after restoring the parabola. |
| [Dauvergne–Virág](https://arxiv.org/pdf/2104.08210v4), Corollary 16.1 | The rotated exponential last-passage limit | Match the grid, scaling and omitted endpoint. Derive the reference joint pair identity and local copies from the exponential model within this project. |
| [Dauvergne–Zhang](https://arxiv.org/pdf/2412.13032v3), Theorem 1.3 and (6) | Uniqueness from the transition laws, order, shifts and independent increments | Match the specialization to continuous rational-time kernels. Lean checks the order and shift arguments and recovers the required rational wedge laws under the comparison estimates. |
| [Original KSZ manuscript](../docs/assumptions.md#ksz), §§2–7 and 9–11 | Stationarity, mixed transform, supporting representations, fluctuation results in their stated ranges and the fixed-endpoint mean-square bound | Check the supported update and constants, uniformity in the tilt and the direction of the tail. Prove the stronger all-moment bounds, simultaneous two-endpoint estimates and midpoint modulus. Theorem 11.5 alone cannot supply Lemma 4.3. |

Bou-Rabee–Yang–Zhang is a source to study and credit. No BYZ theorem, reference adjoint, reference coupling or one-sided identification is an allowed external assumption. In the numbering of [KSZ v1](https://arxiv.org/abs/2612.24334v1), the permitted results include Propositions 2.10–2.11, 3.2, 5.5–5.6, 6.3 and 7.2, Lemma 9.2, Theorems 9.1 and 10.1 and results of §11 where applicable.

## Completion criteria

1. Give a formal entry point for Theorem 1.1. Check its hypotheses, conclusions and uniformity in parameters against the written statement.
2. Discharge the internal assumptions. These include `Midpoints`, `VertexSharp`, `BarrierInputs` and the reference pair identity. A proof taking any of these as an extra hypothesis is an intermediate result.
3. Identify the joint kernel law in the compact-open topology including every interior fixed tilt and the finite-source output. Keep the two transposes distinct and use no reversibility hypothesis on the candidate law.
4. Rebuild the pinned project, audit the statements and logical foundations and verify the archive against the build. No custom axioms or admitted proofs. Update the paper and audit if a mathematical correction is needed.

The [statement review](../docs/release-review.md) records the audited revision, the build and the exact mathematical scope. Lean verifies the implication with the four sources left as explicit parameters.
