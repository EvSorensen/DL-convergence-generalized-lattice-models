# What Theorem 1.1 assumes

Compare [the statement](../ksz.tex#L222-L237) and [finite-source argument](../ksz.tex#L1475-L1483) with [`KSZ.Work.END04.theorem_1_1`](../Lean/KSZ/Work/END04.lean). Its parameters separate the growth model from the results used from three directed landscape papers. The [review](three-sources.md) records the checked revision and the correspondence with each source. The [formalization goal](../Lean/GOAL.md) distinguishes the current three inputs from the original development plan.

## Model and conclusion

* `Boundary`, `Rule`, `b.PC r` and `Environment` specify the two nondegenerate boundary laws, the exponential moments, the conditional-quantile update with polymer convexity and the independent uniform marks. [IN-05](../Lean/KSZ/Work/IN05.lean) gives the conversion from quantiles, checks the edge convention and matches centering and scale.
* At the base law and separately at every fixed interior opposite tilt, the conclusion includes positive curvature, the normalization and `Joint`. [END-03](../Lean/KSZ/Work/END03.lean) keeps the update and recomputes the constants at that tilt.
* `Joint` includes kernel convergence in law on compact sets of strictly ordered pairs. It also gives an admissible extension rate and the simultaneous finite-source conclusion at every such rate. [FIN-01](../Lean/KSZ/Work/FIN01.lean) specifies convergence of the deterministic initial data. [FIN-04](../Lean/KSZ/Work/FIN04.lean) identifies the limit of each profile as a maximum involving the same landscape as the kernel. Each member of the finite family has finitely many labels, at least one, on a common starting layer of its own.

## KSZ Proposition 3.2 is proved locally

[LAT16.rains_ejs](../Lean/KSZ/Work/LAT16.lean) proves [IN01.Source](../Lean/KSZ/Work/IN01.lean), the **mixed boundary transform** in [Kołodziejek–Sorensen–Zeng, Proposition 3.2](https://arxiv.org/pdf/2612.24334v1#page=19). The exponent is $-(a+b)H$. The moment conditions include $a,-b$ for the first law and $b,-a$ for the second. Dimensions may be zero. The identity is stated for the supported lower quantile. The transfer to the specified version and the estimates needed here are proved locally.

The [posted version](https://arxiv.org/abs/2612.24334v1) matches the [v6 source](https://github.com/kolodziejek/lattice-growth-lean/blob/2c1e4ccb9109887d45d4531d14856012c2d60193/manuscript/v6-arxiv1/manuscript.tex). Earlier references to Propositions 2.8–2.9 and Corollary 2.10 correspond to Propositions 2.10–2.11 and Corollary 2.12. Proposition 3.2 retains its number. See the [upstream Lean project](https://github.com/kolodziejek/lattice-growth-lean/tree/2c1e4ccb9109887d45d4531d14856012c2d60193) for related proofs.

The [proof note](proof-routes/LAT-16.md) describes the adaptation. Earlier reductions still take `IN01.Source` as an argument. The public theorem supplies this proof for the base law and every fixed interior tilt.

## Three external results

### Reference landscape

[IN02.Source S](../Lean/KSZ/Work/IN02.lean) uses [Dauvergne–Ortmann–Virág, Definition 10.1 and Lemma 10.2](https://arxiv.org/pdf/1812.00309v7#page=53), [Corollary 10.7 and Theorem 10.9](https://arxiv.org/pdf/1812.00309v7#page=59). For the directed landscape take $S$ to be the unit Airy sheet law. The parameter provides existence and uniqueness of the law for that sheet, symmetries and a parabolic bound. Composition and independent increments are part of the definition. [REF-01](../Lean/KSZ/Work/REF01.lean) converts the coordinates. Both remaining inputs refer to this same law, `REF01.DL dov`.

### Rotated exponential convergence

[IN03.Source](../Lean/KSZ/Work/IN03.lean) uses [Dauvergne–Virág, Corollary 16.1](https://arxiv.org/pdf/2104.08210v4#page=122) in the graph topology. It states that closed graph events are measurable in the completed probability spaces (`NullMeasurableSet`) and supplies the closed-set Portmanteau bound. [REF-03](../Lean/KSZ/Work/REF03.lean), [REF-04](../Lean/KSZ/Work/REF04.lean) and [REF-05](../Lean/KSZ/Work/REF05.lean) handle the exponential model, grid, endpoint convention and compact-open convergence away from zero duration. Balance and local copies for the reference are derived in this project.

### Characterization

[IN04.Source](../Lean/KSZ/Work/IN04.lean) uses [Dauvergne–Zhang, Theorem 1.3 and (6)–(7)](https://arxiv.org/pdf/2412.13032v3#page=5) for rational times and finite rational seeds, with the identity at zero duration and a simultaneous realization. [REF-10](../Lean/KSZ/Work/REF10.lean) and [REF-11](../Lean/KSZ/Work/REF11.lean) match the operator space and recover the whole continuous field law from rational observations.

## Where the intermediate hypotheses are proved

| Hypothesis in earlier reductions | Proof used here |
| --- | --- |
| Two-endpoint estimates and tightness | [LAT-80](../Lean/KSZ/Work/LAT80.lean), [LAT-90](../Lean/KSZ/Work/LAT90.lean) and [LAT-91](../Lean/KSZ/Work/LAT91.lean) give the box bounds, `VertexSharp` and `Midpoints`. |
| Copies and forward Brownian equilibrium | [CMP-03](../Lean/KSZ/Work/CMP03.lean) and [CMP-06](../Lean/KSZ/Work/CMP06.lean) give local copies and evolution including the absolute mean. |
| `BarrierInputs` for every subsequential limit in this proof | [CMP-90](../Lean/KSZ/Work/CMP90.lean) uses the lattice bounds and subsequence convergence. [END-02](../Lean/KSZ/Work/END02.lean) supplies these hypotheses and assembles kernel convergence. |

The comparison draws on Sections 13 and 14 of [the AI-generated text *Strong KPZ universality for last-passage percolation*](https://github.com/nitromannitol/KPZ-universality/blob/da25e8f9c4893f5211330b84a2c29365deeadd5c/lpp/paper.pdf). Only the reference uses reversal. The proof assumes neither the identification theorem in that text nor candidate reversibility. For a general kernel satisfying (T1)–(T4), the earlier [identification reduction](../Lean/KSZ/Conclusion.lean) still requires comparison estimates. This distinction explains the scope of the result.

## Deferred work

The three remaining inputs let us defer foundational constructions of the Airy sheet and directed landscape, a proof of the rotated exponential scaling limit, and the general KPZ fixed-point uniqueness theorem. Any later effort to remove one of these inputs can target the corresponding IN interface independently.

Three other parts of the standalone manuscript have separate goals. They are outside the current dependency graph.

| Later project | First independent steps |
| --- | --- |
| §2 obstruction | Specify the bounded example, verify the support and moments, then prove the stopped-walk identity and its obstruction. |
| Theorem 1.3 for arbitrary kernels | Isolate (T1)–(T4) as a standalone interface. Generalize the parts of the comparison proof that currently use a lattice subsequential limit. |
| §7 nonlinear families | Split the three laws and update identities, isolate the cutoff estimates and then tackle the removal of the cutoff and the gradient counts. |
