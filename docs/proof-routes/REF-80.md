# REF-80 · Four properties of the reference law

[Theorem 1.3](../../ksz.tex#L463-L491) · [Reference lemma in §6.1](../../ksz.tex#L1517-L1544) · [Lean proof](../../Lean/KSZ/Work/REF80.lean)

`KSZ.Work.REF80.reference` proves the first assertion of `lem:reference` for one directed landscape law. Its two inputs are the DOV source and the DV source with that law as its limit. The transpose and adjoint assertions are separate results in [REF-07](REF-07.md) and [REF-90](REF-90.md).

## Where the proof differs

The paper obtains all four properties by applying the general lattice results to exponential last passage. For the reference law alone we can use a shorter argument.

- **(T1)** Restrict the DOV field to whole time slabs. The slabs may share endpoints. Composition holds on one event for every real cut and every endpoint pair. DOV gives attainment as well. This extra conclusion is specific to the reference proof.
- **(T2)** Restore the parabola and use DOV symmetries and the compact fluctuation bound as in [REF-02](REF-02.md).
- **(T3)** Use [exponential convergence](REF-05.md) for stationary increments. After integrability, independent composition and scaling force the zero-drift mean to vanish. The shear gives the unpinned mean $hm^2/4$ for all $h>0$ and $m\in\mathbb R$ as in [REF-06](REF-06.md).
- **(T4)** Extend the slab at both ends before testing exits in exponential last passage, as in [REF-08](REF-08.md). For each duration, radius and finite set, all the groups use one coupling. The agreement probability is per center.

## Use in the comparison

`Properties.uniform` takes the larger prefactor and the smaller decay rate in (T2) and (T4). This bounds both errors since the threshold and radius are positive. The transposed box event on $I\times J$ is the forward box event on $J\times I$ because the restoring parabola is symmetric. This argument needs no transpose invariance of a candidate.

The paper can retain its general lattice argument. The direct proof separates the construction of the reference from the task of proving the four conditions for a subsequential limit. Only the former is established here.
