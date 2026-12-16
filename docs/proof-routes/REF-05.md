# REF-05 · From DV graphs directly to exponential kernel convergence

[Manuscript §6.1, proof of `lem:reference`](../../ksz.tex#L1530-L1543) · [Lean proof](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/blob/d55b96b663a16b7a4b852e6cba41c64975e66bba/Lean/KSZ/Work/REF05.lean#L317-L347) · [Proof PR #47](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/pull/47)

Lean checks weak convergence of the entire sequence of interpolated exponential kernels in the compact-open topology on $s<t$. The theorem `KSZ.Work.REF05.convergence` takes the graph limit `IN03.Source DL` from [Dauvergne–Virág, Corollary 16.1](https://arxiv.org/pdf/2104.08210v4#page=123). The proof of that external result remains outside this formalization.

## Manuscript argument

The paper first uses the lattice estimates to obtain continuous subsequential limits. On a joint convergent coupling, approximating lattice vertices identify each limit with the landscape.

## Lean argument

1. **Read the height at a moving pair.** Suppose the graphs converge to the graph of a continuous kernel $K$ and the endpoints converge to a pair with $s<t$. A nearby point on the limit graph has the same limiting endpoint coordinates. The weight in the fifth coordinate of the DV embedding stays bounded away from zero along this sequence. Inverting the height compression gives convergence to $K(s,x;t,y)$.
2. **Interpolate.** All sixteen vertices used by the interpolation are eventually feasible and approach the same pair. Each height has the same limit, hence so does their convex combination. A failure of uniform convergence on a compact set would produce a sequence of offending points with a convergent subsequence, contradicting this moving-point assertion.
3. **Pass to laws.** For a closed kernel event $C$, let $D_m$ be the closure of the graphs obtained from matched realizations at indices $n\ge m$ whose interpolants belong to $C$. These sets decrease. If the graph of $K$ belongs to every $D_m$, choose approximating graphs with indices tending to infinity. Their interpolants converge to $K$, so $K\in C$. The DV upper bound applied to each $D_m$, followed by continuity from above, gives the closed-set inequality for $C$.

## Consequences

The exponential convergence step needs neither an independent tightness argument nor a joint coupling as input. The [plan change](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/pull/46) removes LAT-91 only from REF-05. General kernels still require their own midpoint control. The argument uses full graph convergence, the exact exponential mesh correspondence and a strictly positive limiting time gap. It says nothing about convergence on the diagonal.

## Suggestion for the authors

The existing proof is short because tightness is available earlier in the paper. If the authors want to isolate the exponential identification, they could add the following observation after the normalization.

> In fact, for the exponential model the graph limit already yields local uniform convergence in distribution on $s<t$. On a coupling with convergent graphs, every sequence of mesh vertices approaching an interior pair has heights converging to the unique value on the limiting graph there. The same holds for all the vertices used in interpolation. Compactness then gives uniform convergence on each compact subset.

For this coupling formulation cite [Dauvergne–Virág, Lemma 16.2(i)](https://arxiv.org/pdf/2104.08210v4#page=123). The closed-set argument above uses Corollary 16.1 alone.
