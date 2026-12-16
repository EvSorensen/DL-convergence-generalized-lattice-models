# LAT-16 · Mixed boundary transform

[Manuscript §3.3, `eq:mixed`](../../ksz.tex#L793-L805) · [Lean proof](../../Lean/KSZ/Work/LAT16.lean) · [KSZ, Proposition 3.2](https://arxiv.org/pdf/2612.24334v1#page=19)

`KSZ.Work.LAT16.rains_ejs : KSZ.Work.IN01.Source` adapts the change of measure in [Bartosz Kołodziejek’s Lean project](https://github.com/kolodziejek/lattice-growth-lean/blob/d1ca9e2c3dead7cdadb3d2f2a2de76c873b54132/LatticeGrowth/Stationary/RainsEJS.lean). The proof uses this project’s finite arrays, recursion and staircase law. There is no new library dependency.

Write $H$ for the terminal height and $B,L,T,R$ for the sums along the bottom, left, top and right sides, with all increments oriented in increasing coordinates. The two telescoping paths give $H=B+R=L+T$. Thus the new exponent after tilting the two input sides satisfies

$$aB+bL-(a+b)H=-bT-aR.$$

The quantile characterization implies monotonicity in the mark. Together with the sampling identity, this gives exactly the hypotheses of [`LAT01.route_law`](../../Lean/KSZ/Work/LAT01.lean). Sweeping the rectangle under the untilted law leaves the top and right arrays independent with the original edge laws.

Rather than compute their unnormalized transform separately, Lean recognizes the normalized output densities at $-b,-a$. Both integrate to one. The remaining constant has logarithm $m(K_μ(-b)-K_μ(a))+n(K_ν(-a)-K_ν(b))$. Empty products and sums include zero-length sides. Only the four finite moments in `IN01.Admissible` are used, even at endpoints.

The manuscript already gives this argument. The change is in the formal dependency of [Theorem 1.1](../../Lean/KSZ/Work/END04.lean), which now supplies the transform internally.
