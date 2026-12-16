# CMP-03 · A constant relative deletion loss suffices

In §5.1, `prop:copies` applies `eq:delete` and estimates a logarithmic
error tending to zero. [CMP03.copies](../../Lean/KSZ/Work/CMP03.lean)
obtains (T4) using a fixed relative error bound. This shortens the last
step of the deletion argument.

## Suggested replacement after the exterior estimate

For each pair of interpolation vertices, delete every site outside
the retained strip up to layer $H$ in the forward cone of the source.
There are at most $(H+1)^2$ sites to check. Only sites in the diamond
between the endpoints contribute. For any such exterior site, the
centering plane cancels between the two pieces and the full score.
The [exterior deficit](CMP-02.md) and the deletion bound show that the
fraction of exponential output lost is at most

$$
 (H+1)^2\exp\!\left(-\gamma\alpha H^{1/3} R^2/20\right)\le \tfrac12
$$

for all sufficiently large $H$ at fixed large $R$. Apply this in both
arrays. Their deleted outputs agree by induction over the cone, since
surviving marks coincide and missing parents contribute zero. Each full
output therefore lies between the common deleted output and twice that
value. Taking logarithms gives a normalized difference at most

$$
 \frac{\log 2}{\gamma\alpha H^{1/3}}\longrightarrow 0.
$$

This bound is uniform over the indicated endpoints. Spatial
interpolation preserves it.

## Scope of the Lean proof

- `compare_heights` proves the deterministic comparison for any retained
  set. `strip_height` specializes it using the actual lattice coordinates.
- `grid_estimate` uses $H=\lfloor Nh\rfloor$ and the exact divisor
  $\alpha H^{1/3}$. Its good set also imposes the almost sure mark and
  gradient conditions. There is no independence requirement between
  the two arrays.
- `copies` invokes CMP-01 and CMP-80. Counting the two bad arrays doubles
  the prefactor per center before the bounded-radius adjustment.
  Neither constant depends on the number of centers. No scaling
  invariance of the candidate law is needed.

The remaining lattice input is the compact sharp estimate in CMP-02
with positive constants. The model satisfies the paper's (PC), and
the lattice laws must converge along the chosen sequence of indices
tending to infinity. The deletion and limiting arguments use no other
probabilistic hypothesis.
