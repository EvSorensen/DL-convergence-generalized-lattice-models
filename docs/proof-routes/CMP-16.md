# CMP-16 · Cover the enlarged interval directly

In §6.5, the last paragraph of the proof of `lem:regularity` first
estimates oscillation on an interval of length two and then covers $J^+$.
[CMP16](../../Lean/KSZ/Work/CMP16.lean) uses one grid for each scale.

## One excursion per center

Write $R=\log^2(1/\delta)$ and $s=\delta^{1/3}$. Use grid points
$-(R+2)+nd$ at the mesh width $d$. For two points of $J^+$ at distance
at most $d$, take the grid point just to the left of the first point.
Both points are within $2d$ of this center. If the oscillation exceeds
$b$, at least one increment from the center exceeds $b/2$ in absolute
value. For variance-two Brownian motion the resulting probability is at
most $8\exp(-b^2/(32d))$.

The excursion is measurable and uses only increments in the unit
neighborhood once $2d\le1$. This lets us apply `Transfer.event` directly
at each lower-barrier center. The pair sample's auxiliary Brownian path
is ignored by this event. For the output we use the law of the repinned
trial. Absolute motion on a box of length $s^2$ follows directly from
the normalized change estimate.

## Rates and scope

For $(d,b)=(4Rs^2,sR)$ the exponent is $R/128$. For
$\delta^{10}/2\le d\le\delta^{10}$ and $b=\delta^3$ it is at least
$\delta^{-4}/32$. Both suffice for a probability at most $m^{-1200}$
on the paper mesh. Use the same error exponent for localization. After
Hölder the bound is at most $m^{-700}$ per center. At most $m^{400}$
centers suffice, leaving room for the required $m^{-180}$ bound.

`variations` covers the input, output and lower barrier at both scales.
`motion` is two-sided on the enlarged domain. `tests_of_bounds` restricts
these estimates to the six tests used by the pin argument. For this
step the candidate needs only the zero-drift forward law at positive
rational durations, together with the grid envelope and subsequential
convergence. The reference uses DOV and DV. Neither the additive mean
nor upper-barrier oscillation is used here.

The manuscript could replace its two covers by the direct grid argument
above. The large numerical powers are convenient for the verification
and need not appear in the paper.
