# LAT-12 · Sum over integer box indices

In §4.3, `lem:scaled`, [LAT12.global_envelope](../../Lean/KSZ/Work/LAT12.lean)
deduces `eq:global` from the separated-box estimate `eq:two-box` at a
single speed. `canonical_boxes` derives `TwoBox` from LAT-11 at zero
tilt. `global_pc` therefore gives the bound on the actual PC model
with only the original mixed transform as an external input. The
normalization cancels in `LAT10.centeredHeight_zero_eq_grid_mul`,
so both estimates use the same environment and centering plane.

## Suggested replacement for the counting paragraph

Fix $T\ge1$. At depth $d\ge0$ use
$m=\max(1,2TN/2^d)$. For any positive layer gap $Nh\le 2TN$,
choose $2^d\le 4T/h<2^{d+1}$. Then $m\le Nh\le 2m$, also when
$Nh=1$. Partition each layer coordinate and each moving coordinate
into intervals of widths $m$ and $m^{2/3}$, respectively. Denote the
four integer interval indices of the endpoints by $p_1,\ldots,p_4$.
Use the box estimate with parameter

$$
 a+\frac{d+2\sum_{i=1}^{4}\log(1+|p_i|)}{b},
$$

where $b$ is its exponential rate. The resulting exceptional probabilities
sum to at most $C'e^{-ba}$ since the weights are
$e^{-d}\prod_i(1+|p_i|)^{-2}$. Pairs whose temporal centers are more
than $4m$ apart cannot contribute.

Each time index has absolute value at most $1+T2^d$.
The corresponding spatial estimates are $1+\beta|x|2^d$ and
$1+\beta|y|2^d$. Thus the enlarged parameter is bounded by

$$
 C_T\left[a+\log_+(1/h)+\log(2+|x|+|y|)\right].
$$

Writing $D$ for the signed difference of the spatial box centers,
$|\beta N^{2/3}(y-x)-D|\le m^{2/3}$. Absorb the resulting error
in the positive term. After normalization the negative coefficient
in `transfer` is $b\beta^2/(2\alpha)$. For the final common rate take
$\gamma=\min(b,b\beta^2/(2\alpha))$.

## Scope

For each fixed $T,N=n+1,a$ one event covers all feasible pairs,
including arbitrary spatial endpoints. The decay rate can be chosen independently
of $T$. This replaces the count of boxes meeting each unit interval
with a product of four summable series. It needs no independence
between boxes and uses no compact sharp bound.
