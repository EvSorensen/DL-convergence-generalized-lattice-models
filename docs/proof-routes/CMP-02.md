# CMP-02 · One compact estimate controls all exterior splits

In §5.1, the proof of `prop:copies` separates short legs and distant
stations using `eq:global`, then applies `eq:sharp` on the remaining
compact set. [CMP02.exterior_at](../../Lean/KSZ/Work/CMP02.lean) gives
a different proof using the lattice Monge inequality. The only tail
estimate needed for this step is the compact sharp estimate on the
time window $[-1,1]$ for durations in $[1,2]$.

The deterministic ingredient is
[`grid_monge_pointwise`](../../Lean/KSZ/Monge.lean). For ordered sources
on one layer, adjacent height differences on their common reachable
interval are ordered in the same way. Induct on the layer using the
monotonicity and unit Lipschitz bound of the update, with the edge
inequalities when a parent is missing. Summing over adjacent targets
gives Monge. The affine centering cancels.

## Suggested replacement for the exterior deficit argument

Work in slab units, with the center at zero. Write $M(p,q)$ for the
centered score from $p$ to $q$. Let $p=(0,x)$ and $q=(1,y)$, where
$|x|\le R/2+1$ and $|y|\le1$. Consider an exterior site $w=(u,s)$
reachable from $p$ and able to reach $q$, with $|s|>R$.

Add one slab before time zero. On layer $-1$ choose $a$ near $x$ and
$b$ near $0.9R\,\mathrm{sgn}(s)$. On layer $u$ choose $v$ near the
same moving position as $b$. Round each station with error at most
one in slab units. For $R\ge100$, the pairs $(a,w)$ and $(b,v)$
cross in either orientation. Monge and superadditivity give

$$
\begin{aligned}
 M(p,w)+M(w,q)
 &\le M(a,w)+M(w,q)-M(a,p)\\
 &\le M(a,v)-M(b,v)+M(b,q)-M(a,p).
\end{aligned}
$$

Here $(a,w)$ is feasible via $p$, and $(b,v)$ is in the compact
window. The two uncrossed pairs are therefore feasible as well.
The exterior site has disappeared from the right-hand side.

Each of the four scores on the right and the direct score $M(p,q)$
has duration between one and two. Apply the compact sharp estimate
simultaneously with error at most $R^2/100$. The horizontal distance
from $b$ to $q$ is at least $0.88R$ and $|x-y|\le0.52R$. The squared
rounding displacements for $(a,p)$ and $(b,v)$ cost at most eight
in total. Consequently the deficit is at least

$$
 (0.88R)^2/2-(0.52R)^2-5R^2/100-8 \ \ge\ R^2/20 .
$$

## Quantifiers and remaining input

`translated` moves the window by an integer number of stations,
enlarging its radius by one and preserving the law of the marks.
`exterior` uses the lattice scale $H=\lfloor Nh\rfloor$ at fixed
$R,h$. The bound $Ce^{-bR}$ is per center. The lattice threshold
works for every center and the event for a given center covers every
interpolation pair and every exterior site. No union over sites is
needed.

For the probability estimate take $R\ge500C+100$, parameter $a=R$
and spatial radius $R+1$. The duration factor is at most $2^{1/3}$,
absorbed into $C$. We need simultaneous control across the compact
time window. A bound for one fixed pair of times would be insufficient.
The extra slab is used only to estimate probabilities under each
marginal law. The two arrays need no agreement before time zero.

The remaining input `CompactSharp` is the indicated restriction of
LAT-80, including eventual feasibility and one unit of slack for the
vanishing deterministic error. The original paper can still use the
global estimate in the tightness argument. This simplification applies
to localization.
