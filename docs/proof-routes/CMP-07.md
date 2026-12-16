# CMP-07 · One bound for the change and all remote maximizers

[§6.2, `eq:change` and `eq:far`](../../ksz.tex#L1580-L1603) · [§4.3, fixed cuts](../../ksz.tex#L1148-L1159) · [Lean proof](../../Lean/KSZ/Work/CMP07.lean)

`KSZ.Work.CMP07.Bound.estimates` gives both inequalities for a unit interval, including ties between maximizers. The constants are uniform in the positive duration, spatial orientation, interval location and deterministic drift with Lipschitz bound $K$. The reference case follows from `REF02.normalized_boxes`. For a convergent subsequence of lattice laws, the remaining input is `GridBoxes`, the fixed-cut part of LAT-80.

## Manuscript argument

The proof partitions the starting positions into unit boxes. It first estimates the upper and lower tails of the change, then compares each distant box with the diagonal to exclude remote maximizers. It uses thresholds of order $a+j^2$ in box $j$.

## Lean argument

Let $I=[z,z+1]$, $f=B+g$ and $k$ be either normalized kernel, with the two spatial arguments exchanged for the transpose. Write

$$
S(x,y)=f(x)+k(x,y)-f(y).
$$

Fix $t\ge1$. For each integer $j\ge0$, use the two start intervals $[z+j,z+j+1]$ and $[z-j-1,z-j]$. On each interval bound $|k(x,y)+(x-y)^2|$ by $t+j$ simultaneously for $y\in I$. Also bound $|B(v)-B(z)|$ by $t+j$ for $|v-z|\le j+1$. The Brownian failure probability is at most

$$
8\exp\left(-\frac{(t+j)^2}{4(j+1)}\right)\le8e^{-(t+j)/4}.
$$

By (T2) the two kernel failures together cost at most $2Ce^{-c(t+j)}$. One geometric sum yields an exceptional probability at most $C'e^{-c't}$. This union bound works for any coupling of the two marginal laws.

Off this event, set $d=|x-y|$. Since $j\le d+1$, for **every** $K$-Lipschitz drift,

$$
|S(x,y)+d^2|\le3(t+j)+Kd\le D_Kt+d^2/2,
\qquad D_K=6+(K+3)^2.
$$

Put $L=D_Kt$. We obtain

$$
-L\le S(y,y)\le \sup_x S(x,y)\le L,\qquad
S(x,y)\ge S(y,y)\ \Longrightarrow\ d^2\le4L.
$$

This proves both conclusions by taking $L=a/4$ and $L=a^2/4$, respectively, increasing the prefactor for bounded thresholds. In fact the second estimate controls every competitor tying or beating the diagonal. Continuity and restriction to a compact interval give attainment. `Bound.ae_realized` covers all targets and all the allowed drifts on one full-measure event at a fixed duration and orientation.

For $R\ge1$, taking $L=R/16$ gives $d\le\sqrt R/2\le R/2$ and $|\sup_x S(x,y)|\le R$. Thus `Bound.half_window` allows the restriction and clipping in §6.2 with failure probability at most $C'e^{-c''R}$. Replacing that kernel section by a coupled copy is the next step in CMP-08.

## How the box input enters

`GridBoxes.fixedCut` uses four products of shifted unit intervals to cover all spatial interpolation neighbors at the rounded cut. On a fixed pair of intervals the parabolic correction changes by a deterministic error tending to zero. `boxes_of_tendsto` adjoins the varying duration to the law and applies Portmanteau to the open event of a strict exceedance. The index at which the lattice bound starts may depend on the intervals, duration, level and slack. The constants in the final estimate do not.

`comparison` uses common constants for both evolutions. The proof does not use a symmetry of the candidate or any additional external result. The grid estimate itself remains open.

## Suggestion for the authors

The two estimates in §6.2 can share the same exceptional event. Here is a short version using the score $S$ defined above.

> In boxes at distance $j$ from the target interval, bound both the Brownian oscillation from the left endpoint and the absolute parabolically corrected kernel by $t+j$. For $t\ge1$ the failure probabilities sum to $Ce^{-ct}$. Absorbing the linear errors into half the parabola gives $S(x,y)\le C_Kt-|x-y|^2/2$ and $S(y,y)\ge-C_Kt$. Thus the absolute change is at most $C_Kt$ and every maximizer is within $2\sqrt{C_Kt}$ of its target.
