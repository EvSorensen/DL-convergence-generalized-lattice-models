# REF-08 · Local copies by extending the time interval

[Condition (T4)](../../ksz.tex#L242-L247) · [§5.1, `prop:copies`](../../ksz.tex#L1071-L1149) · [§6.1, `lem:reference`](../../ksz.tex#L1271-L1298) · [Lean proof](../../Lean/KSZ/Work/REF08.lean)

`KSZ.Work.REF08.reference` proves (T4) for the directed landscape. `KSZ.Work.REF08.copies` displays the coupling and its quantifiers. For any $h>0$, $R\ge1$ and finite set of centers, the coupling carries the whole landscape and one copy of each normalized section. Each copy agrees with its section **on all of** $[-R/2,R/2]$ except with probability at most $Ce^{-cR}$. The constants are uniform in the duration, radius, centers and their number. Groups of copies are mutually independent whenever their closed $R$-enlargements are pairwise disjoint.

## Manuscript argument

Section 6.1 applies the general lattice result from §5.1 to exponential last passage. In §5.1 a split very near either end of the slab can involve a short time interval. The proof uses a global upper bound for such splits and for distant vertices, then a sharp estimate in the interior. Finally it controls the loss caused by deleting exterior sites.

## Lean argument

In exponential last passage, if resampling changes a score, some maximizing path must leave the strip. Only its first exit, tracked backwards, matters. Extending the slab at both ends lets us test that exit using five scores, **all with durations in $[1,2]$**.

### A single parabolic estimate

Work at unit duration in moving coordinates, with center $z$. Call a field $M$ good if

$$
\left|M(s,x;t,y)+\frac{(x-y)^2}{t-s}\right|<\frac{R^2}{100}
$$

whenever $-1\le s<t\le2$, $1\le t-s\le2$ and $|x-z|,|y-z|\le R+2$.

For the landscape, translate $z$ to zero. On this window the weight in the DOV fluctuation estimate is at most $80R$ for $R\ge2$. Taking the tail parameter $R/10000$ bounds the failure probability by $Ce^{-cR}$ for $R\ge10000$. These loose constants suffice. The set of bad fields is closed in the topology of locally uniform convergence, since a witness to failure belongs to a compact set away from the time diagonal. By [REF-05](REF-05.md) and Portmanteau the same bound, with twice the prefactor, holds for all sufficiently large lattice sizes at fixed $R,z$.

### Why an exit is impossible

Take two arrays that agree inside the closed strip during $[0,1]$. Consider any grid endpoints $p=(0,x)$ and $q=(1,y)$ needed for interpolation. For large lattice sizes, $|x-z|\le R/2+1$ and $|y-z|\le1$.

Suppose the first array gives a strictly larger score. Follow a maximizing predecessor backwards from $q$ in that array. At a shared site both arrays add the same weight, so the strict advantage persists at the predecessor. It cannot persist to $p$, where the two starting scores coincide. At the first exterior vertex $v=(u,r)$ we have $0\le u\le1$ and $R<|r-z|\le R+1$, since a single step changes the moving coordinate by at most one.

Extend the endpoints along the characteristic to $a=(-1,a_x)$ and $b=(2,b_x)$, rounding so that $|a_x-x|,|b_x-y|\le1$. The path maximizes through $v$. Superadditivity on either side of $v$ and additivity of the centering give

$$
 M(a,p)+M(p,q)+M(q,b)\ \le\ M(a,v)+M(v,b).
$$

All five pairs lie in the good window. In particular the two durations on the right are $1+u$ and $2-u$. The left side is bounded below by

$$
 -2-(R/2+2)^2-3R^2/100.
$$

Since $|r-b_x|\ge R-2$ and $2-u\le2$, the right side is bounded above by

$$
 -(R-2)^2/2+2R^2/100.
$$

The lower bound exceeds the upper bound for $R\ge40$. Applying the argument in both directions proves exact equality of all required grid scores when both fields are good.

### From one strip to a joint coupling

Use independent fresh arrays outside each center's strip as in [CMP-01](../../Lean/KSZ/Work/CMP01.lean). For a fixed center the only failures to count are those of the original and its own resampling. The threshold on the lattice size can depend on the center, since the finite set is fixed before passage to the limit. No union bound over centers enters the error probability. [CMP-80](../../Lean/KSZ/Work/CMP80.lean) transfers the full coupling, including independence of the groups, and covers bounded radii by increasing the prefactor.

For $h>0$, set $q=h^{1/3}$ and replace the original field by

$$
 M_h(s,x;t,y)=q M(s/q^3,x/q^2;t/q^3,y/q^2).
$$

DOV scaling preserves its law. The normalized section of $M_h$ at time $h$ equals the unit-time section of $M$ pathwise. We can keep every copy and every agreement event unchanged.

## Consequences

The only external inputs are `IN02.Source` (DOV) and `IN03.Source` (DV) for the **same** reference law. This removes the dependency on CMP-03 for REF-08. The first-exit step needs the exact maximum recursion, and the final dilation uses reference scaling. The general candidate assertion in §5.1 remains a separate problem.

## Suggestion for the authors

Keep §5.1 for general limits. If a separate justification of the reference case is useful in §6.1, the key observation can be stated briefly.

> In exponential last passage, a change of score under exterior resampling forces a maximizing path to exit the strip. Extend the endpoints along the characteristic by one unit of time on each side. At the first exit traced backwards, superadditivity bounds the sum of the three original scores by the sum of two scores through the exit. All five time gaps lie in $[1,2]$. The parabolic cost of returning from the exit is at least $(R-2)^2/2$, whereas the original three segments cost at most $2+(R/2+2)^2$. Uniform errors below $R^2/100$ therefore exclude such an exit for large $R$.
