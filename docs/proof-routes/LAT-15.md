# LAT-15 · Only charge the two outer branches

## Result

Section 5, in the proof of tightness (the parabolic deficit and endpoint
perturbation). In `KSZ.Work.LAT15`, `modulus` proves the lattice estimate
under PC and the stationary source. For each exceptional probability the
score bound is independent of depth. At every sufficiently large depth
\(J\), for all sufficiently large \(N\) depending on that depth, the
oscillation over displacements at most \(4^{-J}\) is bounded by
\(C(1+J)2^{-J/3}\).

## Argument

The paper cuts the full tree and keeps the middle chain when replacing
the ends. Instead, first change just the left endpoint. At the root cut,
keep the right child intact. Superadditivity absorbs it into the new
score as soon as the left comparison is proved. Repeat on the leftmost
branch. This costs at most \(J\delta_N\) in cuts. The right endpoint
has the symmetric bound. The proof of `follow` also propagates
reachability, so every application of superadditivity is feasible.

Here are two useful details concerning uniformity.

* Write \(q=2^{-1/3}\). With \(b=\varepsilon/8\) and \(K=2T+2\),
  the duration at level \(j\) lies between
  \(3b2^{-j}-1/N\) and \((K-2)2^{-j}+1/N\).
  The **outward** mesh allowance is preserved by flooring the midpoint.
  For fixed depth the mesh can be made small enough that both fractions
  are at most \(3/5<q^2\). The exact parabolic deficit at that fraction
  then propagates \(B\sqrt{1+J}\,q^{2j}\) to both children.
  A change by \(4^{-J}\) at the terminal endpoint preserves the
  duration range \([b2^{-J},K2^{-J}]\). The displacement bound holds
  with \(B+1\). The sharp estimate supplies feasibility and the connector
  cost together.
* Use one sharp event with minimum duration \(b2^{-J}\) for all levels.
  The logarithmic cost at level \(j\) is bounded by a constant times
  \(1+j\). Use that bound at the root before replacing it by \(1+J\)
  along the induction. This keeps the root bound independent of depth.
  The vanishing errors can be absorbed at fixed depth.

Finally compare both pairs with the common pair formed from the new
start and old end. Its duration is at least \(\varepsilon/2\), so it
also has its own tree on the same event. This proves both inequalities
in `deterministic` without any independence between the trees.

## Suggestion

The manuscript can replace the full chain comparison by the one-endpoint
argument, provided it invokes confinement simultaneously for roots with
minimum duration halved. This saves the sum of errors over all leaves.
It does not interchange the lattice and depth limits.
