# Particle targets and exponential last passage

This is part of the replacement for the exponential input in Lemma 6.1.
The result is finite and exact. The scaling limit requires additional arguments.

## Statement

In a finite system of particles with positions strictly decreasing in the
zero-based label, prescribe any finite family of weak lower bounds on positions
at a common nonnegative time. Lean proves in
`Particles.joint_probability` that the joint probability equals the probability
that every chain of required lattice sites has total weight at most that time.
In `Particles.joint_last_passage`, when this region lies between a set of
lower corners and a set of upper corners with all pairs comparable in the
required direction, this becomes the joint event that every corresponding
source-charged exponential height is below or equal to the time. The same
environment occurs in every height.

## Argument

1. Write the column of particle $j$ as $y_j+j$. A threshold $z$ for this
   particle has upper corner $(z+j,j)$. Keep the sites weakly below an upper
   corner and strictly ahead of the current column in their row. This set is
   empty exactly when all thresholds hold.
2. Each legal attempt erases its next site if required. An attempt at a
   blocked particle uses a clock at the current site outside the task set.
   The clocks in the set are exactly its minimal sites. Thus the first-jump
   formula of [FIRST-JUMP](FIRST-JUMP.md) applies with one clock per label.
3. For a system of $n$ particles, a specific word of $k$ clock labels has
   mass $e^{-nt}t^k/k!$. Splitting the series by the first label shows that
   the success probability satisfies the same integral recursion. If the
   difference of two bounded solutions is bounded by $a e^t$, the recursion
   improves the bound to $a e^t n/(n+1)$. Iteration gives uniqueness even
   when some attempts do nothing.
4. A nonempty finite chain has first and last elements. Hence a chain in
   the union of the rectangles fits in one of the rectangles. In a rectangle,
   nonnegativity allows the upper corner to be appended to a chain. Removing
   this corner gives the two predecessor rectangles and the recursion for
   `KSZ.Work.REF04.bothHeight`. The initial corner contributes its own weight.
5. Map the original independent uniform marks through the exponential quantile.
   Independence and the one-site distribution give the product clock law.
   Positivity holds almost surely simultaneously on the countable lattice.

## Files and dependencies

The files in `DOV/KSZUnconditional/` are `Word`, `Renewal`, `Encoding`,
`Series`, `ParticleTasks`, `ParticleLaw`, `ParticleTargets`, `Rectangle`
and `LawRectangle`. The particle law is the TASEP law in
[KPZ-directed-landscape](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/8161c07f773f84cf28ac802f5cd94ade7542357f/lean/KPZDirectedLandscape/TASEP).
In the local Lean 4.36 port the old uniform probability mass function is
defined by its constant mass on a finite nonempty set. Its one-point masses
have been checked against the uniform measure in this version of Mathlib.
The branch still requires a reproducible build for this upstream dependency.
