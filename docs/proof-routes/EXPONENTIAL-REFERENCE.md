# The symmetric exponential reference limit

## Result

Appendix A (`sec:packed`) supplies the exponential limit used in
Lemma 6.1. The Lean proof through
`KSZ.Unconditional.exponential_convergence` in
`DOV/KSZUnconditional/Reference.lean` uses the constructed reference
law, a criterion for identifying fields, and the packed-height limit
for the finite particle system. There is no input asserting convergence
of exponential last passage. [Identification](../../DOV/KSZUnconditional/Identification.lean)
instantiates the criterion with the DOV field law.
[Conclusion](../../DOV/KSZUnconditional/Conclusion.lean) specializes the
packed-height limit to the lattice mesh and applies both proofs.

## From the finite formula to the whole field

1. [The finite distribution](PARTICLE-TARGETS.md) and
   [the rounding estimates](PACKED-WEDGES.md) give the exact
   particle event. The positive time gap implies all corner pairs are
   eventually comparable. At small mesh the observation labels are
   admissible. These statements are uniform over the finite array.
   See `Locations.lean` and `Causal.lean`.
2. The proof in `Moving.lean` bounds the probability of a sequence of
   sample events using only weak convergence of the induced kernel laws.
   Remove samples in a set of vanishing probability. For each starting
   index, take the closure of the set of fields arising from all remaining
   events at later indices. Portmanteau applies to this fixed closed set.
   Then use continuity from above and a diagonal sequence to pass to the
   intersection. This allows a source weight that is not a function of the
   interpolated field.
3. Apply the bound twice. For success, nonnegativity lets us drop the
   source weight. For failure, increase each threshold by the same positive
   amount and exclude any source whose contribution exceeds half that
   amount. The union bound for the finitely many exponentials tends to
   zero. The sites may depend on these thresholds, but their limits do
   not. On a converging sequence of fields, all the moving evaluations
   converge. See `Tests.lean`, `Margins.lean` and `Distribution.lean`.
4. Let the threshold increment decrease to zero for the reference law.
   This identifies the distribution functions including any discontinuities.
   `Enumerate.lean` returns from the rightmost frame to the original
   stations and starting time, using one translation of the whole field.
5. `Reference.lean` applies the criterion to each subsequential limit.
   Composition, independence, stationarity and tightness come from lattice
   estimates proved before the reference law enters the general comparison.
   Thus the exponential reference argument does not use the result that
   it supplies to the subsequent switching proof.

The reverse inequality in the manuscript uses strict inequalities
followed by right continuity. Lean directly compares a closed event
with shifted thresholds and then intersects the decreasing events.
The same argument applies with atoms in the limiting law.
