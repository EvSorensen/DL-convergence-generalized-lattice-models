# REF-90 · Keep the change of height until after the weak limit

[Manuscript §6.1, `lem:reference` and `eq:adjoint`](../../ksz.tex#L1271-L1329) · [Lean proof](../../Lean/KSZ/Work/REF90.lean#L28-L107) · [Claim #54](https://github.com/EvSorensen/Bartek-Evan-Xiaolin-Directed-Landscape/issues/54)

For the single reference law `REF01.DL dov`, `KSZ.Work.REF90.adjoint` and `balance` give the free and pinned pair identities at **every positive rational duration**. The inputs are the DOV witness and the DV graph limit for this same law. The [comparison](../../Lean/KSZ/HybridBridge.lean#L20-L39) uses a rational total time and steps of length $t/m^{36}$, $m\ge1$. This package does not assert the adjoint at an arbitrary irrational time.

## Manuscript argument

The paper integrates the input height at the lattice level. To pass the resulting infinite measure to the limit, the proof cuts off both profiles at the origin, takes a limit and exhausts the cutoffs.

## Lean argument

1. **Keep a probability law.** Write $B(0)=0$, $Y=Q_t B$, $h=Y(0)$ and $U=Y-h$ for the evolved sample and its centered profile. For a reduced time $t=a/b>0$, use physical scales $N=2b(n+1)$, so that $Nt=2a(n+1)$ is even. [Staggered reversal](../../Lean/KSZ/WalkReverse.lean#L86) and [alignment](../../Lean/KSZ/EvenMark.lean#L46) give invariance of the discrete triple under $(B,U,h)\mapsto(-U,-B,h)$.
2. **Take the limit before restoring the pin.** [Joint convergence along a subsequence](../../Lean/KSZ/WalkPin.lean#L65) retains the height change. [The involution is continuous](../../Lean/KSZ/PairMark.lean#L15-L56), even with the third coordinate in the extended real line. At the limit the height is finite. Restoring the second profile gives the pinned identity
   $$(B,Y)\ \stackrel{d}{=}\ (h-Y,h-B).$$
3. **Integrate last.** For each sample the substitution $c\mapsto-h-c$ preserves Lebesgue measure. Translating the reversed pair by $-h-c$ gives $(-Y-c,-B-c)$. [Integration in the height variable](../../Lean/KSZ/ReferenceIntegrate.lean#L28) therefore gives the free pair identity for all nonnegative measurable tests. Conversely, [restricting the first height to a unit interval](../../Lean/KSZ/ReferencePin.lean#L84) and subtracting it from both profiles recovers pinned balance. The height change can depend on both centered profiles.

[`lifted_flow`](../../Lean/KSZ/Work/REF90.lean#L38-L56) verifies that the translated output is the evolution from the translated input, on one full-probability set for all real offsets and spatial arguments at the fixed duration. The [barrier test](../../Lean/KSZ/BarrierBalance.lean#L114) swaps the two barrier laws and leaves the real shift fixed. Only the reference boundary laws need to coincide.

## Suggestion for the authors

The proof can avoid passing an infinite measure to the limit by retaining the centered profiles and their height difference as above. For a statement at arbitrary real time, keep the manuscript’s approximation by even layer counts tending to the prescribed duration and justify joint convergence along that sequence. Exact rational alignment suffices for the Lean comparison.
