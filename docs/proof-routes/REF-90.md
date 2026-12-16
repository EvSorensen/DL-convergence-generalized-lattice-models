# REF-90 · Keep the change of height until after the weak limit

[Manuscript §6.1, `lem:reference` and `eq:adjoint`](../../ksz.tex#L1517-L1575) · [Lean proof](../../Lean/KSZ/Work/REF90.lean#L28-L107) · [Claim #54](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/issues/54)

For the single reference law `REF01.DL dov`, `KSZ.Work.REF90.adjoint` and `balance` give the free and pinned pair identities at **every positive rational duration**. The inputs are the DOV witness and the DV graph limit for this same law. The [comparison](../../Lean/KSZ/HybridBridge.lean#L20-L39) uses a rational total time and steps of length $t/m^{36}$, $m\ge1$. This package does not assert the adjoint at an arbitrary irrational time.

## Manuscript argument

The paper integrates the input height at the lattice level. To pass the resulting infinite measure to the limit, the proof cuts off both profiles at the origin, takes a limit and exhausts the cutoffs.

## Lean argument

1. **Keep a probability law.** Write $B(0)=0$, $Y=Q_t B$, $h=Y(0)$ and $U=Y-h$ for the evolved sample and its centered profile. For a reduced time $t=a/b>0$, use physical scales $N=2b(n+1)$, so that $Nt=2a(n+1)$ is even. [Staggered reversal](../../Lean/KSZ/WalkReverse.lean#L86) and [alignment](../../Lean/KSZ/EvenMark.lean#L46) give invariance of the discrete triple under $(B,U,h)\mapsto(-U,-B,h)$.
2. **Take the limit before restoring the pin.** [Joint convergence along a subsequence](../../Lean/KSZ/WalkPin.lean#L65) retains the height change. [The involution is continuous](../../Lean/KSZ/PairMark.lean#L15-L56), even with the third coordinate in the extended real line. At the limit the height is finite. Restoring the second profile gives the pinned identity
   $$(B,Y)\ \stackrel{d}{=}\ (h-Y,h-B).$$
3. **Integrate last.** For each sample the substitution $c\mapsto-h-c$ preserves Lebesgue measure. Translating the reversed pair by $-h-c$ gives $(-Y-c,-B-c)$. [Integration in the height variable](../../Lean/KSZ/ReferenceIntegrate.lean#L28) therefore gives the free pair identity for all nonnegative measurable tests. Conversely, [restricting the first height to a unit interval](../../Lean/KSZ/ReferencePin.lean#L84) and subtracting it from both profiles recovers pinned balance. The height change can depend on both centered profiles.

[`lifted_flow`](../../Lean/KSZ/Work/REF90.lean#L38-L56) verifies that the translated output is the evolution from the translated input, on one full-probability set for all real offsets and spatial arguments at the fixed duration. The [barrier test](../../Lean/KSZ/BarrierBalance.lean#L114) swaps the two barrier laws and leaves the real shift fixed. Only the reference boundary laws need to coincide.

## From the pair law to the operator

Define $\mathfrak m$ as the image of $W\otimes dc$ by $(B,c)\mapsto B+c$. [Splitting off the pin](../../Lean/KSZ/Work/REF90.lean#L114-L165) recovers $(f-f(0),f(0))$ and its product law. In particular $\mathfrak m$ is $\sigma$-finite. Brownian sign symmetry and $c\mapsto-c$ make it invariant under negation.

For an independent kernel $K$ and a measurable version $Y$ of the pinned evolution, use $Z(f,K)=Y(f-f(0),K)+f(0)$. [The variational identity](../../Lean/KSZ/Work/REF90.lean#L169-L220) holds simultaneously at every spatial coordinate for almost every $(f,K)$ under $\mathfrak m\otimes\mathrm{DL}$. Write $Q_tG(f)=\mathbb E_K[G(Z(f,K))]$. Tonelli and the pair identity give the first equality below. Negating the free input gives the second.

$$
\int F\,Q_tG\,d\mathfrak m
=\int (\mathcal R G)\,Q_t(\mathcal R F)\,d\mathfrak m
=\int G\,(\mathcal R Q_t\mathcal R F)\,d\mathfrak m .
$$

[`operator_adjoint`](../../Lean/KSZ/Work/REF90.lean#L241-L279) allows infinite integrals. The case $F=1$ proves invariance of $\mathfrak m$. Changing the measurable version of the pinned evolution leaves the operator unchanged for $\mathfrak m$-almost every input, simultaneously for all tests.

## Suggestion for the authors

The proof can avoid passing an infinite measure to the limit by retaining the centered profiles and their height difference as above. For a statement at arbitrary real time, keep the manuscript’s approximation by even layer counts tending to the prescribed duration and justify joint convergence along that sequence. Exact rational alignment suffices for the Lean comparison.
