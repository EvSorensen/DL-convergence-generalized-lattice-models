# FIN-04 · Passing from the vertex bound to joint convergence

[Theorem 1.1, `thm:main`](../../ksz.tex#L222-L236) · [End of its proof](../../ksz.tex#L1470-L1483) · [Lean proof](../../Lean/KSZ/Work/FIN04.lean#L191-L216) · [PR #37](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/pull/37)

`KSZ.Work.FIN04.joint_tendsto` works for any limiting kernel law. Under (PC), for each admissible rate, it assumes convergence of the deterministic data and weak convergence of the point kernels at the chosen scales. The identification of the limit as the directed landscape is separate.

## Where interpolation enters

The manuscript deduces joint convergence from the bound $\log(d)/(\gamma\alpha N^{1/3})$ for $d$ sources. This controls the error at lattice vertices. Interpolating a maximum need not give the maximum of the interpolants.

Let $T(K)$ retain $K$ and form all the limiting profiles from that same kernel and the limiting data. Each profile has its own finite nonempty set of labels and its own limiting start time. [`joint_seq`](../../Lean/KSZ/Work/FIN04.lean#L24-L68) considers any subsequence of samples satisfying the almost-sure vertex bounds along which the kernels converge to $K$. On compact windows strictly after each start, FIN-03 controls interpolation, and FIN-02 gives continuity of the maximum. Hence the actual joint outputs converge to $T(K)$.

For a bounded continuous test $f$, the error between testing the actual joint output and testing $T(M_N)$ therefore tends to zero uniformly over good samples with kernels in any fixed compact set. Otherwise a violating sequence has a subsequence with convergent kernels, contradicting the previous paragraph. [Tightness and the test estimate](../../Lean/KSZ/Work/FIN04.lean#L102-L189) give such a compact set with complement of probability at most $\delta$ uniformly in $N$. The complement costs at most $2\|f\|_\infty\delta$ in expectation. Continuity of $T$ gives the required joint law.

## Suggested addition after the scaled error bound

> On compact terminal windows strictly after each start, all interpolation vertices are eventually feasible. Tightness gives a common modulus of continuity on the relevant compact sets with arbitrarily high probability. Thus interpolating the vertex maxima differs by $o_{\mathbb P}(1)$ uniformly from taking maxima of the interpolated kernels. Apply the continuous mapping theorem to these maxima together with the kernel itself.
