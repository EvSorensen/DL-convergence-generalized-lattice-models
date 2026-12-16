# LAT-08 · Minkowski excess-allowance reduction and finite-sum stopped chain

[Manuscript §4.1, Proposition `prop:point` (`eq:point`)](../../ksz.tex#L1029-L1049) · [Lean proof](../../Lean/KSZ/Work/LAT08.lean)

`KSZ.Work.LAT08` closes the late-cut restart recursion (`LAT07.restart`) throughout any closed set `K` contained in the open velocity range `(b.velocity J.hi, b.velocity J.lo)` and combines the lower and upper halves to prove `‖G(0, z) - f(z)‖_p ≤ C p n^(1/3)` (`point_moment`, and `point_moment_from` for arbitrary sources `src : Site`).

## Minkowski allowance reduction and finite-sum stopped propagation

### Manuscript argument

In [`ksz.tex:1029-1049`](../../ksz.tex#L1029-L1049), the paper iterates the nonlinear restart inequality
$$
r_p(z) \le C p n^{1/3} + \left(\mathbb E[r_p(W)^p]\right)^{1/p}
$$
by defining a Markov chain $(Z_k)_{k \ge 0}$ with deterministic layer sizes $n_{k+1} = n_k - \lfloor \lambda n_k \rfloor$, stopping at $\tau = \inf\{k : Z_k \notin \text{cone}(K_1) \text{ or } n_k < n_0\}$, accumulating the geometric sum of additive terms $\sum_{k=0}^{T-1} C p n_k^{1/3} \le C' p n^{1/3}$ along the chain via repeated triangle inequalities, and bounding the terminal cost $(\mathbb E[r_p(Z_\tau)^p])^{1/p}$ using the first-exit probabilities $\mathbb P(\tau = j, Z_j \notin \text{cone}(K_1)) \le C \exp(-c n_j)$.

### Lean argument

1. **Minkowski allowance reduction (`excess_allowance_step`).** Fix $q = 1 - \lambda / 2 \in (0, 1)$ and $D = C / (1 - q^{1/3})$, so that $C + D q^{1/3} = D$ and $m \le q n$ implies $C p n^{1/3} + D p m^{1/3} \le D p n^{1/3}$. Define the excess above the deterministic allowance,
   $$
   e_p(w) = \max\!\left(r_p(w) - D p (w_1 + w_2)^{1/3},\, 0\right).
   $$
   On the support of the next-site kernel (where $w_1 + w_2 = m$), we have $r_p(w) \le e_p(w) + D p m^{1/3}$. Applying Minkowski's inequality in $L^p(\mu)$ gives
   $$
   \left(\mathbb E[r_p(W)^p]\right)^{1/p} \le \left(\mathbb E[e_p(W)^p]\right)^{1/p} + D p m^{1/3},
   $$
   and hence $e_p(z) \le (\mathbb E[e_p(W)^p])^{1/p}$. Raising both sides to the $p$-th power yields the **linear** subharmonic inequality
   $$
   \Phi(z) := e_p(z)^p \le \mathbb E[\Phi(W)]
   $$
   for every finite real $p \ge 1$.
2. **Finite-sum stopped mass propagation.** Rather than constructing an infinite-product path space for the stopped Markov chain, the Lean proof propagates the finitely supported surviving mass `survMass k` and first-exit mass `exitMass k` across the finite layer sets `layerSet (sizeAt lam n k)` up to the deterministic bounded-size step $T = \min\{k : n_k < n_1\}$ (where $n_1 = \max(n_0, \lceil 2 / \lambda \rceil + 2)$ guarantees uniform strict shrinkage $n_{k+1} \le q n_k$ for all $k < T$ without referencing any direction condition). Iterating the linear subharmonic inequality by induction on $j \le T$ yields directly
   $$
   \Phi(z_0) \le \sum_{l=1}^{T} \sum_{w \in \text{layerSet}(n_l)} \text{exitMass}(l, w)\, \Phi(w) + \sum_{w \in \text{layerSet}(n_T)} \text{survMass}(T, w)\, \Phi(w).
   $$
3. **Defect-tracking first-exit bound.** To prove the first-exit union bound without path-space events, the proof introduces the no-big-jump surviving mass `goodMass k` (keeping only transitions with $|\rho_{r+1} - \rho_r| \le \theta_r$, where $\theta_r = c_2 (n_j / n_r)^{1/6}$ satisfies $\sum_{r < j} \theta_r \le d / 2 < d$). Mass in `goodMass k` stays within distance $\sum_{r < k} \theta_r$ of the initial direction (`goodMass_dist_le`), so any exit at step $j$ either already came from the defect `survMass (j-1) - goodMass (j-1)` or makes a big jump exceeding $\theta_{j-1}$ at step $j-1$. Induction on the defect gives
   $$
   \sum_{w} \text{exitMass}(j, w) \le \sum_{r < j} \sum_{z} \text{survMass}(r, z)\, \mathbb P_z\bigl(|\rho(W) - \rho(z)| > \theta_r\bigr).
   $$
   Each transition is bounded by $C_{\text{tail}} \exp(-c_3 n_j - \gamma (j - 1 - r))$ via `LAT07.restart`'s uniform cubic landing tail (`jump_exponent_lower`), summing to $C_4 \exp(-c_3 n_j)$.
4. **Disjoint `p`-th moment exit costs.** Applying `LAT06.point_lower_moment_crude_zero` gives $\Phi(w) \le (C_{\text{cr}}(n_l + p))^p$ on layer $n_l$. The polynomial-exponential absorption `(n_l + p)^p exp(-c_3 n_l) ≤ (M p)^p exp(-(c_3/2) n_l)` and injectivity of `l ↦ n_l` yield $\Phi(z_0) \le A_5 (C_5 p)^p$ after summing the disjoint first-exit and bounded-size $p$-th moment costs **before** taking the $p$-th root, giving $e_p(z_0) \le A_5 C_5 p$ and hence $r_p(z_0) \le (D + A_5 C_5) p n^{1/3}$.

## Consequences

- The result matches the exact statement of Proposition `prop:point` (`eq:point`) for every closed subset $K \subseteq (v_{J.\text{hi}}, v_{J.\text{lo}})$ (including endpoints), every `e : Environment`, every `n = i + j ≥ 1`, and every finite real `p ≥ 1`, plus translation invariance (`point_moment_from`) for arbitrary sources `src : Site`.
- The proof eliminates the need to construct a product-space stopped Markov chain or to manage $L^p$ triangle inequalities across random stopping times; all randomness is pushed through the finite-sum marginal kernels `LAT07.nextSiteKernel`.
- No new hypotheses or dependencies are introduced; in fact `LAT08` depends only on `LAT04`, `LAT06`, and `LAT07` (and transitively `LAT03` via `LAT07`).

## Suggestion for the authors

The Minkowski allowance reduction $e_p(z) = (r_p(z) - D p n^{1/3})_+$ is a clean three-line simplification that turns the nonlinear restart recursion into a genuine supermartingale/subharmonic inequality $e_p(z)^p \le \mathbb E[e_p(W)^p]$ without needing to keep track of a running deterministic sum along the stopped chain. The authors may optionally adopt it in §4.1, though the existing paper proof is already clear and self-contained.
