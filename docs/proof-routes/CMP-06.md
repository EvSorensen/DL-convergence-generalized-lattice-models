# CMP-06 · Mean height at every drift

In §5.2, `prop:forward`, the last step of (T3) is the expectation at the
origin. [CMP06.evolution](../../Lean/KSZ/Work/CMP06.lean) gives
`REF06.BrownianEvolution` for every candidate satisfying the hypotheses
of [CMP-05](CMP-05.md), with the permitted stationary input `IN01.Source`.
It includes integrability and the identity $\mathbb E P_h B_m(0)=hm^2/4$
for each $h>0$ and $m\in\mathbb R$.

## The expansion needs only a second derivative at zero

The manuscript bounds a cubic Taylor remainder. In `center_limit` write
$F(s)=v\mathbb E_{\mu_s} X+(1-v)\mathbb E_{\nu_{-s}} Y$ along the
original characteristic. The subscripts denote exponential tilts with
parameters $s$ and $-s$. The tilt identities give $F'(0)=0$ and $F''(0)=D$.
The mean-value estimate applied to $F(s)-Ds^2/2$ gives

$$
 F(s)-F(0)=Ds^2/2+o(s^2).
$$

For $k=\lfloor Nh\rfloor$ and $i=\lfloor vk\rfloor$, the plane
difference equals $k(F(s)-F(0))$ plus $i-vk$ times the change in the
difference of the two means. The latter term vanishes after scaling.
Use $s=\theta N^{-1/3}$ and $m=2\alpha\theta$. The zero tilt is
included. No additional moment assumption enters this calculation.

## A uniform bound for the moving observation station

The second moment argument follows the paper. Apply LAT-04 at the
floored tilted characteristic. The Lipschitz bound on the velocity gives
$|i-\lfloor v_s k\rfloor|\le 1+L|s|k$, of order $N^{2/3}$ at fixed
$h$ and $\theta$. Transfer to $i$ using the exact product
law on the output layer and $(u+v)^2\le 2u^2+2v^2$. No independence
between the correction and the first height is needed.
For the scaled pin $Z_N$, `pin_moments_uniform` proves

$$
 \mathbb E (Z_N-\mathbb E Z_N)^2
 \le A h^{2/3}+B |\theta| h.
$$

The constants are independent of duration, tilt and environment.
The first applicable lattice size may depend on duration and tilt.
`pin_tails` gives an explicit $M/R$ bound on the absolute first moment
above every cutoff $R>0$ with one common lattice threshold.

## Passing to the limit

The pin laws live on the extended line. The proof clips at both ends
before passing to real values, so the test functions are continuous
even at infinity. The second moment bound controls the clipping error.
`rational_mean` applies this argument to the actual CMP-05 pin.
For real $h>0$, set $a=h^{1/3}$. Apply the unit result to the dilated
candidate at drift $am$ and scale heights back by $a$. This gives
$a(am)^2/4=hm^2/4$ without requiring scale invariance of the candidate.

The authors could replace the cubic error in the paper with the
second-order expansion above. The existing direct treatment of real
times is shorter on paper. The Lean proof still requires the lattice
`VertexSharp` estimate and the permitted input to LAT-04.
