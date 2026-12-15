# CMP-11 · Undo the finite drift on the original product space

In §6.2, the proof of `lem:slopes` after the doubling argument tilts the
input by its increments and then replaces each true change by a copy.
[The checked construction](../../Lean/KSZ/Work/CMP11.lean) uses
`KSZ.Work.CMP11.tilt_law`, `restore`, `pair_tilt` and `Control.pair`.
The conclusion is conditional on the estimates and Brownian evolution
listed in `Control`. The theorem `comparison` constructs these from the
reference inputs and the indicated candidate hypotheses.

## Argument

Take the leftmost site as zero and write $L=4R$. On the original product
space add to $B$ a deterministic drift $g$ of slope $p$ outside $[0,2L]$,
$q$ on the first interval and $u$ on the second. Call the increments of
$B+g$ on the two intervals $I,J$.

Under an auxiliary law shift the Brownian coordinate by slopes $p-q$ and
$p-u$ over those intervals. Then $B+g$ has constant slope $p$ in law.
The repinned evolution preserves the **joint** law of $I,J$ there.
The likelihood returning to the original product space is

$$
\exp\left(\frac{q-p}{2}I+\frac{u-p}{2}J
     -\frac{L}{4}(q^2+u^2-2p^2)\right).
$$

For two sites take $u=p$ and project to $I$. Only the sections at $0,L$
are sampled. The true changes appear with coefficients $(p-q)/2$ and
$(q-p)/2$. The independent readings use separate Brownian increments and
separate section copies. The original heights need no independence.

## Consequences

The localization bound applies directly to the product space where
the deterministic drift is present. No estimate comparing probabilities
of rare failures under two measures is required. Zero corrections
also cover coincident slopes. The paper can retain its forward tilt.
For clarity one could add that the local error is evaluated under the
law of a centered Brownian path plus the deterministic piecewise drift.
