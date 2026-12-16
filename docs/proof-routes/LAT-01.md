# LAT-01 · Reading the quadrant axes from a stationary layer

[Manuscript §3.3, including `eq:mixed`](../../ksz.tex#L763-L805) · [Lean proof](../../Lean/KSZ/Work/LAT01.lean#L391-L466) · [PR #35](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/pull/35)

`KSZ.Work.LAT01.full_input_law` gives the joint product law of arbitrary finite portions of the two axes and all strictly interior uniforms. `pinned_law` identifies the heights on each finite rectangle at every fixed interior stationary tilt. Either side may have length zero.

## From a layer to the axes

The [manuscript](../../ksz.tex#L780-L791) extends the axis segments into a staircase that returns to the initial staircase at both ends. Lean splits the initial differences at the apex and updates each half-line separately.

On each half-line, resampling the differences with fresh uniforms gives independent horizontal and vertical arrays $(X_i,Y_i)_{i\ge0}$. The [right update](../../Lean/KSZ/Work/LAT01.lean#L162-L225) records $X_0$ and retains $(X_{i+1}-Y_i)_{i\ge0}$. The left update records $Y_0$ and retains $(X_i-Y_{i+1})_{i\ge0}$. In each case the recorded edge is independent of the new differences, which have their original product law. [Iteration](../../Lean/KSZ/Work/LAT01.lean#L351-L413) gives the two axis laws. The [two sets of innovations](../../Lean/KSZ/Work/LAT01.lean#L94-L154) are disjoint and avoid the entire strict quadrant interior.

## Which innovations remain independent

The axis argument uses `ConditionalQuantile`. The [staircase proof](../../Lean/KSZ/Work/LAT01.lean#L720-L803) follows the manuscript’s flips. To keep **all** unused quadrant marks as in [§3.3](../../ksz.tex#L770-L774), embed the finite rectangle in the index set of the whole infinite interior. After each flip, remove just that cell from the index set. Its mark has the uniform law independently of the remaining array and the current edges. Resampling preserves the product law of the new edges jointly with that array.

Thus `full_staircase_law` includes marks beyond the rectangle, even after a complete sweep. It is a statement for every fixed staircase. Choosing a staircase by inspecting marks would require a separate argument. The finite-array version `route_law` uses the identity embedding. See [follow-up #56](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/issues/56).

## Mixed transform

The [manuscript](../../ksz.tex#L793-L805) proves `eq:mixed` by changing the boundary measure. [LAT-16](LAT-16.md) proves KSZ Proposition 3.2 in the form [`IN01.Source`](../../Lean/KSZ/Work/IN01.lean#L447-L476). [`log_mixed`](../../Lean/KSZ/Work/LAT01.lean#L890-L920) transfers it to the translated rectangle under the project’s (PC) hypotheses and [four finite exponential moments](../../Lean/KSZ/Work/IN01.lean#L61-L66). The boundary tilts need not be opposite.

## Suggestion for the authors

Keep the short change-of-measure proof. The half-line argument offers an alternative if the authors want to explain explicitly why conditioning on the two axes leaves every interior uniform fresh.
