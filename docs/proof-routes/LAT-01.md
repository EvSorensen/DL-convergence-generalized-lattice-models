# LAT-01 · Reading the quadrant axes from a stationary layer

[Manuscript §3.3, including `eq:mixed`](../../ksz.tex#L517-L559) · [Lean proof](../../Lean/KSZ/Work/LAT01.lean#L387-L462) · [PR #35](https://github.com/EvSorensen/Bartek-Evan-Xiaolin-Directed-Landscape/pull/35)

`KSZ.Work.LAT01.full_input_law` gives the joint product law of arbitrary finite portions of the two axes and all strictly interior uniforms. `pinned_law` identifies the heights on each finite rectangle at every fixed interior stationary tilt. Either side may have length zero.

## From a layer to the axes

The [manuscript](../../ksz.tex#L534-L545) extends the axis segments into a staircase that returns to the initial staircase at both ends. Lean splits the initial differences at the apex and updates each half-line separately.

On each half-line, resampling the differences with fresh uniforms gives independent horizontal and vertical arrays $(X_i,Y_i)_{i\ge0}$. The [right update](../../Lean/KSZ/Work/LAT01.lean#L158-L221) records $X_0$ and retains $(X_{i+1}-Y_i)_{i\ge0}$. The left update records $Y_0$ and retains $(X_i-Y_{i+1})_{i\ge0}$. In each case the recorded edge is independent of the new differences, which have their original product law. [Iteration](../../Lean/KSZ/Work/LAT01.lean#L347-L409) gives the two axis laws. The [two sets of innovations](../../Lean/KSZ/Work/LAT01.lean#L93-L150) are disjoint and avoid the entire strict quadrant interior.

The axis argument uses `ConditionalQuantile`. The [finite staircase proof](../../Lean/KSZ/Work/LAT01.lean#L716-L765) follows the manuscript’s corner flips and keeps the unused marks in the rectangle independent of the updated edges.

## Mixed transform

The [manuscript](../../ksz.tex#L547-L559) proves `eq:mixed` by changing the boundary measure. Lean takes original KSZ Proposition 3.2 as part of [`IN01.Source`](../../Lean/KSZ/Work/IN01.lean#L447-L476). [`log_mixed`](../../Lean/KSZ/Work/LAT01.lean#L846-L876) transfers it to the translated rectangle under the project’s (PC) hypotheses and [four finite exponential moments](../../Lean/KSZ/Work/IN01.lean#L61-L66). The boundary tilts need not be opposite.

## Suggestion for the authors

Keep the short change-of-measure proof. The half-line argument offers an alternative if the authors want to explain explicitly why conditioning on the two axes leaves every interior uniform fresh.
