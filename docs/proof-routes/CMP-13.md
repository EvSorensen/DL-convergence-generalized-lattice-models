# CMP-13 · Fixed laws before switching

In §§6.2–6.4 the proof of `lem:slopes` feeds the comparison of observations
on deterministic finite sets. [CMP13](../../Lean/KSZ/Work/CMP13.lean) checks
the following order of choices.

1. Choose one analytic radius and one moment bound for both evolutions.
2. For each law and each duration with initial radius at least one, fix
   the sequence of laws at radii $R,2R,4R,\ldots$. By `radius_data`, the
   nested comparisons and all real experiments use this same sequence.
3. Given the window, trial and finite center set, use `first` to construct
   localized outputs. Each coordinate has the index-zero marginal of
   the fixed sequence, including both Brownian connectors.
4. `Both.switching` applies the site-law and Fourier estimates to these
   couplings before testing the switching intervals. No hypothesis about
   observations at randomly chosen centers enters the argument.

The stronger uniformity in `comparison` is useful for the next step.
The constants precede even the choice of test, and the finite-data
conclusion holds for every paper window and every version of the short
trial. In particular it is uniform in the cut. In the paper, one could
emphasize that the **laws** are common across finite sets while the
couplings may depend on the set.

The candidate still requires the grid estimate, convergence, translation
invariance, (T4) and the forward Brownian evolution at all positive times.
The reference uses the same DOV law for the DOV and DV inputs. This step
does not estimate the exterior, local regularity or lower-barrier errors.
