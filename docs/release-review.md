# Theorem 1.1 under four external results

This record covers the original four-input revision. See the [three-input review](three-sources.md) for the proof that discharges KSZ Proposition 3.2.

**END-99 review.** [The integrated proof](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/commit/73ae566047a3f64a6a56260f091f4de9e61ee9f8) establishes Theorem 1.1 under the four source results. [The paper revision](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/commit/8b70f1fe75d69968f330c591d6d24ac9d8c4ff1a) preserves all 299 Lean files and all 20 formal statement blocks. The independent checks covered the actual theorem arguments and the joint conclusions. This is a private mathematical review. Publication requires separate maintainer approval.

[Theorem 1.1](../ksz.tex#L222-L237) · [Finite-source proof](../ksz.tex#L1475-L1483) · [Lean theorem](../Lean/KSZ/Work/END04.lean) · [Assumptions](assumptions.md) · [Build instructions](verification.md)

The integrated proof has Git tree `cdc8499f1892fc883fc9035d7721eaf2263dfe2f`. It combines [END-03](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/pull/131) with the approved [END-04 source](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/blob/c8466f5fc9dd7f93d3ed713de6592ee8542cfe37/Lean/KSZ/Work/END04.lean) and its completion record. The only change under `Lean/` relative to that original END-04 commit is the import and two additional results in LAT12. Astra's [earlier reproduction](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/blob/b43e8864d239ebb138638d7acba60c1451139bf3/docs/release-review.md) covers the original commit. Its counts and hashes apply to that revision alone.

## Independent statement review

The integration review compared these Lean sources with the manuscript in [PR #140](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/pull/140). Its TeX and PDF match revision `5250855746458f376b90d2c9d995240b7dd6063c` byte for byte. Three independent Codex readers examined the source boundary, the one-sided comparison and the public theorem separately. This is an AI review. It does not represent human peer review or authorization to publish.

### Theorem and applications

Import `KSZ.Work.END04`. The public theorem is `KSZ.Work.END04.theorem_1_1` and the two joint conclusions expand through `KSZ.Work.END04.Joint`. The client checks kernel convergence and the joint profile law both at the base boundary and at each fixed interior opposite tilt. It uses `IN01.rate_tilt` to apply the tilted conclusion with the original admissible rate.

* The kernel is a single random continuous function of both space-time endpoints with strictly ordered times. The topology is uniform convergence on compact sets. `Paper.Matches` identifies both centering coefficients, velocity, and both scales. The proof of positivity of the curvature is part of the conclusion. The rule, edge scores and environment remain unchanged under opposite tilts. The theorem makes no claim of convergence uniformly over tilts.
* Each member of a fixed finite family has a nonempty finite set of labels with deterministic convergent scaled data on a common starting layer. Different members may have different starting layers. Coincident labels combine by maximum. The prelimit uses one common set of marks. The limit consists of one common landscape and its output profiles on the respective open futures. `FIN04.limit_fst` and `FIN04.limit_apply` identify the projections.
* `END02.convergence` supplies the simultaneous estimates, the local copies and the forward Brownian laws, including the absolute mean. `CMP90.subsequential` uses the lattice grid bounds and subsequence convergence to discharge `BarrierInputs`. The comparison estimates have the uniformity required at the rational subdivision times. Reference reversal enters the lower-barrier argument. No reversal or transposed Brownian equilibrium is assumed for the candidate. The characterization step provides a simultaneous realization, then rational observations and continuity recover the law of the whole field.
* The Lean endpoint covers the application to these lattice limits. Theorem 1.2 in that revision (now Theorem 1.3) for arbitrary kernels, the obstruction and the extra nonlinear extensions remain outside this endpoint. The manuscript's admissibility checks for the list of examples and its comparison with the conventional linear beta boundary are additional arguments. The theorem in Lean is a general implication under the stated model conditions.

### Source checks

1. [Kołodziejek–Sorensen–Zeng, Proposition 3.2](https://arxiv.org/pdf/2612.24334v1#page=19) gives the mixed boundary transform with the sign $-(a+b)H$, finite exponential moments at the four specified arguments and both axes included. `IN01.Source` specializes it to the supported lower conditional quantile. The project proves the transfer to the specified version and the fluctuation estimates. The posted TeX matches the authors’ v6 source. Stationarity and opposite tilts are Propositions 2.10–2.11 and Corollary 2.12 in this version.
2. [Dauvergne–Ortmann–Virág, Definition 10.1 and Lemma 10.2](https://arxiv.org/pdf/1812.00309v7#page=53), [Corollary 10.7 and Theorem 10.9](https://arxiv.org/pdf/1812.00309v7#page=59) give the reference object, its symmetries and the parabolic bound. For this application, instantiate `S` with the unit Airy sheet law. `IN02.Source S` includes existence and uniqueness for that sheet law. Lean leaves the sheet and these results as data. `REF01.DL dov` selects one law in time-first coordinates for both remaining sources.
3. [Dauvergne–Virág, Corollary 16.1](https://arxiv.org/pdf/2104.08210v4#page=123) gives the rotated exponential limit. `IN03.Source` requires closed graph events to be measurable in the completed probability spaces (`NullMeasurableSet`) and uses the closed-set Portmanteau inequality for the [graph topology](https://arxiv.org/pdf/2104.08210v4#page=54). The discrete law charges the arrival on the even lattice. `REF04` and `REF05` handle the conversion to compact-open convergence at positive durations. No reference coupling is assumed.
4. [Dauvergne–Zhang, Theorem 1.3 and formulas (6)–(7)](https://arxiv.org/pdf/2412.13032v3#page=5) give the characterization used by `IN04.Source`. The input covers rational finite wedges, order, height shifts, identity at duration zero and a simultaneous realization. The local proof establishes independence even for adjacent intervals. This is a stronger premise on the local application. The [reconstruction argument](https://arxiv.org/pdf/2412.13032v3#page=29) explains why the common realization is available.

The axiom scan checks the dependency closure of the Lean proofs. It cannot verify these correspondences or prove the four mathematical inputs.

## Local proof reproduction, 16 December 2026

Two builds started with empty KSZ build directories, first in a detached checkout and then in a separate extraction of its Git archive. They shared the pinned dependency cache. The builds used Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Lake 5.0.0-src+611c117, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Python 3.12.14 and Git 2.56.1.windows.2 on Windows x86-64. All nine dependency repositories matched the pinned revisions and had clean working trees before and after each run. The original clean builds used local commit `f9c669f65e8b945e12f70dae775687165f209ed4`. The entire Git tree, including all 436 file hashes, matches the merge of [PR #133](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/pull/133).

| Check | Result in each build |
| --- | --- |
| Git file manifest, before and after | All 436 tracked files matched |
| Work plan, pins and script tests | Passed, 64 records and 5 tests |
| Build | 298 library modules and the historical root |
| Axiom and owner audit | 8,816 KSZ declarations across 299 roots, 1,300 recorded exports |
| Named reports in the historical root | 293, matching the historical report after line-ending normalization |
| Direct import of END-04 | Both declarations checked. All four example applications compiled. |
| Dependency traversal from the final theorem | 6,323 KSZ declarations in 290 modules, including all 64 work modules |

The traversal started at `KSZ.Work.END04.theorem_1_1` and followed the constants used in types and proofs. Both it and the direct axiom reports for `KSZ.Work.END04.theorem_1_1` and `KSZ.Work.END04.Joint` gave exactly `propext`, `Classical.choice` and `Quot.sound`. The all-module audit also covered library modules outside this theorem's closure. These checks cannot establish the truth of the four paper results.

**Windows limitation.** The stock verifier compiled the library, then Windows rejected the audit command length (error 206). A local driver passed the export list in groups of at most 250, retaining all 299 roots in every call to the checker. A separate local driver read all arguments from a text file and invoked the same audit function once with all 1,300 exports. The totals agreed. No repository script, proof or workflow changed for these checks. Evan Sorensen authorized local verification for the remaining integrations on 16 December 2026 after the hosted checks could not start. The GitHub run links and local results appear in the individual PRs. The authorization applies only to this handoff.

### Check the integrated revision

The public entry point is the unchanged source approved in [PR #133](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/pull/133). The audit of the proof sources and the private archive used 64 proof records. END-99 adds this document and one review record. The record repeats the two END-04 declarations in the original order. Thus a checkout with END-99 has 65 records and 1,302 export entries for the same 1,300 distinct names.

The revised manuscript and guides were checked from an extracted archive using the completed proof build cache. All Lean inputs were identical. The plan, five script tests, build, full audit, named reports and client applications passed. The Git manifests of the tested PR heads matched the corresponding merge commits. Each Git archive is identified separately because commit metadata affects the tar bytes.

Use a private checkout that contains the two merge commits. On Linux, the following checks the embedded archive commit ID and reproduces the audit from the source for each revision. The cache option downloads the pinned dependency artifacts.

```sh
set -eu
tmp=$(mktemp -d)
for rev in 73ae566047a3f64a6a56260f091f4de9e61ee9f8 8b70f1fe75d69968f330c591d6d24ac9d8c4ff1a
do
  dir="$tmp/$rev"
  mkdir "$dir"
  git -c core.autocrlf=false archive --format=tar "$rev" > "$dir.tar"
  test "$(git get-tar-commit-id < "$dir.tar")" = "$rev"
  tar -xf "$dir.tar" -C "$dir"
  (
    cd "$dir"
    python3 scripts/plan.py check
    python3 -m unittest discover -s scripts
    python3 scripts/verify.py --cache --report "$dir-roots.txt"
  )
done
cmp "$tmp/73ae566047a3f64a6a56260f091f4de9e61ee9f8-roots.txt" "$tmp/8b70f1fe75d69968f330c591d6d24ac9d8c4ff1a-roots.txt"
```

### Check the public theorem

From a clean copy, use [the repository commands](verification.md) on Linux. The first run needs the pinned dependencies. After the build, save the client below outside the source tree and run `lake env lean /path/to/Client.lean` inside the `Lean` directory. The two kernel projections and the two finite-family projections are checked against separately stated conclusions.

<details>
<summary>Lean client for the four applications</summary>

```lean
import KSZ.Work.END04

open Filter Topology KSZ KSZ.Model KSZ.Work KSZ.Work.FIN01 KSZ.Work.FIN01.Input

#check @END04.theorem_1_1
#print END04.Joint
#print axioms END04.theorem_1_1
#print axioms END04.Joint
#check FIN04.limit_fst
#check FIN04.limit_apply
#check Paper.pc_of_quantile
#print Boundary.TiltDomain
#print Paper.Matches
#print FIN01.Converges
#print FIN04.outputLaw
#print FIN04.limitLaw
#print IN01.Source
#print IN02.Source
#print IN03.Source
#print IN04.Source

section
variable (src : IN01.Source) {S : IN02.SheetLaw} (dov : IN02.Source S)
    (dv : IN03.Source (REF01.DL dov)) (dz : IN04.Source (REF01.DL dov))
    {b : Boundary} {r : Rule} (pc : b.PC r) (e : Environment)
    {γ : ℝ} (hg : Rate b r γ)
    {J : Type} [Finite J] {ι : J → Type} [∀ j, Fintype (ι j)] [∀ j, Nonempty (ι j)]
    {d : ℕ → ∀ j, Input (ι j)} {t : J → ℝ} {x a : ∀ j, ι j → ℝ}

include src dv dz in
example : Tendsto (laws r (b.pcScales pc) e) atTop (𝓝 (REF01.DL dov)) :=
  (END04.theorem_1_1 src dov dv dz pc e).1.2.2.1

include src dv dz hg in
example (hd : Converges (b.pcScales pc) d t x a) :
    Tendsto (FIN04.outputLaw b r γ (b.pcScales pc) e t d) atTop
      (𝓝 (FIN04.limitLaw (REF01.DL dov) t x a)) :=
  (END04.theorem_1_1 src dov dv dz pc e).1.2.2.2.2 hg hd

variable (s : ℝ) (hs : b.TiltDomain s)

include src dv dz in
example : Tendsto (laws r ((b.tilt hs).pcScales (pc.tilt hs)) e) atTop
    (𝓝 (REF01.DL dov)) :=
  ((END04.theorem_1_1 src dov dv dz pc e).2 s hs).2.2.1

include src dv dz hg in
example (hd : Converges ((b.tilt hs).pcScales (pc.tilt hs)) d t x a) :
    Tendsto (FIN04.outputLaw (b.tilt hs) r γ ((b.tilt hs).pcScales (pc.tilt hs)) e t d)
      atTop (𝓝 (FIN04.limitLaw (REF01.DL dov) t x a)) :=
  ((END04.theorem_1_1 src dov dv dz pc e).2 s hs).2.2.2.2 (IN01.rate_tilt hg hs) hd
end
```

</details>

### File identities

The proof snapshot contains the earlier manuscript. The paper revision adds the revised [TeX](../ksz.tex), [PDF](../output/pdf/ksz.pdf), matching manuscript checksum and navigation changes. It preserves every Lean source, the toolchain and dependency pins, workflow, scripts and all 64 proof records. These SHA-256 digests distinguish the files and outputs.

| Item | SHA-256 |
| --- | --- |
| END-04 in both copies | `37598f85dafc1fdc15de3d33dd51ad206881e0caec1203d47b4106e64a00679b` |
| TeX at the END-04 merge | `38043e02150fa0c0b3330c5468b2fd53f8296c6b23486c92efbb64ddf1d0d5a0` |
| TeX at the paper merge | `2e4cd92e61b812e041d91690342c09228f0b273b4d10145a4bb2a8ebd9d6220c` |
| PDF at the paper merge | `59f198e699ac0806244788dd3c60bce28b32d8a6ce451787e94460765ef48d06` |
| Mathlib and dependency manifest | `08091f156cea15b01d2fdbba82303af9545804313fcf7df0a92e8e593dded790` |
| Proof snapshot file manifest | `d4d6166153545ae56d37ba5086128577ac8bddeb6ca8c66ccacb95d260003f14` |
| Original local proof snapshot tar | `c8bacc19cffa306d668ce82d3166ddb2cfc80ec03a7531a80c617ce10cc1a262` |
| Root reports in both builds | `75a0e64bd73e4faddc6a98e7fa3a89071b91e579f781e82a413cf61b398b8d4e` |
| Client output in both builds | `3f39bca05a0004e0ec39d5ece000c4531992547c5e03edf43de58eda0b005b11` |

| Integrated revision | Git tree | SHA-256 of file manifest | SHA-256 of private Git tar |
| --- | --- | --- | --- |
| [END-04](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/commit/73ae566047a3f64a6a56260f091f4de9e61ee9f8) | `cdc8499f1892fc883fc9035d7721eaf2263dfe2f` | `d4d6166153545ae56d37ba5086128577ac8bddeb6ca8c66ccacb95d260003f14` | `8e9a58aef2e899c2c0da0dacb77ecdd9fe71e062d7beb5420c766dbd48f49a8c` |
| [Paper and guides](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/commit/8b70f1fe75d69968f330c591d6d24ac9d8c4ff1a) | `fb27e3aa4a9f8ef8b757ed96f6123a04ad845862` | `a3dce5d7f29b408f5c0698aa268bbb6a99be90847368bd9688989bcc6115e8a5` | `8ce41415e9ce4d8e745ccd681f97b8d3a38cffd452dadc07b2d9987f69244909` |

The file manifest has one line per tracked file sorted by path, with the lowercase SHA-256 digest, two spaces, the repository-relative path and LF. Git tar metadata and line endings in Lean output can vary across platforms.
