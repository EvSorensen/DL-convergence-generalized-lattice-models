# END-99 · Preliminary review of relative Theorem 1.1

**Candidate** [`c8466f5fc9dd7f93d3ed713de6592ee8542cfe37`](https://github.com/EvSorensen/Bartek-Evan-Xiaolin-Directed-Landscape/commit/c8466f5fc9dd7f93d3ed713de6592ee8542cfe37)
from [END-04 #133](https://github.com/EvSorensen/Bartek-Evan-Xiaolin-Directed-Landscape/pull/133).
This is a stacked candidate containing unmerged prerequisites. The checks
below apply to that exact source tree. Astra prepared the build evidence.
The review does not authorize integration or publication.

## Entry point

Use a fresh file in the pinned `Lean` project. The historical root and
its named axiom report predate this theorem.

```lean
import KSZ.Work.END04

#check @KSZ.Work.END04.theorem_1_1
#print KSZ.Work.END04.Joint
#print axioms KSZ.Work.END04.theorem_1_1
#print axioms KSZ.Work.END04.Joint
#check KSZ.Work.FIN04.limit_fst
#check KSZ.Work.FIN04.limit_apply
```

The [public result](../Lean/KSZ/Work/END04.lean) is an implication with
four mathematical sources, the specified unit Airy sheet law used by the
second source, the model data, PC and an i.i.d. uniform environment.
The first two sources concern the mixed transform and the reference
landscape. The other two refer to the **same** `REF01.DL dov`.
No external theorem has been installed as an axiom.

## Comparison with the manuscript

[Theorem 1.1](../ksz.tex#L171-L185) and its
[finite-source argument](../ksz.tex#L1229-L1237) have three clauses.

1. **Joint kernel.** `END02.convergence` gives weak convergence of the
   law of one random continuous function of both endpoints on the open
   domain of strictly ordered times. The topology is uniform convergence
   on compact sets. `Boundary` includes the two exponential moment and
   positive variance hypotheses. Under these moments the latter are
   equivalent to nondegeneracy. `Boundary.PC` includes the conditional
   sampling and order requirements, the interval, Lipschitz and
   convexity conditions, both edge infima and the joint exponential
   edge bound. [IN-05](../Lean/KSZ/Work/IN05.lean) supplies
   `Paper.pc_of_quantile`, the edge and version checks, and the site
   interpretation. At $N=n+1$ the source is omitted. Each station is
   centered at its own layer. Interpolation is spatial first, then
   temporal at fixed spatial coordinates. On each compact set all
   neighbors are eventually feasible. Zero padding cannot affect the limit.
2. **Fixed tilt.** `END03.tilt` uses opposite parameters $s,-s$ in
   the two moment interiors. `PC.tilt` keeps the update, support and
   edge hypotheses. `Paper.Matches` identifies the two first derivatives
   of the cumulants, velocity $B/(A+B)$ and scales
   $\alpha=(D/2)^{1/3}$, $\beta=2\alpha^2/(A+B)$.
   Both clauses prove positivity of the corresponding curvature $D$.
   Each field uses its own normalization.
   The assertion is separate for each fixed tilt.
3. **Finite families.** `Joint` includes existence of an admissible
   extension rate and convergence at every such rate.
   `FIN01.Converges` requires convergence of the deterministic layer,
   sites and centered heights in scaled coordinates. The family is
   finite. Each member has a fixed nonempty finite set of labels on a
   common layer, with its own limiting start time. Coincident sites are
   combined by maximum. `FIN04.outputLaw` uses one environment for the
   kernel and all actual evolutions. The limit is the pushforward of
   one landscape law to the kernel and all profiles in the product of
   compact-open spaces on the corresponding open futures. Evaluation
   gives $\max_i\{a_i+\mathcal L(s,x_i;t,y)\}$.
   The temporary evaluation cutoff disappears by `FIN04.limit_apply`.

The two slab estimates in [END-02](../Lean/KSZ/Work/END02.lean) retain
the rounded duration. `LAT90.vertexSharp`, `LAT91.midpoints` and
`CMP90.subsequential` discharge the estimates in `END01.convergence`.
The last uses `CMP03.copies`, `CMP06.evolution` and the constructed
Brownian profile law. [LAT-15](proof-routes/LAT-15.md) charges only the
outer branches and takes the lattice limit at fixed depth. The comparison
uses reference reversal and balance only for the reference. Candidate
reversal, a reference coupling, `BarrierInputs`, `GridBoxes` and
`CompactSharp` are all absent as hypotheses.

## Source boundary

| Typed input | Comparison and specialization |
| --- | --- |
| [IN01.Source](../Lean/KSZ/Work/IN01.lean) | [KSZ v6, Proposition 3.2](https://github.com/kolodziejek/lattice-growth-lean/blob/2c1e4ccb9109887d45d4531d14856012c2d60193/manuscript/v6-arxiv1/manuscript.tex#L1334-L1348). The lower conditional quantile is matched by disintegration. The identity uses bottom and left tilts $a,b$, exponent $-(a+b)H$, all four finite moment domains and nonnegative dimensions including the axes. No simultaneous box or high-moment bound is assumed. |
| [IN02.Source](../Lean/KSZ/Work/IN02.lean) | [Dauvergne–Ortmann–Virág, §10](https://arxiv.org/pdf/1812.00309#page=53), Definition 10.1, Lemma 10.2, Corollary 10.7 and Theorem 10.9. The unit sheet specifies the marginal. The three fields give uniqueness with existence, symmetries and a random parabolic bound. Independent increments and attained composition are part of the landscape definition. The source coordinates are space first. The shear restores the parabola before translating the two sites. |
| [IN03.Source](../Lean/KSZ/Work/IN03.lean) | [Dauvergne–Virág v4, Corollary 16.1](https://arxiv.org/pdf/2104.08210v4#page=123). Closed-set Portmanteau bound and event measurability for the graph topology. Mean-one exponential weights on even sites charge the arrival. Pull back by $(2n^{2/3}x,nt)$, divide by $2n^{1/3}$ and subtract $n^{2/3}(t-s)$. REF-04 and REF-05 derive the positive-duration compact-open law. |
| [IN04.Source](../Lean/KSZ/Work/IN04.lean) | [Dauvergne–Zhang v3, Theorem 1.3 and (6)–(7)](https://arxiv.org/pdf/2412.13032v3#page=5). For rational intervals and finite rational seeds, single-seed marginals, independent operators, order and rational height shifts give one simultaneous realization. The identity at zero duration is included. The verified independence also covers adjacent intervals. REF-10 and REF-11 handle the state space and identification. |

The mixed-transform source is the only result required here from the
first KSZ paper. None of the four source results is proved in this
candidate in its external generality. The comparison strategy credits
Bou-Rabee, Yang and Zhang without invoking their identification theorem.

## Pinned verification

Checked on 15–16 December 2026, Europe/Zagreb. Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Lake
`5.0.0-src+611c117`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
Python 3.12.12, Git 2.50.1, Darwin arm64. Both builds began with empty
KSZ build directories. They reused the same local dependency cache.
All nine dependency checkouts matched the manifest revisions and had no
tracked changes before or after the builds.

| Check | Clean detached checkout | Private Git archive |
| --- | --- | --- |
| Source comparison before and after the build | 411 paths and Git blobs matched | Same 411 paths and blobs |
| Plan, pins and tests | Passed, 5 tests | Passed, 5 tests |
| All library modules and root | 298 modules plus `KSZ` | Same |
| Dependency audit | 8,813 KSZ declarations, 299 roots, 909 recorded exports | Same |
| Legacy root axiom reports | 293 | Identical |
| Direct END-04 import and downstream applications | Passed | Identical |

The project emits module-system warnings on existing imports. Both
builds passed. The root reports agree with `Lean/axioms.txt` after
line-ending normalization. They do not cover the new public entry point.
A separate client checked the base and tilted kernel limits, then both
joint family limits using the original rate and `IN01.rate_tilt`.

The direct axiom reports for `theorem_1_1` and `Joint` contain only
`propext`, `Classical.choice` and `Quot.sound`. A supplementary local
dependency traversal starting at the theorem followed the constants in
its type and proof. It reached 6,323 KSZ declarations from 290 modules,
including all 64 work modules, and the same three axioms. The repository
verifier also checked the eight library modules outside this dependency
set. The traversal does not settle the meaning of the source parameters.

A separate owner check with `scripts/Audit.lean` on the END-04 import
confirmed 41 declarations from LAT-80, LAT-90, LAT-15, LAT-91, END-02,
END-03 and END-04. The four names re-exported by LAT-80 remain declared
by LAT-13. The count of 909 above comes from the 39 records in this
stacked tree. Only 33 records were on main at the initial snapshot.
The record count alone cannot describe this candidate's proof coverage.

### Reproduce the core build and audit

Use a fresh checkout of the exact candidate. With a cold cache include
`--cache` on the verifier command. Save the direct import example above
as a separate file and run it inside `Lean/` with `lake env lean`.
The commands below assume the current repository contains the commit.
They check the two END-04 owners. The larger owner check, applications
and single-theorem traversal were supplementary local checks.

```sh
set -eu
rev=c8466f5fc9dd7f93d3ed713de6592ee8542cfe37
tmp=$(mktemp -d)
git clone --no-hardlinks --no-checkout . "$tmp/clean"
git -C "$tmp/clean" checkout --detach "$rev"
git archive --format=tar "$rev" > "$tmp/snapshot.tar"
mkdir "$tmp/unpacked"
tar -xf "$tmp/snapshot.tar" -C "$tmp/unpacked"
test "$(git get-tar-commit-id < "$tmp/snapshot.tar")" = "$rev"
for tree in clean unpacked
do
  (
    cd "$tmp/$tree"
    python3 scripts/plan.py check
    python3 -m unittest discover -s scripts
    python3 scripts/verify.py --cache --report "$tmp/$tree-roots.txt"
    cd Lean
    lake env lean --run ../scripts/Audit.lean KSZ.Work.END04 \
      @KSZ.Work.END04=KSZ.Work.END04.Joint \
      @KSZ.Work.END04=KSZ.Work.END04.theorem_1_1
  )
done
cmp "$tmp/clean-roots.txt" "$tmp/unpacked-roots.txt"
```

The archive is a private reproduction artifact of the candidate. Git's
tar metadata may vary by version. The Git tree and source contents are
the primary comparison. The earlier `KSZ-Lean.zip` passed its integrity
check and its 206 Lean sources match the corresponding files here. It
contains no `KSZ/Work` modules and cannot reproduce this theorem.

### Digests

Git tree `1170b078bb307da796115cde4e337b529f6c3c1f`.
SHA-256 digests are shown below. The full source manifest uses one line
per tracked file in sorted path order with its lowercase digest, two
spaces, the repository-relative path and LF.

| Item | SHA-256 |
| --- | --- |
| `ksz.tex` | `38043e02150fa0c0b3330c5468b2fd53f8296c6b23486c92efbb64ddf1d0d5a0` |
| Original v6 manuscript at the IN-01 link | `f63284d1bbf86c92a28c2bf1793040c6fe6377739a1ee5ce3713b3010043ebaa` |
| `Lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `Lean/lakefile.toml` | `03d2f94edb73a1f41b5b63dfc95014523f433fad91ee20dbcb39be596d2c3877` |
| `Lean/lake-manifest.json` | `08091f156cea15b01d2fdbba82303af9545804313fcf7df0a92e8e593dded790` |
| `Lean/KSZ/Work/END04.lean` | `37598f85dafc1fdc15de3d33dd51ad206881e0caec1203d47b4106e64a00679b` |
| All 411 tracked files, manifest digest | `e586008b97e147375f7ef15d209de450e2159f9904e4c19fd1cd912978314707` |
| Private tar from Git 2.50.1 | `3ecaaae64d259f025629c47948172a5fdad1043eff1e61aaac9f583317f7e024` |
| Root reports from each build | `f2fd2dbee21f186f6266ab724ebe53539c2e424d846fc20555c5198ae9106bd3` |

## Independent review and remaining decisions

A separate Codex reviewer (`candidateaudit`) read the pinned checkout,
elaborated declarations and input papers. It found all three clauses
present, the source specializations consistent and no circular or extra
mathematical premise. Another reviewer (`reviewjoint`) independently
checked the assembled statement. These were mathematical reviews.
Astra ran the builds and dependency checks.

The designated integration agent or maintainers must still process
the prerequisite PRs, recheck the final integrated commit and obtain
explicit human approval for the theorem statement under step 8b.
Repeat the independent final audit and verify the actual proposed
release archive after integration. Publication requires separate
maintainer approval. No release or completion record is issued here.
