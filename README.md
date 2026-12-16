# Strong KPZ universality for a generalized class of lattice growth models

[Read the paper](output/pdf/ksz.pdf) · [LaTeX source](ksz.tex) · [Theorem 1.1 in Lean](Lean/KSZ/Work/END04.lean) · [Statement review](docs/release-review.md) · [Build history](https://github.com/EvSorensen/Bartek-Evan-Xiaolin-Directed-Landscape/actions/workflows/verify.yml)

Bartosz Kołodziejek, Evan Sorensen and Xiaolin Zeng prompted the AI agents that generated this proof. This private repository is for mathematical review.

**Verification.** Two independent local builds of the [integrated proof](https://github.com/EvSorensen/Bartek-Evan-Xiaolin-Directed-Landscape/commit/73ae566047a3f64a6a56260f091f4de9e61ee9f8) passed. The [review record](docs/release-review.md) gives the precise scope, source checks and reproduction instructions. The maintainer authorized local verification for the last merges when GitHub Actions could not start.

## What Lean verifies

**Theorem 1.1, conditional on results from four papers.** Under the model, polymer convexity and moment hypotheses, the rescaled point-source field converges in law to the directed landscape. Both endpoints vary, with uniform convergence on compact sets of strictly ordered times. Each fixed interior tilt has its own centering and scaling. The joint law includes the kernel and the profiles from any fixed finite family of deterministic, convergent initial data. Each profile starts from a nonempty finite set on its own starting layer. Coincident labels combine by maximum. One limiting landscape drives all these profiles.

Start with [`theorem_1_1` and `Joint`](Lean/KSZ/Work/END04.lean). The source assumptions are arguments visible in the statement. [The source guide](docs/assumptions.md) identifies the papers, the corresponding Lean types and the work done here to apply them.

| Paper | Input used by the proof |
| --- | --- |
| [Kołodziejek–Sorensen–Zeng](Lean/KSZ/Work/IN01.lean) | Mixed boundary transform with finite exponential moments at the four specified tilt arguments |
| [Dauvergne–Ortmann–Virág](Lean/KSZ/Work/IN02.lean) | Reference landscape with the specified unit sheet law, its symmetries and parabolic bound |
| [Dauvergne–Virág](Lean/KSZ/Work/IN03.lean) | Rotated exponential last-passage limit |
| [Dauvergne–Zhang](Lean/KSZ/Work/IN04.lean) | Characterization via the KPZ fixed point |

The comparison argument is verified for the subsequential limits arising here. The general one-sided criterion for arbitrary kernels in Theorem 1.2, the counterexample and the extensions in Section 7 are outside the Lean endpoint. Lean checks the [symmetric exponential reference](Lean/KSZ/Work/REF03.lean). The other model examples and the comparison with the usual linear beta boundary are manuscript arguments.

## Follow the proof

| Question | Where to start |
| --- | --- |
| How do the hypotheses and coordinates match the manuscript? | [Model correspondence](Lean/KSZ/Work/IN05.lean) and [original scaling definitions](Lean/KSZ/Scales.lean) |
| What controls the field at both endpoints? | [Vertex estimates](Lean/KSZ/Work/LAT90.lean) and [midpoint control](Lean/KSZ/Work/LAT91.lean) |
| How is the limiting law identified? | [Local copies](Lean/KSZ/Work/CMP03.lean), [forward evolution](Lean/KSZ/Work/CMP06.lean), [comparison](Lean/KSZ/Work/CMP90.lean) and [recovery of the joint law](Lean/KSZ/Work/REF11.lean) |
| Where are the conditional reductions discharged? | [Base model](Lean/KSZ/Work/END02.lean), [tilted model](Lean/KSZ/Work/END03.lean) and [finite-source profiles](Lean/KSZ/Work/FIN04.lean) |

The [proof notes](docs/proof-routes/) explain differences between the paper and Lean. The [work plan](docs/work-packages.md) and [completion records](plan/landed/) give the dependency graph and the fully qualified names for each package. Line numbers in the original plans and records refer to the [earlier manuscript](https://github.com/EvSorensen/Bartek-Evan-Xiaolin-Directed-Landscape/blob/4887f05346c05f152a15c876e19c9bf74bf663c1/ksz.tex). The [current statement](ksz.tex#L222-L237) and [finite-source proof](ksz.tex#L1475-L1483) have the same mathematical content.

## Reproduce the checks

Install [Elan](https://github.com/leanprover/elan) and Python 3.9 or later. Run these commands from the repository root on Linux. The first run downloads the pinned dependencies.

```sh
python3 scripts/plan.py check
python3 -m unittest discover -s scripts
python3 scripts/verify.py --cache
```

For a warm build omit `--cache`. The [verification guide](docs/verification.md) describes the module and axiom checks. For a quick inspection after the build, save the following as a fresh Lean file and run `lake env lean /path/to/file.lean` from the `Lean` directory.

```lean
import KSZ.Work.END04
#check @KSZ.Work.END04.theorem_1_1
#print KSZ.Work.END04.Joint
#print KSZ.Model.Paper.Matches
#check KSZ.Work.FIN04.limit_apply
#print axioms KSZ.Work.END04.theorem_1_1
```

The axiom report checks logical dependencies. The [statement review](docs/release-review.md) explains why the parameters and conclusions match the paper. The root [zip file](KSZ-Lean.zip), [named axiom report](Lean/axioms.txt) and [earlier written audit](audit.md) are historical snapshots. The statement review identifies the proof revision and the scope of the checks.

## Contributing

See the [contribution guide](CONTRIBUTING.md), [agent instructions](AGENTS.md), [reuse guide](docs/reuse.md) and [Lean overview](Lean/README.md).

## License and citation

The Lean code, tooling and new project documentation are licensed under [Apache 2.0](LICENSE). The manuscript, PDF, historical audit and archive retain their original terms. Third-party material retains its own notices. Use [CITATION.cff](CITATION.cff) for the software, include the commit you used and cite the papers separately.
