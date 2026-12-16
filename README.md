# Directed landscape convergence for a generalized class of lattice growth models

[Read the paper](output/pdf/ksz.pdf) · [LaTeX source](ksz.tex) · [Theorem 1.1 in Lean](Lean/KSZ/Work/END04.lean) · [Join the discussion](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/discussions/142)

[Kołodziejek, Sorensen and Zeng (KSZ)](https://arxiv.org/abs/2612.24334) introduced a class of conditional-quantile lattice recursions. In the spirit of recent results on KPZ universality, we prove convergence in law of the rescaled point-source field to the directed landscape for a broad class of these recursions under polymer convexity and exponential moment assumptions. This gives a unified proof for the four classical solvable lattice polymers (log-gamma, strict-weak, beta and inverse-beta).

The proof also covers [continuous strict-weak last passage and the Kummer–beta model](ksz.tex#L363-L399) (§1.2, pp. 5–6). [Theorem 1.2](ksz.tex#L239-L251) (p. 4) gives new examples of point-kernel convergence for the Matsumoto–Yor, Kummer–gamma and perturbed beta models, including the critical perturbed beta case. The [model definitions and proof](ksz.tex#L2176-L2754) are in Section 7 (pp. 30–38). The argument also applies to a [broad class of nonlinear recursions](ksz.tex#L401-L436) (§1.2, p. 6) that are not expected to be exactly solvable in general.

**Community review.** Bartosz Kołodziejek, Evan Sorensen and Xiaolin Zeng prompted the AI agents that generated this proof. We invite the community to help us better understand KPZ universality. [Ask a question, suggest a simpler argument or flag a gap](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/discussions/142). No Lean experience is needed.

## What Lean verifies

**Lean verifies Theorem 1.1 conditional on results from three directed landscape papers.** The field converges in distribution in the topology of uniform convergence on compact sets of pairs of space-time points with strictly ordered times. The result holds separately at each fixed interior tilt, with centering and scaling recomputed there.

The kernel converges jointly with the profiles from any fixed finite family of convergent deterministic initial data. Each profile starts from a nonempty finite set on its own starting layer. For example, two sources at time $s$ with limiting locations $x_1,x_2$ and limiting centered heights $a_1,a_2$ give the limiting profile

$$
\max\left\lbrace a_1+\mathcal L(s,x_1;t,y),\ a_2+\mathcal L(s,x_2;t,y)\right\rbrace, \qquad t>s.
$$

The same random landscape drives both terms and every profile in the family. If two starting points coincide, the higher initial height wins.

Start with [`theorem_1_1` and `Joint`](Lean/KSZ/Work/END04.lean). The source assumptions are arguments visible in the statement. [The source guide](docs/assumptions.md) identifies the papers, the corresponding Lean types and the work done here to apply them.

| Paper | Input used by the proof |
| --- | --- |
| [Dauvergne–Ortmann–Virág](Lean/KSZ/Work/IN02.lean) | Reference landscape with the specified unit sheet law, its symmetries and parabolic bound |
| [Dauvergne–Virág](Lean/KSZ/Work/IN03.lean) | Rotated exponential last-passage limit |
| [Dauvergne–Zhang](Lean/KSZ/Work/IN04.lean) | Characterization via the KPZ fixed point |

**Which examples are verified?** Lean checks the [symmetric exponential model](Lean/KSZ/Work/REF03.lean) used in the comparison. The paper also proves convergence for other examples, including the [Matsumoto–Yor, Kummer–gamma and critical perturbed beta models](ksz.tex#L2179-L2248). Lean verification of these additional examples is still incomplete.

The comparison argument is verified for the subsequential limits arising here. The general one-sided criterion for arbitrary kernels in Theorem 1.3, the counterexample and the comparison with the usual linear beta boundary remain manuscript results.

## Follow the proof

The two sides of the comparison play different roles. The lattice estimates control possible limits of the model, while the exponential model supplies identities for the reference landscape.

```mermaid
flowchart TD
    A["Model hypotheses"] --> M["Mixed boundary transform proved in Lean"]
    M --> B["Estimates at both endpoints"]
    B --> C["Tightness and subsequential limits"]
    C --> D["Local copies and forward Brownian equilibrium"]
    E["Dauvergne–Ortmann–Virág landscape"] --> F["Reference comparison identities"]
    V["Dauvergne–Virág exponential limit"] --> F
    D --> G["One-sided comparison of transition laws"]
    F --> G
    G --> H["Identification of each limit"]
    Z["Dauvergne–Zhang characterization"] --> H
    C --> I["Joint kernel convergence"]
    H --> I
    I --> J["Reapply at each fixed interior tilt"]
    I --> K["Finite-source profiles in one landscape"]
    J --> K
```

| Question | Where to start |
| --- | --- |
| How do the hypotheses and coordinates match the manuscript? | [Model correspondence](Lean/KSZ/Work/IN05.lean) and [original scaling definitions](Lean/KSZ/Scales.lean) |
| How is the mixed boundary transform proved? | [KSZ Proposition 3.2 in Lean](Lean/KSZ/Work/LAT16.lean) and [proof note](docs/proof-routes/LAT-16.md) |
| What controls the field at both endpoints? | [Vertex estimates](Lean/KSZ/Work/LAT90.lean) and [midpoint control](Lean/KSZ/Work/LAT91.lean) |
| How is the limiting law identified? | [Local copies](Lean/KSZ/Work/CMP03.lean), [forward evolution](Lean/KSZ/Work/CMP06.lean), [comparison](Lean/KSZ/Work/CMP90.lean) and [recovery of the joint law](Lean/KSZ/Work/REF11.lean) |
| Where are the conditional reductions discharged? | [Base model](Lean/KSZ/Work/END02.lean), [tilted model](Lean/KSZ/Work/END03.lean) and [finite-source profiles](Lean/KSZ/Work/FIN04.lean) |

The [proof notes](docs/proof-routes/) explain differences between the paper and Lean. The [work plan](docs/work-packages.md) and [completion records](plan/landed/) give the dependency graph and the fully qualified names for each package. Line numbers in the original plans and records refer to the [earlier manuscript](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/blob/4887f05346c05f152a15c876e19c9bf74bf663c1/ksz.tex). The [current statement](ksz.tex#L222-L237) and [finite-source proof](ksz.tex#L1475-L1483) have the same mathematical content.

## Reproduce the checks

[![Verify main](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/actions/workflows/verify.yml?query=branch%3Amain) · [Independent statement review](docs/three-sources.md) · [Build history](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/actions/workflows/verify.yml)

The [verification report](docs/three-sources.md) records the checks of Theorem 1.1 at the base law and at each fixed interior tilt. The GitHub workflow checks the work plan, pinned files, compilation of all KSZ modules and their axiom dependencies.

Install [Elan](https://github.com/leanprover/elan) and Python 3.9 or later. Run these commands from the repository root on Linux. The first run downloads the pinned dependencies.

```sh
python3 scripts/plan.py check
python3 -m unittest discover -s scripts
python3 scripts/verify.py --cache
```

For a warm build omit `--cache`. The [verification guide](docs/verification.md) describes the module and axiom checks. To check all four applications of the three-input theorem, run `lake env lean ../scripts/ThreeSources.lean` from `Lean/`. For a quick inspection after the build, save the following as a fresh Lean file and run `lake env lean /path/to/file.lean` from the `Lean` directory.

```lean
import KSZ.Work.END04
#check KSZ.Work.LAT16.rains_ejs
#check @KSZ.Work.END04.theorem_1_1
#print KSZ.Work.END04.Joint
#print KSZ.Model.Paper.Matches
#check KSZ.Work.FIN04.limit_apply
#print axioms KSZ.Work.END04.theorem_1_1
```

For the current proof, build from this checkout. The [historical archive](archive/) contains an earlier Lean snapshot and an audit of a previous manuscript.

## Contributing

[Join the mathematical discussion](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/discussions/142) or [report a specific discrepancy](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/issues/new?template=mismatch.md). We especially welcome independent checks of the three landscape inputs, extensions of the one-sided criterion and examples of models satisfying polymer convexity.

[Contribution guide](CONTRIBUTING.md) · [Lean overview](Lean/README.md) · [Reuse guide](docs/reuse.md) · [Agent instructions](AGENTS.md)

## License and citation

The Lean code, tooling and new project documentation are licensed under [Apache 2.0](LICENSE). The manuscript, PDF, historical audit and archive retain their original terms. Third-party material retains its own notices. Use [CITATION.cff](CITATION.cff) for the software, include the commit you used and cite the papers separately.
