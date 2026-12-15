# The directed landscape for conditional-quantile growth

[Paper](output/pdf/ksz.pdf) · [TeX](ksz.tex) · [Proof audit](audit.md) · [Lean guide](Lean/README.md) · [Work packages](docs/work-packages.md) · [CI](https://github.com/EvSorensen/Bartek-Evan-Xiaolin-Directed-Landscape/actions/workflows/verify.yml)

**Theorem 1.1 is in progress.** The aim is joint convergence of the rescaled lattice kernel, convergence at every fixed interior tilt and joint convergence for finite families of finite-source profiles. The limit is the directed landscape, with uniform convergence on compact subsets of the time-ordered domain.

Lean already proves [conditional kernel and tilt theorems](Lean/KSZ/Conclusion.lean). The [current entry point](Lean/KSZ/ExternalLandscape.lean) makes the remaining estimates and reference-law hypotheses explicit. The [four-paper goal](Lean/GOAL.md) sets the mathematical scope. See [what remains conditional](docs/assumptions.md) for the distinction between allowed inputs and results we still need to prove.

## Pick up one task

Use Python 3.9+ from the repository root. The optional GitHub CLI checks both open issues and pull requests in Evan's repository.

```sh
python3 scripts/plan.py ready --github
python3 scripts/plan.py show LAT-05
```

Without GitHub access, omit `--github` and ask the coordinator to check claims. The [contribution guide](CONTRIBUTING.md) explains how to reserve one package, work on a separate branch and hand it off. [AGENTS.md](AGENTS.md) is the short brief for automated contributors.

## How the proof fits together

The [proof route notes](docs/proof-routes/) record where the Lean argument differs from the manuscript and what the authors might simplify.

```mermaid
flowchart TD
  KSZ["First KSZ paper"] --> LAT["Lattice bounds and tightness"]
  LAT --> COPY["Localized copies and drift"]
  LAT --> REF["Exponential limit and reference law"]
  DV["DOV and DV"] --> REF
  COPY --> REF
  COPY --> CMP["One-sided comparison"]
  REF --> CMP
  REF --> ID["Reference characterization"]
  DZ["DZ"] --> ID
  LAT --> K["Kernel and fixed tilts"]
  CMP --> K
  ID --> K
  K --> END["Theorem 1.1 and statement review"]
  FIN["Finite-source convergence"] --> END
```

The [65 work packages](docs/work-packages.md) give precise dependencies, reading lists, owned files and acceptance criteria. The initial twelve starting points can run in parallel.

| Track | Initial packages | Goal |
| --- | --- | --- |
| [Inputs](docs/work-packages.md#inputs) | IN-01 through IN-05 | Match each external statement and the manuscript model |
| [Lattice](docs/work-packages.md#lattice) | LAT-05 | Prove two-endpoint bounds, `VertexSharp` and `Midpoints` |
| [Reference](docs/work-packages.md#reference) | REF-03 | Derive the reference law's properties and the DZ specialization |
| [Comparison](docs/work-packages.md#comparison) | CMP-01, CMP-04, CMP-80 | Construct localized copies, moving drifts and `BarrierInputs` |
| [Finite sources and assembly](docs/work-packages.md#assembly) | FIN-01, FIN-02 | Combine all three conclusions and review the public statement |

Consult the [upstream reuse guide](docs/reuse.md) before introducing a lemma or dependency. Work already checked in `Lean/KSZ/` is the starting point. The package count tracks remaining work from the [baseline](plan/source.json), so it gives no percentage of the proof completed.

## Verify the checkout

Install [Elan](https://github.com/leanprover/elan). Lean and Mathlib are pinned to 4.36.0. The first run downloads dependencies and the relevant Mathlib cache.

```sh
python3 scripts/plan.py check
python3 -m unittest discover -s scripts
python3 scripts/verify.py --cache
```

For subsequent builds omit `--cache`. Verification covers every library module, including files outside the main import tree. The [verification guide](docs/verification.md) explains the axiom audit and the separate mathematical review. The [archive](KSZ-Lean.zip) and [axiom report](Lean/axioms.txt) remain snapshots of the earlier build.

## License and citation

The Lean code, tooling and new project documentation are licensed under [Apache 2.0](LICENSE). The manuscript, PDF, historical audit and archive retain their original terms. Third-party material retains its own notices. Use [CITATION.cff](CITATION.cff) for the software, include the commit you used and cite the papers separately.
