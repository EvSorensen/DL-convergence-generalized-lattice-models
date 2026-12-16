# Contributing to the directed landscape formalization

## Discuss the mathematics

Questions and partial arguments are welcome in [the discussion](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/discussions/142). A useful starting point is a page or equation and the step you would like to understand. For a specific mismatch, [open an issue](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/issues/new?template=mismatch.md) and include the revision you read. You can contribute without writing Lean.

- **Check a proof.** Point out a missing hypothesis or a simplification. For a result from one of the [three directed landscape papers](docs/assumptions.md), compare the original statement with the Lean parameters, including normalization and quantifiers.
- **Test the scope.** Suggest a model satisfying polymer convexity or a way to extend the one-sided identification argument. Say which hypotheses the example meets and which are open.
- **Extend the formalization.** Describe the proposed Lean statement and its mathematical inputs. The [statement review](docs/three-sources.md) records what Theorem 1.1 already covers.

## Work on a proof package

The [scope](Lean/GOAL.md) and [input boundary](docs/assumptions.md) govern mathematical changes. [AGENTS.md](AGENTS.md) is the short handoff for a worker. Infrastructure PRs can explain their scope directly.

### Coordinate one package

1. Start from an up-to-date checkout of main. Run `python3 scripts/plan.py ready --github`. It filters by merged dependency records in your checkout and then removes IDs in open issue and PR titles upstream. The GitHub CLI needs read access. An API error invalidates the search. Offline, run `python3 scripts/plan.py ready` and have someone with access check the queue.
2. Choose a package and run `python3 scripts/plan.py show LAT-05`, substituting its ID. Copy the brief into a [proof package issue](.github/ISSUE_TEMPLATE/package.md) titled, for example, `[LAT-05] Compact-tilt Taylor bounds`. Record the base commit, worker and proposed public signature. One coordinator can do this for several external workers. Share private sources only with authorized participants.
3. Recheck open claims before starting. GitHub searches do not lock packages. If claims race, use the earliest open issue as the coordination thread and consolidate duplicates. For an existing claim, agree there on a split or handoff. Keep the issue open while work is active. To release abandoned work, leave the last branch and smallest remaining step, then close the issue and any stale PR.
4. Work on one branch per package. A separate clone per concurrent worker prevents conflicts in Lake's build directory. Never share a writable checkout or build directory between simultaneous runs.

```sh
git fetch origin main
git switch -c work/lat-05 origin/main
python3 scripts/plan.py show LAT-05
```

For an external worker, send the brief, exact commit and the relevant source files through an approved channel. Ask for a branch or patch, exact signatures, assumptions, command results and open gaps. The coordinator reviews and tests the result before proposing a merge.

## Keep the interfaces small

For LAT-05, the file is `Lean/KSZ/Work/LAT05.lean` and the module is `KSZ.Work.LAT05`. Each package has its own path. Import existing source modules and completed dependencies directly. Keep new helper declarations local. The integrator adds public imports and reports to `Lean/KSZ.lean` at assembly time. CI finds work files even before integration.

If several packages need the same definition, settle the type in the claim thread and land it once in the earliest prerequisite. Split out a separate prerequisite when necessary. Avoid copying provisional definitions or assuming the conclusion of an open task. For a draft that depends on another branch, identify the exact upstream SHA and wait for its merge before marking your own work complete.

For a proposed upstream import, provide the source URL, exact version, license, local type comparison and axiom report. See the [reuse guide](docs/reuse.md). Keep dependency changes in their own reviewed PR.

## Alternative proofs

When a mathematical argument or its dependencies differ from the paper, include a [proof route note](docs/proof-routes/README.md) for your package. Link it in the PR and check its conclusion against the exported Lean type. A note can document partial progress independently of the completion record.

## Completion records

A finished package PR includes one small file at `plan/landed/<ID>.json`. This example illustrates the format only. Replace the illustrative export and review with the actual results.

```json
{
  "module": "KSZ.Work.LAT05",
  "exports": ["KSZ.Work.LAT05.exampleBound"],
  "review": "Compared the uniform tilt range and Taylor remainder with §4.1. No extra inputs."
}
```

List fully qualified public declarations defined in that package's module. A worker who finds the needed proof already in the library should identify it and agree on a useful specialization or update the plan, avoiding redundant wrappers. For END-99 write `docs/release-review.md` and repeat END-04's exact module and exports with the independent review summary.

On main, a merged record unlocks consumers. There is no shared progress file to edit. Omit the record from partial work. Check whether a prerequisite has changed since your base SHA before reopening or merging a PR.

## Review and merge

- Run [the verification commands](docs/verification.md). Use a PR titled `[LAT-05] …` with `Closes #<claim-number>` in its body. Complete the [PR template](.github/pull_request_template.md).
- Have a second reader compare the elaborated type to the paper. Check the quantifiers, signs, scaling constants, measurability, domains and all hidden fields. Ask the next consumer to confirm the interface. A reviewer can accept a conditional reduction while keeping its undischarged package open.
- Integrate prerequisites first. Resolve changes against current main and rerun checks. Do not overwrite another worker's branch.

### Option B — independent review and automatic merging

**8. Worker handoff.** Keep incomplete work in draft. For a stacked PR, wait for its prerequisites to land, retarget to main and recheck the diff. When the package is complete, mark the PR ready for review. Leave merging to the designated integration agent or a human maintainer. Workers with existing drafts should update their status when ready.

**8a. Integration agent.** Evan Sorensen’s designated Codex integration agent may merge routine, ready PRs automatically into main. Before merging, confirm that both GitHub checks (work plan and pins, all KSZ modules and axiom audit) passed for the reviewed commit. Confirm that an independent reader checked the actual Lean statement against the paper and found no unauthorized assumptions. A separate reviewer must examine the integration agent’s own proofs. Resolve outstanding objections and recheck any changes since review. A successful build alone does not establish mathematical agreement.

**8b. Human approval.** Obtain explicit human approval before merging changes to external mathematical assumptions, shared foundational definitions, verification infrastructure or the final theorem statement. Keep the independent final audit and separate maintainer approval for release.

## Maintain the plan

The five lane files in `plan/` are the editable specifications. Keep IDs stable, add explicit dependencies and include a reading list of existing modules relative to `KSZ`. Regenerate the [index](docs/work-packages.md) with `python3 scripts/plan.py render` and check it with `python3 scripts/plan.py check`. Every package must feed END-99. Reserve [source pin](plan/source.json) changes for a reviewed manuscript or toolchain update with a new hash and a check of affected packages.

## Reporting problems

Use the [mismatch template](.github/ISSUE_TEMPLATE/mismatch.md) for a source or build problem. Report suspected credential exposure or a security issue privately to the maintainers. Avoid putting tokens, machine paths or unrelated private documents in issues or logs. Contributions to the software are under [Apache 2.0](LICENSE).
