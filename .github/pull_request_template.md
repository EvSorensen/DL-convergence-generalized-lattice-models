## Scope

For a package PR, put its bracketed ID in the title and link the claim issue. Include the base SHA, changed modules and first consumer. For infrastructure, give the behavior change and verification steps.

## Mathematical review

- Source location, exported declarations and exact new or discharged hypotheses
- Any difference from the manuscript, with signs, scales and quantifier order checked. Link `docs/proof-routes/<ID>.md` for a different mathematical argument or dependency.
- External results, copied code, pinned revisions and attribution
- Dependencies, remaining gaps and next handoff

## Checks

- [ ] I ran `python3 scripts/plan.py check` and the relevant tests.
- [ ] I report the result of `python3 scripts/verify.py` or explain what remains unverified.
- [ ] I identified any edits to a shared interface, dependency pin or historical artifact.
- [ ] For a completed package I included its result record and requested a statement review.

## Handoff

Keep incomplete work in draft. Mark completed work ready for review once prerequisites land. Leave merging to the designated integration agent or human maintainers under Option B in CONTRIBUTING.md.

- Independent statement review (reviewer and outcome, or pending)
- Human approval under step 8b (external assumptions, shared foundational definitions, verification infrastructure or final theorem statement). State whether applicable and link any approval.
