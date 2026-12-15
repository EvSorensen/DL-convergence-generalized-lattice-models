# Where the Lean proof differs from the paper

These notes help the authors decide which arguments to bring back to the manuscript. Browse the files in [this directory](./) by work package. [REF-05](REF-05.md) gives a worked example.

## When to add a note

Document a different mathematical argument, a weaker hypothesis, a changed dependency or a stronger conclusion. Skip differences in notation, tactics and routine library choices. If a hypothesis appears to be missing, say exactly what remains unresolved and flag it in the issue.

Use one file named `<ID>.md` per work package. Include it with the proof and link it from the PR. Append further observations for the same package there. Separate files let parallel workers contribute without editing a shared index.

## Suggested structure

1. **Result and status.** Give the paper section and TeX label, the Lean file and declaration, and the precise extent of the checked result.
2. **Manuscript argument.** Identify the step the paper uses and why it is needed.
3. **Lean argument.** Explain the replacement in mathematical language. Include the key estimate or construction.
4. **Consequences.** State which inputs disappear, which remain, and the range where the argument applies.
5. **Suggestion for the authors.** Give a short replacement passage when useful, or explain why the paper should keep the existing proof.

Keep the paper unchanged in proof PRs. Record accepted dependency changes separately in the [work plan](../work-packages.md). A note alone does not certify that a package is complete.
