# The first jump in a finite set of exponential tasks

This is one step toward replacing the appeal to the exponential
last-passage limit in the proof of `lem:reference`. The first-jump
identity is a finite model result. It does not by itself establish the
scaling limit.

In `DOV/KSZUnconditional/Tasks.lean`, a finite partially ordered set D
is finished by time t if every chain has total duration at most t.
The current tasks are the minimal elements of D. Each maximal chain
begins with exactly one of them. If all durations are nonnegative and D
is nonempty, delaying every current task by s delays completion by s.
A task of duration zero may also be erased without affecting completion.

Take independent rate-one exponential durations. Let S contain all
current tasks and no other member of D. It may include extra clocks
outside D. These account for blocked or irrelevant particle attempts.
Resampling one clock preserves the product law. The restricted law
where all clocks in S exceed s is a fresh product law shifted up by s
on S, with total mass exp(−s |S|). These identities are proved in
`Resample.lean` and `Shift.lean`. The argument in `Race.lean`
integrates over the value of the unique first clock. It does not
condition on an event of zero probability.

Writing F(D,t) for the completion probability and m for the number of
clocks, `KSZ.Unconditional.Tasks.first_jump` in `Finish.lean` gives

$$
 F(D,t)=\sum_{i\in S}\int_0^\infty e^{-ms}
          F(D\setminus\{i\},t-s)\,ds
$$

for nonempty D. In Lean, one factor of the exponential density is
included in the integration measure. Negative times have probability
zero because the empty chain is allowed. For a clock outside D the set
on the right is D itself. This is the recursion to compare with the
law of the labeled particle process.
