# Exact distribution and rounding for finite wedges

This continues [PARTICLE-TARGETS](PARTICLE-TARGETS.md) in the proof of
the exponential reference limit in Lemma 6.1.

## Proof and conventions

For the packed finite system of Matetski, Quastel and Remenik, write
$H(z)$ for the maximum of the rounded tents. The particle at a rising
edge is placed at its left endpoint. The constant $C=H(0)$ is even.
The count formula says $H(z)=C-z-2R(z)$, where $R(z)$ is the number
of particles at or to the right of $z$, for $z$ at or beyond the left
padding cutoff. The task in row $j$ and column $z+j$ remains precisely
when $R(z)\le j$. Equivalently $2j+z\ge C-H(z)$. A tent with peak
$(x,a)$ contributes the lower corner $((C+x-a)/2,(C-x-a)/2)$.
Every lower corner has nonnegative row, and its column is at least
the cutoff plus the number of particles. This proves the equivalence
even in rows where $z$ might lie to the left of the cutoff.

The count threshold at the observation is rounded up, so its zero-based
label is one less. The joint particle event therefore gives a joint
last-passage event with both endpoints charged. Translate the entire
array by $(-C/2,-C/2)$ using the stationarity of the environment.
With $M=N^{1/3}$ and mesh $M^{-2}$ the elapsed particle time is $2Nt$.
At a site $p$ of layer $k_p$ use the correction $(Nt-k_p)/M$.
At a starting peak this differs from the prescribed height by a number
in $[-2/M,0]$. At an observation the error lies in $[0,2/M]$.
The exact event also includes the source weight divided by $2M$.

## Checked statements

In `DOV/KSZUnconditional/`, `Frontier` reads a particle configuration
by rows and `Peaks` calculates the corners. `Packed.packed_probability`
(file name followed by declaration) uses the upstream finite-height
law. `Translate`, `Scaling` and `Rounding` prove the common translation,
the exact interpolant identity and both rounding bounds.
The finite formula requires that the requested labels exist and all
source-target pairs are feasible. These are small-mesh conditions.
No asymptotic conclusion follows from the finite formula alone.
