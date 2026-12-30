<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs of the main results. | Passed |
| nanoda | An independent kernel checked the exported proofs of those results. | Passed |
| Comparator | The proved theorems match the Lean statements in the comparison file. | Passed |
<!-- LIVE-LINKS-END -->

# High-density Gaussian optimality of the four-dimensional checkerboard on parallel lines and planes
Version 1.00. The indexing bounds, the two row classes and independent choices in each plane.

Dave Goel

Copyright (C) Dave Goel 2026–now. All rights reserved.

Theorem numbers as in version 5.10 of the paper.

## What is proved

Each of the three theorems compares a configuration in four-dimensional Euclidean space with the checkerboard D₄, the integer vectors whose coordinate sum is even. The starting configuration is locally finite and has centered density one half. Each occurrence can move independently by at most a fixed positive distance. The energy of the resulting configuration is at least that of D₄ for every positive Gaussian parameter up to a fixed positive bound. **If the displaced configuration is periodic, equality implies congruence to D₄.** The inequality allows nonperiodic configurations. Uniqueness in the nonperiodic case is outside these results.

Inside a ball centered at the origin, sum exp(−a‖x−y‖²) over ordered pairs of distinct occurrences and divide by the number of occurrences. The energy is the lower limit as the radius tends to infinity. Two occurrences at the same position still contribute a pair. The checkerboard energy is the sum over the nonzero vectors of D₄. Bounded displacements preserve the density.

Write B = (1+√3)/2. Indexing density is the number of sites of the indexing lattice per unit volume in its own subspace, even when some fibers are empty.

| Paper | Lean theorem | Scope |
| --- | --- | --- |
| Theorem 1 | `Projected.theorem_one` | One positive margin σ and one pair of displacement and parameter bounds work for both classes below. |
| Theorem 2 | `Projected.theorem_two` | Both transverse row arrangements below, with the indicated dependence of the bounds. |
| Theorem 3 | `Projected.theorem_three` | The enlarged class of indexed planes below with its own positive margin and absolute bounds. |

**Theorem 1.** For parallel lines, the orthogonal projection into the transverse three-space lies in a translated lattice of density at most B+σ. The points on each line are arbitrary. For parallel planes the transverse lattice has density at most 1+σ. Each occupied plane carries a single translated planar Bravais lattice without repetitions. Its shape, orientation and area may vary with the plane.

**Theorem 2.** In the first class, choose finitely or countably many rows at arbitrary heights, each shifted independently, with common positive step d. Each transverse occurrence carries a planar Bravais lattice of common area 2δ, with 0 < δ ≤ 1 and covering radius at most C. Transverse positions can repeat. Require 0 < δd ≤ 2−η for fixed 0 < η < 2. Only C and η can affect the bounds. In the second class, heights are the integers. Each row has an arbitrary shift and a step 1/q with 24/25 ≤ q ≤ 1 chosen independently. Each position carries a single Bravais lattice or is empty. Here the bounds are absolute.

**Theorem 3.** The transverse lattice has density at most 1+σ. In each plane independently one can choose an empty fiber, a translated Bravais lattice, any pattern with a nonzero period of length at most 4+σ, or arbitrary points on a translated grid of parallel lines of indexing density at most B+σ. The directions may vary from plane to plane. The same σ works for all three bounds within this theorem.

## Proofs and checks

[Foundation](D4GaussianOptimality/Foundation.lean) defines the energy, density, displacements, classes and comparison. All three conclusions are proved without an assumed intermediate step, a cited axiom or an external computation. The included library proves the results used from the companion paper on Fourier gaps. The [reading guide](WHAT_TO_READ.md) explains the proof and where it differs from the paper. The [claim map](CLAIM_MAP.tsv) lists the three comparison targets and supporting results. The [audit](AUDIT.md) lists their kernel dependencies.

Build with the pinned Lean and Mathlib versions from this directory.

```sh
scripts/check.sh
lake --no-cache comparator
lake --no-cache comparator --paranoid
```

The script checks the selected file hashes, scans the sources, builds the proof and audits the mapped declarations. [RegistryChallenge](RegistryChallenge.lean) states the three goals independently. Only that file has open theorem bodies, one per goal. [RegistrySolution](RegistrySolution.lean) imports the complete proofs and does not import the challenge. Comparator checks agreement with the Lean statements. Comparing those statements with the paper requires reading their definitions as well.
