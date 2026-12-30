<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs of the main results. | Passed |
| nanoda | An independent kernel checked the exported proofs of those results. | Passed |
| Comparator | The proved theorems match the Lean statements in the comparison file. | Passed |
<!-- LIVE-LINKS-END -->

# Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model
Version 2.60. Scope of the stability results, exact gap classifications and signed estimate.

Copyright (C) Dave Goel 2026–now. All rights reserved.

Theorem numbers as in version 1.00 of the paper.

Dave Goel

## What is proved

A configuration is a locally finite collection of occurrences in four-dimensional Euclidean space. Coincident points retain their multiplicities. At half-density the number of occurrences in a centered ball divided by its volume tends to one half. Gaussian energy counts ordered pairs of distinct occurrences, divides by the number of occurrences in the ball and takes the lower limit as its radius grows. The reference energy is the sum over the nonzero vectors of the checkerboard lattice D₄.

In Theorem 1, each starting configuration has half-density. For some positive bounds on the Gaussian parameter and on displacement, every bijection moving each occurrence at most that far gives energy at least the reference energy for all positive parameters through the bound. If the displaced configuration is periodic, equality forces congruence to D₄.

The **unit gap** means that on the open unit ball in frequency space the Fourier transform of the counting measure equals a point mass of weight one half at zero. Frequencies are in cycles per unit length. Both classification propositions assume translation boundedness and the unit gap. They conclude congruence to D₄.

| Result | Declaration in `FourierGaps` | Scope |
| --- | --- | --- |
| Theorem 1 | `high_density` | Both classes below, with periodic equality rigidity |
| Theorem 1, part 1 | `high_density_layers` | For each fixed 0 < U < 2, parallel layers with one common positive covolume 2u ≤ 2U. Bases and origins can vary independently. |
| Theorem 1, part 2 | `high_density_periods` | Three independent periods spanning a lattice of covolume at most twice the square root of six plus an absolute positive margin |
| Theorem 2 | `gap_reduction` | Uniform comparison on a tail of a sequence of half-density classes under the limit hypothesis below |
| Lemma (4) | `signed_estimate` | For periodic half-density configurations at large T, signed excess is bounded below by a positive multiple of strain minus a constant times bad mass. If both quantities vanish at the supplied matching tolerance, the configuration is rigid. |
| Proposition 3 | `varying_classification` | Parallel layers of one common positive covolume strictly below four |
| Proposition 4 | `period_classification` | Three independent periods of covolume from four through twice the square root of six, including both endpoints |

Theorem 2 assumes that every translation-bounded vague limit of translates along class indices tending to infinity is rigid whenever the limit has the unit gap. Only the limit needs the gap. The conclusion gives one threshold for all sufficiently large indices and all sufficiently small positive parameters, without further displacement. The theorem gives a one-way reduction. The unrestricted classification remains open.

The positive margin beyond twice the square root of six is an energy result. Exact classification reaches the closed endpoint. The proofs of both stability results supply the limit hypothesis without assuming any outside theorem or computation.

[Foundation](D4GaussianOptimality/Foundation.lean) defines the terms. [Assembly](FourierGaps/Assembly.lean) combines the proofs. The [reading guide](WHAT_TO_READ.md) explains alternative arguments and the intermediate statements that differ from the paper, including the local chart estimates of Sections 3 and 4. The [claim map](CLAIM_MAP.tsv) identifies which declarations are compared. It also lists supporting lemmas in the library. The audit records the axiom dependencies of all mapped declarations.

## Reproduce the checks

From this directory, with the pinned Lean and Mathlib versions, run

```sh
scripts/check.sh
lake --no-cache comparator
lake --no-cache comparator --paranoid
```

The first command builds the solution, checks the selected statement hashes, inspects the seven main declarations and audits the dependencies of all mapped results. The other commands compare the solution with [RegistryChallenge](RegistryChallenge.lean). That file contains seven intentionally open theorem bodies. The proof library and [RegistrySolution](RegistrySolution.lean) do not import the challenge. An axiom list alone cannot tell you whether a statement has additional hypotheses. Read each Lean type and its defining predicates as well. The last command requests additional kernel checks. The table above lists the completed checks on the seven comparison targets.
