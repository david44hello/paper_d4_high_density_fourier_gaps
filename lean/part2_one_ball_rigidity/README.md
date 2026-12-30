<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked both proofs. Comparator matched them to the independent Lean statements.**

One of the two declarations is unconditional. It constructs the sharp lattice example. The joint theorem covers all six results using two explicit external inputs, which are not proved here. These are the kissing uniqueness theorem of de Laat, Leijenhorst and de Muinck Keizer and, from Corollary 4 onward, Goel's steep Gaussian comparison. No proof step of this paper is assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs. | Passed |
| nanoda | A separate kernel checked the exported proofs. | Passed |
| Comparator | The proved theorems match the independent Lean statements. | Passed |
<!-- LIVE-LINKS-END -->

# One regular ball forces global rigidity at a Fourier gap in four dimensions
Version 1.00. Scope, assumptions and reproduction of the formal proofs.

Dave Goel

Copyright (C) Dave Goel 2026–now. All rights reserved.

Theorem numbers as in version 3.00 of the paper.

## Results and inputs

A configuration is a locally finite collection of occurrences in four-dimensional Euclidean space. Positions may repeat. The reference lattice D₄ consists of integer vectors with even coordinate sum. Rigidity means that an isometry and a bijection of occurrences identify the configuration with D₄, each lattice site occurring once.

A **gap of radius 1−δ** uses frequencies in cycles. For every smooth complex test compactly supported inside the open frequency ball, the sum of its Fourier transform over the configuration converges to half the value of the test at zero. The *unit gap* is the case δ = 0.

The **neighbor test** at a site bounds the absolute errors of the squared first and twenty-fourth neighbor distances from 2. Distances use the whole configuration, even when only sites in a ball are tested. The **separation test** checks all pairs of distinct occurrences inside the indicated ball.

[The joint proof](BallRigidity/Results.lean) uses a common choice of the constants e, r, b and R, with 0 < e ≤ 1, r > 0, 0 < b < 1 and R > 0. There are two outside mathematical hypotheses and no added axiom declarations or computer checks.

* Theorems 1–3 use [`DLMK_Kissing24`](D4GaussianOptimality/Statements.lean), the uniqueness theorem for 24 unit vectors at mutual distance at least one. See [de Laat, Leijenhorst and de Muinck Keizer, Theorem 5.3](https://arxiv.org/abs/2404.18794). The [scaling and exclusion argument](BallRigidity/KissingBridge.lean) is proved in the library.
* Corollary 4, Theorem 5 and the final near-unit gap assertion also use [`GoelComparison`](D4GaussianOptimality/Statements.lean), the steep Gaussian comparison for simple configurations of centered density 1/8 at sufficiently large parameters. See [Goel, Theorem 1.3(1)](https://zenodo.org/records/25582075). The proof [changes normalization](BallRigidity/ScaleBridge.lean) to density 1/2. The high-density gap reduction used in Part III is [proved here](FourierGaps/ReductionOnly.lean).

| Result | Hypothesis and conclusion |
| --- | --- |
| [Theorem 1](BallRigidity/Reconstruct.lean) | Neighbor error at most e everywhere gives rigidity at the unit gap and a uniform sharp near-gap coefficient of 12. |
| [Theorem 2](BallRigidity/Exact.lean) | Under translation boundedness and the unit gap, the neighbor test at tolerance e in one ball of radius r gives rigidity. |
| [Theorem 3](BallRigidity/Results.lean) | Fix S ≥ r+1. If every radius-S ball contains a radius-(r+1) ball with neighbor error at most e/2, Gaussian comparison holds for 0 < a ≤ a₀(S) for some positive threshold. |
| [Corollary 4](BallRigidity/Separation.lean) | Under translation boundedness and the unit gap, separation by √2−b in one ball of radius R gives rigidity. Global separation by √2−b gives the sharp near-gap estimate. Theorem 3 also holds for S ≥ R+1 using separation by √2−b/2 in the radius-(R+1) ball. |
| [Theorem 5](BallRigidity/Exponential.lean) | For a > 0 and T = π²/a sufficiently large, let S = exp(κT) with absolute κ > 0. Gaussian comparison holds if every radius-S ball contains a tested ball. It also holds with just one tested ball if there is a full-rank period cell with at most S occurrences. |
| [Near-unit gaps](BallRigidity/Near.lean) | For a translation-bounded configuration with the shrinking gap, one tested ball gives the same sharp global estimate. No recurrence or periodicity is required. |

In the last two rows a **tested ball** has radius max(r,R)+6. It meets either the neighbor test at tolerance e/4 or the separation test at distance √2−b/4. The choice may vary by ball.

In each near-gap estimate, for every ε > 0 the neighbor error is at most (12+ε)δ everywhere for all sufficiently small positive δ < 1. The [one-site lattice construction](BallRigidity/Sharpness.lean) achieves error exactly 2(1+s)⁶−2 and satisfies the gap identity at radius 1−s for every 0 < s ≤ 1/20. Its proof uses only the three standard Lean axioms.

Every Gaussian comparison here assumes density 1/2 in centered balls. Energy is the lower limit of the mean per occurrence of the ordered Gaussian pair sum, omitting only identical indices. It is at least the D₄ value. Equality for a periodic competitor implies rigidity. The parameter thresholds are existential.

The [reading guide](WHAT_TO_READ.md) explains the alternative proof of the half-space result, the supplementary [exceptional-site criteria](BallRigidity/SparseEnergy.lean) and the [examples](BallRigidity/Examples.lean). The [claim map](CLAIM_MAP.tsv) and [audit](AUDIT.md) distinguish statements from kernel dependencies. The proof does not classify arbitrary unit-gap configurations without a local test.

## Reproduce the checks

Use Lean and Mathlib 4.37.1. Run these commands from this directory.

```sh
scripts/check.sh
lake --no-cache comparator
lake --no-cache comparator --paranoid
```

The first builds the solution, verifies selected file hashes and checks the axiom dependencies of all mapped declarations. The other commands compare the two declarations in [RegistryChallenge](RegistryChallenge.lean) with [RegistrySolution](RegistrySolution.lean), with extra kernel checks in the last command. The two open bodies in the comparison file are intentional. The solution does not import them. The audit records kernel dependencies. The theorem types display the hypotheses.
