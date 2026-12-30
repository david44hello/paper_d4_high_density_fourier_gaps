# Reading the formalization

Formalization version 1.00. Theorem numbers refer to the manuscript dated December 28, 2026. The same convention for formalization versions applies to library headers.

Start with [the proofs](Annular/Paper/Statements.lean) and [their definitions](Annular/Defs.lean). The source map uses lines in the manuscript. The file [RegistryChallenge.lean](RegistryChallenge.lean) restates the definitions and leaves the fifteen compared proofs open. [RegistrySolution.lean](RegistrySolution.lean) imports the complete solution.

The comments above the compared theorems summarize their hypotheses. A named predicate includes every condition in its definition. Other comments, including file introductions, are short descriptions and may omit conditions. Each formal statement gives the precise claim.

## Where the outside results enter

| Name in Lean | Mathematical source | Use |
| --- | --- | --- |
| `Viazovska` | Maryna S. Viazovska, [The sphere packing problem in dimension 8](https://arxiv.org/pdf/1603.04246#page=4), Theorem 3, [Annals of Mathematics 185 (2017), 991–1015](https://doi.org/10.4007/annals.2017.185.3.7) | A radial Schwartz pair normalized at zero, with both signs and nonvanishing off positive even squared lengths. |
| `HermiteFour` | G, *Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model*, Section 6.3 | For a full lattice and positive s, with shortest nonzero length at least s times the square root of two the covolume is at least twice s to the fourth power. Equality identifies the lattice up to an orthogonal map. |
| `OneBall` | H, *One regular ball forces global rigidity at a Fourier gap in four dimensions*, Theorem 2 | Under translation boundedness and a unit gap, one ball of fixed radius in which all first and twenty-fourth squared neighbor distances are sufficiently close to two forces congruence. |
| `SignedAndGeometric` | G, Sections 2 and 3, particularly (4), (5), (8) and the tail argument following (9) | One matching tolerance works for the signed kernel, the zero-defect criterion, and the chart data described below. |

The four statements using outside results are `unit_gap`, `comparison`, `estimates` and `limiting_criterion`. The first uses H. The other three use the signed and geometric estimates. All four use the packing function and the lattice bound. The other comparison statements are general implications for their stated objects. In particular `normalization_at_one`, `lift_bound` and `lift_limit_bound` treat any pair of profiles satisfying `Magic`.

A unit gap fixes the Fourier transform in cycles to half the unit point mass at zero on the open unit ball. The lift assumes `Pair`. The physical measure has uniformly bounded unit-ball masses and dominates the unit point mass at zero. Its Fourier transform is half the frequency measure, and the latter has mass one at zero. The limiting estimates concern `PairLimit` and impose no such condition on the frequency atom.

### Reading the chart hypotheses

The hypotheses in `Coordinates` specify a family of subprobability measures with metric and moment bounds. To see how G supplies them, average the displacements in the local frames over sites and labelings, retaining successful charts without renormalizing. The calculation uses only the stated bounds, with no choice of sampling scheme required in Lean. For a label v the metric bounds place the ratio of actual to reference length between 1/1.1 and 1.1 almost everywhere. The displacement moment uses G (5). G (8) supplies a common coefficient via a root mean and subtracts a nonnegative second-difference term. Moving that term to the left gives the plus sign in `reflection`.

The two equalities in `SplitRows` are equalities of measures of lengths. There is one diagonal occurrence, then the same retained labels on each side, then the missed physical or reference partners. This formulation allows different local frames and does not require choosing a global orientation.

The bound `Missed` controls the total mass of a ball. Here is how G gives it. The bad mass b is the expectation of one plus the squared cube population times the bad-cube indicator, with the indicator multiplying the entire sum. Pair counts are per site. For a ball of radius R at least one, the number of possible unit-cube offsets is bounded by a constant times (1+R)⁴. Pairs touching bad cubes cost at most that factor times the bad mass, by the occupancy and squared-count estimates in G. For other omitted pairs the first site must be within a constant times (1+R) of a bad cube. Farther away a compatible chart covers the ball and its inverse sends a partner back within distance 1.1R. The neighborhood estimate of G Section 3.1 bounds the site mass of these exceptional origins by a constant times (1+R)⁴ times the bad mass. Each such site has at most a constant times (1+R)⁴ good or reference partners. These are the two terms of the bound. The summable estimate for a decaying test is proved in [Tail](Annular/Tail.lean) and [Discarded](Annular/Discarded.lean).

## The proof in the library

### Unit gap and the lift

The site type labels occurrences. A coincident pair with different labels is counted. The liminf is taken in the nonnegative extended reals, so infinite energy cannot turn into zero in the comparison. The code proves the checkerboard density, periodicity, unit gap and energy identity.

[Bochner](Annular/Bochner.lean) identifies normalized continuous real positive definite kernels with transforms of even probabilities after the cycle-frequency scaling. The underlying real-space existence theorem is adapted from work by Michael R. Douglas and Keisuke Suzuki. See [NOTICE](../NOTICE). [Vector](Annular/Vector.lean) truncates the vector assignment to balls and uses the inner products of its translates in L². Completion of volume is allowed for measurability. Norm and edge constraints hold at every point. [Boxes](Annular/Boxes.lean) proves the overlap estimate by polynomial growth, also for dependent generators. [Gram](Annular/Gram.lean) interpolates the finite tests by disjoint translates of a compactly supported positive definite function.

[Rigidity](Annular/Rigidity.lean) collects the eight-dimensional identities. The four-dimensional sums in [Vertical](Annular/Vertical.lean) and [Theta](Annular/Theta.lean) give the needed eight-dimensional summation identity. [ShellSigns](Annular/ShellSigns.lean) obtains the zeros and the slope by touching a lower bound at scale one. [Jets](Annular/Jets.lean) obtains the derivative of J. The argument uses squared lengths. [LimitWeights](Annular/LimitWeights.lean) proves the lift inequality also for almost everywhere limits of weights from even probabilities.

[Exact](Annular/Exact.lean) selects translated windows of small cost and extracts a limit with all squared distances positive even integers. The proof of [Even](Annular/Even.lean) first identifies the containing lattice and then excludes missing sites by a nonnegative low-pass test. [Recovery](Annular/Recovery.lean) proves the precise neighbor conditions needed by H.

### The Gaussian estimate

[Detection](Annular/Detection.lean) proves (4) using one spatially averaged test for count control and countably many observations at the origin to determine the gap. [Assembly](Annular/Assembly.lean) combines the two distinct inputs from G. [TestDualSigned](Annular/TestDualSigned.lean) removes the nonnegative residual. [Moments](Annular/Moments.lean) converts displacement errors to squared-length errors. [Corrected](Annular/Corrected.lean) chooses the origin coefficient by canceling the derivative in physical space. The physical dilation derivative contributed by the origin test at scale one is minus two. [Summation](Annular/Summation.lean) sums the quadratic remainders after this cancellation. [Exponential](Annular/Exponential.lean) gives (6). [Estimate](Annular/Estimate.lean) uses an additive gain of two over fifteen times the difference between the mixed test and the annular cost integrand on the inner ball. The Fourier normalization contributes a factor of one half after integration.

[PairLimits](Annular/PairLimits.lean) proves existence of a minimizing pair limit and identification of the energy. [PairBound](Annular/PairBound.lean) controls short differences by charging a bipartite edge to its smaller-degree endpoint. [Periodization](Annular/Periodization.lean) uses shifted cubes, with padding and an exact density correction. A rectangular row of boxes replaces the cubic array. One common integer shift in four coordinates suffices for the cut estimate. Fourier convergence follows from the common physical bounds. [Transfer](Annular/Transfer.lean) passes the estimate for each fixed admissible weight before taking the infimum.

### Finite tests and separation

[Approximation](Annular/Approximation.lean) gives attainment of each finite minimum and both error bounds for a finite measure carried by countably many nonzero frequencies. Each test uses a finite list of atoms and a nonempty finite subset of their generated subgroup. The full cost is an infimum, with no claim that a continuous weight attains it. The finite programs have no edge equalities. Only the finite Gram condition in the zero-cost criterion imposes them. [Atomic](Annular/Atomic.lean) relates the weighted diffraction measure to the cost infimum.

[Examples](Annular/Examples.lean) includes the open shift example. [TentCyclic](Annular/TentCyclic.lean) uses an exact rational positive semidefinite certificate, and [Tent](Annular/Tent.lean) uses a common random shift. [Graph](Annular/Graph.lean) gives explicit rational points in four-space with the required thirteen-vertex graph. The comparison proves the separation, without reproducing the manuscript's individual cosine estimates, its Fourier coefficient formula or a rounding theorem for all sufficiently large scales. No realization as a Fourier spectrum is claimed.

### Finite checks and library results

Mathlib supplies the Fourier transform on Schwartz functions, integration and convergence of measures, covolume and positive semidefinite matrix operations. In [TentCyclic](Annular/TentCyclic.lean), Lean checks the thirteen entries of the correlation table and the cleared integer certificate, then uses positive semidefiniteness of outer products. In [Graph](Annular/Graph.lean) it checks the two strict squared-distance inequalities on every directed edge among thirteen vertices. The finite decisions are checked by the kernel.

## Verifying the statements

The source scan and axiom audit are run by `scripts/check.sh`. The axiom report covers the mapped solution declarations. The separate statement file can be checked against the solution with `lake --no-cache comparator`. Comparator compares the formal declarations and checks the solution export with the Lean kernel. Matching the statements to the manuscript is a separate reading task. The permitted foundations are propositional extensionality, classical choice and the quotient principle. No additional axiom is declared. The outside mathematical inputs are visible in the theorem types.
