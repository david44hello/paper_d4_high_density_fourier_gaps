# Fourier gaps, vector colorings and high-density Gaussian optimality in dimension four

Theorem numbers as in version 1.10 of the paper.

The manuscript is dated December 28, 2026. The [front page](../README.md) identifies the paper and licensing terms.

Theorem 1 concerns translation-bounded configurations. A unit gap means that the Fourier transform in cycle frequencies equals half the unit point mass at zero throughout the open unit ball. Given this gap, either vector condition on the spectral shifts of length at least one and less than √2 forces congruence to the checkerboard. For Gaussian energy assume centered density one half and fix 0 < β < 1. Under either vector condition on the spectral shifts of length strictly between β and √2, the checkerboard minimizes energy for sufficiently small positive Gaussian parameters. The threshold depends only on β. Equality for periodic configurations forces congruence.

For the quantitative estimates the same density and range of β apply. The limiting estimate assumes finite lower energy. It imposes no uniform local count bound. For sufficiently small positive parameters one minimizing pair limit suffices for comparison if its diffraction in the open annulus is carried by a Borel set satisfying either vector condition.

**Four of the fifteen comparison statements use outside results.** The unit-gap assertion uses Viazovska's packing function, the four-dimensional lattice bound in G and the one-ball theorem in H. The Gaussian comparison, the quantitative estimates and the limiting criterion use the packing function, the lattice bound and the signed kernel and chart estimates in G. These are explicit theorem hypotheses. These external inputs are not proved here. The library derives the corrected test estimate and the limiting transfer. It declares no additional axioms and assumes no computer checks.

**Eleven statements need none of those outside results.** They cover the finite semidefinite bounds for finite measures carried by countably many nonzero frequencies, the periodic zero-cost test, the thirteen-vertex separation, normalization and two lift inequalities, the proper and fractional coloring implications, the probability representation, the vanishing sequence and the checkerboard example. Normalization and the lift inequalities hold for a given profile satisfying `Magic`. Both lift inequalities assume measures satisfying `Pair`. These implications leave the existence of the packing profile to Viazovska.

The thirteen-point construction separates the vector condition from fractional four-coloring on an open shift set. It makes no diffraction realization claim. The unrestricted Gaussian comparison remains open. The proof uses rational coordinates and an exact matrix certificate in place of the individual cosine estimates, the Fourier coefficient formula and the general rounding argument.

- [Definitions and hypotheses](Annular/Defs.lean)
- [The solution library and proofs](Annular/Paper/Statements.lean)
- [Proof guide and exact sources for G and H](WHAT_TO_READ.md)
- [Claim map](CLAIM_MAP.tsv)

## How to verify

Install Lean with [elan](https://github.com/leanprover/elan), Python 3 and Bash. The toolchain and manifest pin Lean and Mathlib to v4.37.1. From this directory run

```sh
bash scripts/check.sh
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

The first command ends with `PASS Build, source scan and mapped declaration audit.` The second prints the theorem types and kernel dependencies. A successful comparison ends with `Your solution is okay!`

The comparison uses an independent statement file with the same definitions. Its fifteen deliberately open proof bodies are the comparison targets. The solution imports no such bodies. The [axiom report](AUDIT.md) concerns the solution. The explicit hypotheses of a theorem are part of its type and therefore do not appear in that report.

Copyright (C) Dave Goel 2026–now. All rights reserved for new Lean work and documentation. See the repository [license](../LICENSE) and [notice](../NOTICE). The adapted [Bochner theorem](Annular/BochnerBase.lean) retains its Apache-2.0 license.
