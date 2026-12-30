<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All three main theorems of the paper are proved from Lean's three standard axioms, given two same-author companion results passed as explicit typed hypotheses (`Input309K_LinesProjection` and `Input309G`, the latter including the general compactly supported periodic Parseval identity on the period torus used for both unit-ball and annular tests). Those external hypotheses are not proved in this repository; every proof step of this paper itself is proved with no custom axioms and no `sorry`.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs of all three main theorems. | Passed |
| nanoda | An independent kernel checked the exported proofs of those theorems. | Passed |
| Comparator | The proved theorems match the Lean statements in the comparison file. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/annular-fourier-d4/
<!-- LIVE-LINKS-END -->

# An annular Fourier condition for high-density optimality of the four-dimensional checkerboard
Version 1.00. Lean 4 formalization of Theorems 1, 2, and 3.

Copyright (C) Dave Goel 2026–now. All rights reserved.

Theorem numbers as in version 1.20 of the paper.

Dave Goel

## What is proved

A configuration (`Config := ConfigD 4`) is a locally finite collection of occurrences in four-dimensional Euclidean space `ℝ⁴`, allowing multiplicities. At density one half (`HalfDensity`), the number of occurrences in a centered ball divided by its volume tends to `1/2`. Centered-ball Gaussian energy (`Config.energy a`) counts ordered pairs of distinct occurrences in centered open balls, divides by the number of occurrences in the ball, and takes the lower limit in `ℝ≥0∞`. The reference energy (`reference a = ENNReal.ofReal (energyD4 a)`) is the sum of `e^{-a |v|²}` over nonzero vectors `v` of the four-dimensional checkerboard lattice `D₄ = {x ∈ ℤ⁴ : ∑ x_i ∈ 2ℤ}`.

The Fourier transform uses cycles per unit length (`e^{-2π i ⟨x, ξ⟩}`). A configuration has the **unit gap** (`UnitGap`) if on the open unit ball `B₁(0)` its distributional Fourier transform equals `(1/2) δ₀` against all compactly supported Schwartz tests. Its distributional Fourier support (`fourierSupport X`) is proved in [Witnesses](AnnularFourierD4/Witnesses.lean) to coincide with Mathlib's `Distribution.dsupport`.

| Result | Declaration in `AnnularFourierD4` | Scope |
| --- | --- | --- |
| Theorem 1 | `theorem1_exact_gap_rigidity` | Any translation-bounded counting measure `X` in `ℝ⁴` with `UnitGap` whose nonzero Fourier support in `{1 ≤ ‖ξ‖ < 4/3}` is `√3/2`-spaced (`AnnularSpaced X`) is a rigid image of `D₄`, given `Input309K_LinesProjection`. |
| Theorem 2 | `theorem2_relaxed_annulus_optimality` | For each fixed `0 < β < 1`, there exist `ε, a_* > 0` such that if `Y` is a translation-bounded half-density counting measure satisfying the `(ε, √3/2)` distance alternative on `{β < ‖ξ‖ < 4/3}` (`RelaxedAnnular Y β ε`) and `X` displaces each occurrence of `Y` by at most `ε`, then `E_a(X) ≥ E_a(D₄)` for all `0 < a ≤ a_*`, with periodic equality forcing congruence to `D₄`, given `Input309K_LinesProjection` and `Input309G`. |
| Theorem 3 | `theorem3_quantitative_periodic_defect` | For each fixed `0 < β < 1`, there exist `c, C, ε > 0` and `T_thr ≥ T₀` such that for every periodic half-density configuration `(X, P)` and every `a > 0` with `T = π²/a ≥ T_thr`, `(a/π)² (e^T / T) (E_a(X) - E_a(D₄)) ≥ c (b + S) - C W_ε(X)`, and any non-rigid competitor with `E_a(X) ≤ E_a(D₄)` satisfies `0 < b + S` and `(c/C)(b + S) ≤ W_ε(X)`, given `Input309K_LinesProjection` and `Input309G`. |

## Explicit companion inputs

No custom Lean `axiom` is declared anywhere in the library. The two companion results by the same author that the paper cites are not proved in this repository; instead, they are passed explicitly as typed `Prop` hypotheses in [Defs](AnnularFourierD4/Defs.lean):

- **`Input309K_LinesProjection`** (exact-gap 3D line-projection rigidity, Part I, §§1–3 of the companion lines-projection manuscript): a translation-bounded configuration in `ℝ⁴` with `UnitGap` whose sites project orthogonally into a translate of a 3D lattice of point density at most `1` (`ProjectedToDualLattice X v`) is congruent to `D₄`.
- **`Input309G θ`** (high-density signed energy estimate, periodization collar, residual expansion, and general periodic Parseval identity from the companion Fourier-gap manuscript, §§2–3 and §§5.1–5.2 at matching tolerance `θ > 0`): bundles the `D₄` and periodic energy formulas, the signed excess estimate `c₀ S - C₀ b ≤ P.signedExcess T` with zero-defect rigidity, the finite-collar periodization (`collar`) at arbitrary collar radius `R > 0` and tolerance `δ > 0`, the signed normalization, the nonnegativity, low-frequency exponential growth, and expansion of the residual remainder `P.remainder T`, and `periodic_parseval`. Explicitly, `Input309G.periodic_parseval` assumes Parseval's identity on the period torus for all compactly supported Schwartz tests `f : 𝓢(E4, ℂ)` — extending the companion manuscript's §5.2 unit-ball statement so it also covers the annular Schwartz tests used in §7 of this paper — and this identity is not proved in this repository.

All numerical and geometric inequalities in Sections 4 and 5 (polar-cap packing bounds on `S³` and `S²`, triple-ball intersection volume cuts, circumradius and reduced-basis bounds) are proved directly in Lean from elementary real analysis and alternating Taylor bounds with no external certificate or computer check.

[Defs](AnnularFourierD4/Defs.lean) contains the single canonical set of definitions shared by all statements and proofs. [Witnesses](AnnularFourierD4/Witnesses.lean) provides concrete non-vacuity witnesses (`checkerboard_rigid`, `checkerboard_projectedToDualLattice`, `spacedCenterSet_empty`, `annularMassOutside_empty_eq`) and proves `fourierSupport_eq_dsupport`. [Statements](AnnularFourierD4/Paper/Statements.lean) exports the three main theorems. The [reading guide](WHAT_TO_READ.md) documents each module and proof step. The [claim map](CLAIM_MAP.tsv) lists the compared declarations, and the kernel audit records their axiom dependencies.

## Scope reminders

- Theorem 2 requires the stated `(ε, √3/2)` distance alternative on `{β < |ξ| < 4/3}` before applying the `≤ ε` site displacements.
- Theorem 3 applies to arbitrary periodic density-`1/2` configurations and carries the negative annular-residue term `- C W_ε(X)`; it does not by itself imply an unconditional lower bound on `E_a(X) - E_a(D₄)`.

## Reproduce the checks

From this directory, with the pinned Lean (`v4.37.1`) and Mathlib versions, run

```sh
scripts/check.sh
lake --no-cache comparator
lake --no-cache comparator --paranoid
```

The first command verifies the frozen statement SHA-256 hashes, scans all Lean sources for forbidden constructs, builds the library and [RegistrySolution](RegistrySolution.lean), checks the three main theorem types and axioms in [PrintAxioms](PrintAxioms.lean), and audits every declaration in [CLAIM_MAP.tsv](CLAIM_MAP.tsv). The other two commands compare the proved declarations against [RegistryChallenge](RegistryChallenge.lean), which contains the three intentionally open theorem goals and is not imported by the proof library or `RegistrySolution`.
