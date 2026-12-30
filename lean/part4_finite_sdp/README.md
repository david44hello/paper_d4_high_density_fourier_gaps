# Formalization: *Finite tests and sharp costs for the four-dimensional checkerboard Fourier criterion*

Lean 4 / Mathlib formalization of version 1.10 (December 28, 2026) of
*Finite tests and sharp costs for the four-dimensional checkerboard Fourier criterion*.

## Scope and Dependency Hygiene

- **No proof placeholders in the library or solution.** The ten placeholders in `RegistryChallenge.lean` are intentional; every declared theorem in `CheckerboardWeights` and `RegistrySolution` depends only on Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), verified by `scripts/check.sh`, `scripts/audit.py`, and `lake --no-cache comparator --config=comparator.json`.
- **Sections 2–6 and the Section 1 Example & Clique Obstruction are completely unconditional.**
- **Theorem 1** (`CheckerboardWeights.Paper.theorem1`) is conditional on four explicitly typed hypothesis structures in `CheckerboardWeights/Defs.lean`:
  - `AGInput θ`: companion results from `AG` (*Fourier gaps, vector colorings and high-density Gaussian optimality in dimension four*, §§2–4, including Viazovska Theorem 3), together with three packaged Section 1 / `AG`-extension analytic steps inside `AGInputFor`:
    1. `AGInputFor.unit_gap_pair_limit`: uniform-across-configurations unit-ball count bound `M₀` and limiting pair-measure local mass bound `M_loc` (rather than deriving them in Lean from `X.UnitGap` and a fixed positive low-pass test);
    2. `AGInputFor.unit_gap_compactness`: sequential compactness extracting a unit-gap limit `Z` that inherits `2ℤ_{>0}` squared distances from vanishing window pair costs and transfers rigidity of `Z` to `RegularAt` on `Metric.ball 0 r₀`;
    3. the final sequential compactness and discrepancy-to-Fourier transfer clause of `AGInputFor.discrepancy_tools` (including for compactly Fourier-supported tests in `{β < ‖ξ‖ < √2} \ E_C`).
  - `GInput θ`: companion results from `G` (*Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model*, §§2–3).
  - `HInput`: companion result from `H` (*One regular ball forces global rigidity at a Fourier gap in four dimensions*, Theorem 2).
  - `MInput`: companion result from `M` (*An annular Fourier condition for high-density optimality of the four-dimensional checkerboard*, §6 through Schwartz convergence only, with `G` §§5.1–5.2).
- Modulo those three packaged steps in `AGInputFor` and the four companion-paper inputs above, the Section 1 arguments of the present paper — box interpolation (`h ≤ 2/N`), uniform frequency mass bound on `B_{√2}` given `M_loc`, uniform positive lower bound on `P(σ)` via `k → ∞` diagonalization, distributional support limit, countable Gaussian-mollification test exhaustion, measurability/integrability of `defect` and `discrepancy`, and combining the signed residual — are proved in Lean in `CheckerboardWeights/Sec1.lean`.

## Notable Formalization Proof Routes

- **Section 2 quantitative variant (`section2_quantitative_variant`):** constructs a fixed even probability measure `ν` with finite second moment whose Fourier transform is nonnegative and vanishes for `‖ξ‖ ≥ β`, using an explicit product of `sinc^4` factors (`Sec2Bump.lean`). This proves the exact uniform quantitative bound `(2)` stated in Section 2 without requiring a Schwartz-class bump (and is distinct from the informal rate example at the end of Section 2).
- **Section 4 rescaling bridge (`section4_proposition`):** links optimal scale `s(r)` from `theorem2_proof` to normalized shell minimizers (`s = 1`) via `optimizer_iff_rescaled_normalized` in `Sec3.lean`, transporting singleton masses, support line counts, and tetrahedral minimizers in `Paper/Statements.lean`.
- **Section 6 upper bound (`section6_upper_bound`):** avoids `O(4)` Haar measure by averaging over a circle of quaternion rotations `R_δ(θ) y = √(1-δ) y + √δ J_rot(θ) y`, where the component perpendicular to `y` is `√δ J_rot(θ) y`. This gives exact orthogonality, chord-distance rotation gain `(D)`, and explicit bounded-`x` Taylor control `(C)` (`Sec6Upper.lean`).

## Verification

```bash
bash scripts/check.sh
lake --no-cache comparator --config=comparator.json
```

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See `../LICENSE`.
