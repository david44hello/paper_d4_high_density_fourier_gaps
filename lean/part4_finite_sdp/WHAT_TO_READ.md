# What to Read

1. **Main statements (compared against `RegistryChallenge.lean`):**
   - `CheckerboardWeights/Paper/Statements.lean` — all 10 declarations in `comparator.json`.
   - `CheckerboardWeights/Defs.lean` — all shared definitions and the four typed companion inputs (`AGInput`, `GInput`, `HInput`, `MInput`, used only by `theorem1`; note that `AGInputFor` also packages three Section 1 / `AG`-extension steps: uniform local bounds `M₀, M_loc` in `unit_gap_pair_limit`, sequential compactness and regularity transfer in `unit_gap_compactness`, and bad-cube sequential compactness with discrepancy-to-Fourier transfer at the end of `discrepancy_tools`).
2. **Proof modules:**
   - `CheckerboardWeights/Core.lean` — `D₄`, `D₄*`, shortest shell `U`, admissible weights, `shellH`.
   - `CheckerboardWeights/BoxInterp.lean` — box-function interpolation and finite sine-weighted PSD matrices (`h ≤ 2/N` and `I_N`).
   - `CheckerboardWeights/Sec1.lean` — Theorem 1, accepted example, and clique obstruction.
   - `CheckerboardWeights/Sec2Bump.lean`, `CheckerboardWeights/Sec2.lean` — Section 2 Proposition and quantitative variant `(2)` (via explicit `sinc^4` even probability `ν` with finite second moment, distinct from a Schwartz bump and the end-of-§2 rate example).
   - `CheckerboardWeights/Sec3.lean` — Theorem 2 and the rescaling bridge `optimizer_iff_rescaled_normalized`.
   - `CheckerboardWeights/Sec4.lean` — normalized support-line count `{6, 9, 10, 11, 12}` and 6-line tetrahedral classification.
   - `CheckerboardWeights/Sec5.lean` — classification of minimizers omitting `e₄` and non-membership in the convex hull of 6-line minimizers.
   - `CheckerboardWeights/Sec6Lower.lean`, `CheckerboardWeights/Sec6Upper.lean`, `CheckerboardWeights/Sec6.lean` — Theorem 3 (symmetric test `L(r)`, lower and upper arithmetic oscillation bounds via quaternion circle rotation, odd-integer equality, nonexistence of `c₆`).
3. **Audit and claim map:**
   - `CLAIM_MAP.tsv`, `AUDIT.md`, `FROZEN_STATEMENTS_SHA256SUMS`, `comparator.json`.
