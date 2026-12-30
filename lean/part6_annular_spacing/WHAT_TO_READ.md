# Guide to the formalization
Version 1.00. Module map for Theorems 1, 2, and 3 of the paper (version 1.20).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

[RegistryChallenge](RegistryChallenge.lean) provides a self-contained statement of all three comparison targets; [RegistrySolution](RegistrySolution.lean) imports their proofs from [Statements](AnnularFourierD4/Paper/Statements.lean).

## Definitions and non-vacuity

- [Defs](AnnularFourierD4/Defs.lean) defines `E n`, `E4`, `D4`, `ConfigD n`, `Config`, `UnitGap`, `AnnularSpaced`, `RelaxedAnnular`, `Presentation`, `discrepancyError`, `SpacedCenterSet`, `annularMassOutside`, `annularResidue`, `lowFreqMass`, `ProjectedToDualLattice`, `LocalCopy`, `Comparison`, `Input309K_LinesProjection`, and `Input309G`.
- [Witnesses](AnnularFourierD4/Witnesses.lean) verifies non-vacuity of the core objects (`checkerboard_rigid`, `checkerboard_projectedToDualLattice`, `spacedCenterSet_empty`, `annularMassOutside_empty_eq`) and proves `fourierSupport_eq_dsupport` equating `ConfigD.fourierSupport` with Mathlib's `Distribution.dsupport`.

## Section 2: Sampling Lemma

- [Basic](AnnularFourierD4/Proofs/Basic.lean) proves translation-boundedness properties, Schwartz decay and modulation (`schwartz_modulate`), translation invariance of `fourierSupport`, vanishing outside `fourierSupport`, and `tsum_fourier_eq_zero_of_disjoint_support`.
- [Sampling](AnnularFourierD4/Proofs/Sampling.lean) constructs compactly supported radial Schwartz bump functions (`bumpAt`), positive-Fourier-transform Schwartz probability weights (`exists_pos_prob_schwartz`), pointwise products (`mulSchwartz`), and frequency-shift identities (`fourier_compSubConst`).
- [SamplingCore](AnnularFourierD4/Proofs/SamplingCore.lean) establishes uniform Schwartz sum bounds, Fourier inversion on `mulSchwartz`, countability of `X.Site`, constant-of-scale-convergence, and isolated frequency delta extraction (`isolated_freq_delta`).
- [SamplingMain](AnnularFourierD4/Proofs/SamplingMain.lean) builds conjugate-reflected Schwartz tests (`conjReflSchwartz`) and proves `finite_ball_delta_expansion`, giving the discrete spectral expansion on `B_D(0)` together with the saturation criterion `‖c v‖ = q → X.Saturated v`.
- [SamplingLemma](AnnularFourierD4/Proofs/SamplingLemma.lean) proves `sampling_lemma`: on any open set `Ω ⊆ B_{D/2}(0)` of volume strictly exceeding `q` with at most one nonzero spectral partner per point, the sampling operator `M` decomposes into scalar blocks `q` and Hermitian `2 × 2` blocks `M_v`; if no nonzero frequency were saturated, `M` would be strictly positive and invertible on `L²(Ω)` with `⟨M⁻¹ E_x, E_x⟩ ≤ 1`, contradicting `|Ω| > q` upon integrating against a positive Schwartz weight.

## Section 3: Descent to Fibers

- [FiberDescent](AnnularFourierD4/Proofs/FiberDescent.lean) proves `fiber_descent_step` and its critical-diameter limit `fiber_descent_step_limit`:
  - `rotateConfig` transports `TranslationBounded`, `FourierGap`, `AnnularSpaced`, and `Saturated` along any orthogonal isometry.
  - `exists_1d_smooth_pou` and `exists_lattice_smooth_pou` build a smooth compactly supported partition of unity `χ : 𝓢(E j, ℂ)` adapted to a saturated `j`-lattice basis `b` of covolume `δ`, satisfying `∑_m χ(s + Λ m) = 1`, `(𝓕 χ) 0 = δ`, and `(𝓕 χ) p = 0` on nonzero dual lattice points.
  - Testing `X` against `χ ⊗ g` projects directly to the zero fiber `μ₀ = zeroFiber hjk X` with exact factor `δ⁻¹`, establishing `μ₀.FourierGap (1/(2δ)) √(1 - d²)` uniformly without separate `D ≥ r` / `D < r` cases.
  - `simultaneous_midpoint_lifts` proves lift uniqueness modulo `Λ` under condition (1), `three_point_sq_dist_lt` rules out double partners on `B_{D/2}^k(0)` under condition (2), and `sampling_lemma` produces a saturated frequency in `μ₀` whose lift is saturated in `X`.

## Sections 4 and 5: First Saturated Frequency, Remaining Projections, and Theorem 1

- [TrigBounds](AnnularFourierD4/Proofs/TrigBounds.lean) proves all elementary rational, square-root, `π`, and alternating Taylor trigonometric bounds needed in Sections 4 and 5 (`pi_gt_314159`, `pi_lt_314160`, `s2_chord_bound`, `retained_volume_gt_half`, `j1_D3_sq_lt`, `j1_cond1_lt`, `j1_cond2_lt`, `j2_delta_lt`, `j2_cond1_lt`, `j2_cond2_high`, `j2_cond2_low`, `j2_final_covol_lt_one`).
- [Geometry4D](AnnularFourierD4/Proofs/Geometry4D.lean) proves the Heron formula (`heron4`), circumradius lower bound `4/13`, barycentric circumcenter identity (`circumcenter_barycentric`), and acute-angle bounds (`acute_angle_bounds`).
- [ConePacking](AnnularFourierD4/Proofs/ConePacking.lean) constructs Householder reflections (`unitToUnit`) and proves the spherical cap packing bounds `s2_cap_packing_le_18` and `s3_cap_packing_le_70`.
- [TripleBallVol](AnnularFourierD4/Proofs/TripleBallVol.lean) uses two Householder reflections (`exists_isometry_for_plane`) and the coordinate split `split22` to bound every triple-ball intersection volume by `6 (0.01721)³` (`triple_ball_intersection_vol_lt`).
- [FirstSaturated](AnnularFourierD4/Proofs/FirstSaturated.lean) combines the `≤ 70 × 18 / 2 = 630` unordered partner-pair count with `triple_ball_intersection_vol_lt` and `sampling_lemma` to prove `first_saturated_frequency`: every `X` satisfying Theorem 1's hypotheses has a saturated frequency `v₁` with `1 ≤ ‖v₁‖ < 1.14`.
- [ProjectionsAlgebra](AnnularFourierD4/Proofs/ProjectionsAlgebra.lean) proves the circle three-point bound (`circle_three_points_sq_le`), parallelogram circumradius identity, and the `j = 2` covering and high/low `δ₂` algebraic bounds.
- [Projections](AnnularFourierD4/Proofs/Projections.lean) proves `triangle_vertex_dist_le_circumradius`, `parallelogram_covering_radius`, Gauss 2D basis reduction (`reduced_basis_2d`), the split `δ₂ ≥ 0.93` vs `δ₂ < 0.93` bound (`j2_condition2_bound`), and applies `fiber_descent_step_limit` at `j = 1` and `j = 2` to obtain three independent saturated vectors of Gram determinant `≤ 2 δ₂ / π < 1`, concluding `theorem1_exact_gap_rigidity` via `Input309K_LinesProjection`.

## Sections 6 and 7: Theorems 2 and 3

- [LimitTools](AnnularFourierD4/Proofs/LimitTools.lean) provides the shared vague-convergence, counting, and selection infrastructure: `displaced_halfDensity`, `vague_compact_counting`, `undo_dilation`, `schwartz_vague_limit`, `good_of_rigid_limit`, `exists_positive_probe`, `probe_count_general`, `window_poly_bound_of_probe`, `bounded_limit_of_probe`, `pairing_le_discrepancy`, `select_translation`, and `positive_bad_mass`.
- [RelaxedAnnulus](AnnularFourierD4/Proofs/RelaxedAnnulus.lean) proves `open_good`, `presentation_translationBounded`, `defect_integrable_of_presentation`, the countable unit-ball probe family `unitBallProbe`, uniform Parseval decay (`parseval_le_eta_remainder`), and `theorem2_relaxed_annulus_optimality` by passing the enlarged-collar (`R_j = 10(j + M_Y + 1)`) periodized translates to a rigid vague limit contradicting Theorem 1.
- [PeriodicDefect](AnnularFourierD4/Proofs/PeriodicDefect.lean) proves compactness of `√3/2`-spaced center sets (`spacedCenterSet_subseq`), the countable rational-ball annular probe family (`annulusProbe`, `annulusProbe_separates`), bad-cube detection (`bad_cube_detection`, inequality (4) of §7), and `theorem3_quantitative_periodic_defect` by Parseval averaging over `P.law` and combining with `Input309G.signed_estimate` and `Input309G.residual_growth`.
- [Statements](AnnularFourierD4/Paper/Statements.lean) re-exports the three main theorems under the canonical `AnnularFourierD4` namespace.

## Verification checks

- `scripts/check.sh` verifies [FROZEN_STATEMENTS_SHA256SUMS](FROZEN_STATEMENTS_SHA256SUMS), scans all Lean files for forbidden constructs (`sorry`, custom `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`), builds `AnnularFourierD4` and `RegistrySolution`, runs [PrintAxioms.lean](PrintAxioms.lean), and audits every entry in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).
- `lake --no-cache comparator` exports the challenge statements from [RegistryChallenge.lean](RegistryChallenge.lean) and the proved theorems from [RegistrySolution.lean](RegistrySolution.lean), checks definitional equality of their types and permitted axioms (`propext`, `Classical.choice`, `Quot.sound`), and replays the exported proof terms through Lean's default kernel (`leanchecker`).
- `lake --no-cache comparator --paranoid` additionally replays the exported proof terms through Lean's paranoid kernel (`leanchecker-paranoid`) and independent external type checkers (including `nanoda_bin`, an independent Rust type checker for Lean 4).
