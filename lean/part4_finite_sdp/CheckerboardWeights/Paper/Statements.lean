-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CheckerboardWeights.Defs
import CheckerboardWeights.Sec1
import CheckerboardWeights.Sec2
import CheckerboardWeights.Sec3
import CheckerboardWeights.Sec4
import CheckerboardWeights.Sec5
import CheckerboardWeights.Sec6

/-!
# Main Statements (Version 1.10)

*Finite tests and sharp costs for the four-dimensional checkerboard Fourier criterion*
(December 28, 2026).

This file lists all six main results of the paper (Theorems 1–3 and the Propositions of
Sections 2, 4, and 5) together with the non-vacuity checkerboard/shell witnesses.
All results of Sections 2–6 and the Section 1 example and clique obstruction are unconditional
from Lean's three standard axioms. Only Theorem 1 uses the four typed companion inputs
(`AGInput`, `GInput`, `HInput`, `MInput`), where `AGInputFor` also packages three Section 1 /
`AG`-extension steps: uniform local bounds `M₀, M_loc` in `unit_gap_pair_limit`, sequential
compactness and regularity transfer in `unit_gap_compactness`, and bad-cube sequential
compactness with discrepancy-to-Fourier transfer at the end of `discrepancy_tools`.
-/

@[expose] public section
noncomputable section

namespace CheckerboardWeights.Paper

open Real MeasureTheory Filter Asymptotics
open scoped Classical Topology ENNReal

/-! ## Section 1: Theorem 1 (Finite PSD matrix criterion) -/

/-- **Theorem 1** (Section 1): There is an absolute `N₀` such that for each fixed `N ≥ N₀`:
1. Any translation-bounded unit-gap configuration whose Fourier support on `1 ≤ ‖ξ‖ < √2`
   lies in `E_C` for some accepted `C` is congruent to the checkerboard `D₄`.
2. For each `0 < β < 1`, there exist `a₀, δ₀ > 0` depending only on `N, β` such that any
   translation-bounded configuration `Y` of centered density `1/2` with Fourier support on
   `β < ‖ξ‖ < √2` inside `E_C` for an accepted `C` obeys high-density Gaussian comparison
   for all `0 < a ≤ a₀` after any sitewise displacement `X` of size at most `δ₀`, with
   periodic equality after displacement forcing congruence.
3. For each `0 < β < 1`, there exist `c, K, T₀ > 0` and a compact subannulus `KAnn`
   containing the unit sphere in its interior (all depending only on `N, β`) such that for
   every periodic density-`1/2` presentation `P` and every `a > 0` with `π² / a ≥ T₀`,
   `Δ_T ≥ c (b + S) - K min_{C accepted} η({β < ‖ξ‖ < √2} \ E_C)` (and similarly on `KAnn \ E_C`).

Conditional on the four typed companion inputs `AGInput θ`, `GInput θ`, `HInput`, `MInput`,
where `AGInputFor` also packages three Section 1 / `AG`-extension steps: uniform local bounds
`M₀, M_loc` in `unit_gap_pair_limit`, sequential compactness and regularity transfer in
`unit_gap_compactness`, and bad-cube sequential compactness with discrepancy-to-Fourier transfer
at the end of `discrepancy_tools`. -/
theorem theorem1 {θ : ℝ}
    (hAG : AGInput θ) (hG : GInput θ) (hH : HInput) (hM : MInput) :
    ∃ N₀ : ℕ, 10 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (∀ X : Config, X.TranslationBounded → X.UnitGap →
        (∃ C : Finset E4, Accepted N C ∧ spectrum X ∩ unitAnnulus ⊆ E_C N C) →
        X.Rigid) ∧
      (∀ β : ℝ, 0 < β → β < 1 →
        ∃ a₀ δ₀ : ℝ, 0 < a₀ ∧ 0 < δ₀ ∧
          ∀ Y X : Config, Y.TranslationBounded → Y.HalfDensity →
            (∃ C : Finset E4, Accepted N C ∧ spectrum Y ∩ annulus β ⊆ E_C N C) →
            Config.Displaced Y X δ₀ →
            ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a) ∧
      (∀ β : ℝ, 0 < β → β < 1 →
        ∃ (c K T₀ β' r' : ℝ),
          0 < c ∧ 0 < K ∧ 0 < T₀ ∧ β < β' ∧ β' < 1 ∧ 1 < r' ∧ r' < √2 ∧
          ∀ a : ℝ, 0 < a → T₀ ≤ scale a →
            ∀ (X : Config) (P : Presentation X), X.HalfDensity →
              (∃ C : Finset E4, Accepted N C) ∧
              ∀ C : Finset E4, Accepted N C →
                c * (P.badMass θ + P.strain θ) -
                  K * (diffraction P).real (annulus β \ E_C N C) ≤ delta X a ∧
                c * (P.badMass θ + P.strain θ) -
                  K * (diffraction P).real ({ξ : E4 | β' ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r'} \ E_C N C) ≤
                    delta X a) :=
  theorem1_proof hAG hG hH hM

/-! ## Section 2: Finite sine-weighted PSD matrix limit and quantitative bound -/

/-- **Section 2 Proposition**:
For any finite positive measure `κ` carried by `{β ≤ ‖ξ‖ ≤ √2}` (`β > 0`):
1. For every `N ≥ 2`, the finite matrix minimum `I_N(κ)` is attained by a feasible PSD matrix
   and satisfies `I(κ) ≤ I_N(κ)`.
2. `I_N(κ) → I(κ)` as `N → ∞`.
3. For every admissible `h = weightOf λ` whose `λ` has finite second moment `V = ∫ ‖x‖² dλ`,
   `I_N(κ) ≤ ∫ h dκ + (3π² / (4 N²)) (1 + 2 V) ‖κ‖` for every `N ≥ 2` (equation `(1)`).
4. If `κ̂_-(x) → 0` as `‖x‖ → ∞`, then `I(κ)` is attained by some admissible `h`, and
   `I(κ) = 0` iff some admissible `h` vanishes everywhere on the topological support of `κ`. -/
theorem section2_proposition (β : ℝ) (hβ : 0 < β) (κ : Measure E4) [IsFiniteMeasure κ]
    (hsupp : κ {ξ : E4 | β ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ √2}ᶜ = 0) :
    (∀ N : ℕ, 2 ≤ N →
      (∃ M : Matrix (GridIdx N) (GridIdx N) ℝ, FeasibleMat N M ∧ matrixObjective N κ M = costIN N κ) ∧
      costI κ ≤ costIN N κ) ∧
    Tendsto (fun N : ℕ => costIN N κ) atTop (𝓝 (costI κ)) ∧
    (∀ (N : ℕ) (lam : Measure E4), 2 ≤ N → IsEvenProb lam → Admissible (weightOf lam) →
      Integrable (fun x : E4 => ‖x‖ ^ 2) lam →
      costIN N κ ≤ (∫ ξ, weightOf lam ξ ∂κ) +
        (3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) *
          (1 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂lam) * κ.real Set.univ) ∧
    (Tendsto (kappaHatNeg κ) (cocompact E4) (𝓝 0) →
      (∃ lam : Measure E4, IsOptimizer κ lam) ∧
      (costI κ = 0 ↔
        ∃ h : E4 → ℝ, Admissible h ∧
          ∀ ξ : E4, (∀ U : Set E4, IsOpen U → ξ ∈ U → κ U ≠ 0) → h ξ = 0)) :=
  section2_proposition_proof β hβ κ hsupp

/-- **Section 2 Quantitative Variant (2)**:
For any `β > 0`, there exists a fixed even probability `ν` with finite second moment `V_ν`,
nonnegative Fourier transform `ν̂ ≥ 0`, and `ν̂` supported in the open ball of radius `β`
(depending ONLY on `β`, not on `κ`, `N`, or `R`) such that for every finite positive measure `κ`
carried by `{β ≤ ‖ξ‖ ≤ √2}`, every `N ≥ 2`, and every `R > 0`,
`0 ≤ I_N(κ) - I(κ) ≤ (3/4) E_R(κ) + (3π² / (4 N²)) (1 + 2 R² + 2 V_ν) ‖κ‖`. -/
theorem section2_quantitative_variant (β : ℝ) (hβ : 0 < β) :
    ∃ ν : Measure E4, IsEvenProb ν ∧ Integrable (fun x : E4 => ‖x‖ ^ 2) ν ∧
      (∀ ξ : E4, 0 ≤ fourierCos ν ξ) ∧
      (∀ ξ : E4, β ≤ ‖ξ‖ → fourierCos ν ξ = 0) ∧
      ∀ (κ : Measure E4) [IsFiniteMeasure κ],
        κ {ξ : E4 | β ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ √2}ᶜ = 0 →
        ∀ (N : ℕ) (R : ℝ), 2 ≤ N → 0 < R →
          0 ≤ costIN N κ - costI κ ∧
          costIN N κ - costI κ ≤
            (3 / 4 : ℝ) * tailError κ R +
              (3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) *
                (1 + 2 * R ^ 2 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂ν) * κ.real Set.univ :=
  section2_quantitative_variant_proof β hβ

/-! ## Section 3: Theorem 2 (Exact small-radius cost on thickened checkerboard shell) -/

/-- **Theorem 2** (Section 3): For `lawZ ∈ {unitBallProb, unitSphereProb}` (with second
coordinate moment `γ = 1/6` for the ball and `γ = 1/4` for the sphere):
1. For all sufficiently small `r > 0`, there is a unique critical point `s(r)` near `1` of
   `s ↦ M(s e₁) B(r s)` satisfying
   `I(κ_r) = 1/4 + (3/4) M(s(r) e₁) B(r s(r)) = (π² γ / 2) r² + O(r⁴)` and
   `s(r) = 1 - 4 γ r² + O(r⁴)` (equation `(3)`).
2. The uniform probability on `s(r) • U` attains `I(κ_r)`, and every optimizing even
   probability is supported on `s(r) • U`.
3. In particular `γ = 1/6` for the 4-ball (leading coefficient `π² / 12`) and `γ = 1/4` for
   the 3-sphere.
4. For worst-case cost on `{dist(ξ, U) ≤ r}`, `W(r) = (π² / 8) r² + O(r⁴)` (equation `(4)`). -/
theorem theorem2 :
    coordSecondMoment unitBallProb = 1 / 6 ∧
    coordSecondMoment unitSphereProb = 1 / 4 ∧
    (∀ lawZ : Measure E4, lawZ = unitBallProb ∨ lawZ = unitSphereProb →
      ∃ (s : ℝ → ℝ) (r₀ δ : ℝ), 0 < r₀ ∧ 0 < δ ∧
        (∀ r : ℝ, 0 < r → r ≤ r₀ →
          |s r - 1| < δ ∧
          deriv (fun t : ℝ => shellM (t • stdBasis 0) * radialB lawZ (r * t)) (s r) = 0 ∧
          (∀ t : ℝ, |t - 1| < δ →
            deriv (fun u : ℝ => shellM (u • stdBasis 0) * radialB lawZ (r * u)) t = 0 →
            t = s r) ∧
          costI (thickenedShell lawZ r) =
            1 / 4 + (3 / 4 : ℝ) * shellM (s r • stdBasis 0) * radialB lawZ (r * s r) ∧
          IsOptimizer (thickenedShell lawZ r) (uniformDilatedShell (s r)) ∧
          (∀ lam : Measure E4, IsOptimizer (thickenedShell lawZ r) lam →
            lam ((fun u : E4 => s r • u) '' (shellU : Set E4))ᶜ = 0)) ∧
        (fun r : ℝ =>
          costI (thickenedShell lawZ r) -
            (Real.pi ^ 2 * coordSecondMoment lawZ / 2) * r ^ 2) =O[𝓝[>] (0 : ℝ)]
          (fun r : ℝ => r ^ 4) ∧
        (fun r : ℝ =>
          s r - (1 - 4 * coordSecondMoment lawZ * r ^ 2)) =O[𝓝[>] (0 : ℝ)]
          (fun r : ℝ => r ^ 4)) ∧
    ((fun r : ℝ => worstCost r - (Real.pi ^ 2 / 8) * r ^ 2) =O[𝓝[>] (0 : ℝ)]
      (fun r : ℝ => r ^ 4)) :=
  theorem2_proof

/-! ## Section 4: Proposition (Fewest directions and tetrahedral 6-line minimizers) -/

/-- **Section 4 Proposition**: For `lawZ ∈ {unitBallProb, unitSphereProb}` and all sufficiently
small `r > 0` (with optimal shell scale `s(r)` from Theorem 2):
1. The possible numbers of lines through the origin in the support of an optimizing even
   probability for `κ_r` are exactly `{6, 9, 10, 11, 12}`.
2. An optimizing even probability has `6` support lines if and only if it is the uniform
   probability on the `12` directed edges of a regular tetrahedron of side `s(r)` up to
   orthogonal symmetries preserving `U`. -/
theorem section4_proposition (lawZ : Measure E4)
    (hlaw : lawZ = unitBallProb ∨ lawZ = unitSphereProb) :
    ∃ (s : ℝ → ℝ) (r₀ : ℝ), 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        0 < s r ∧
        (∀ lam : Measure E4, IsOptimizer (thickenedShell lawZ r) lam →
          lam ((fun u : E4 => s r • u) '' (shellU : Set E4))ᶜ = 0) ∧
        ({k : ℕ | ∃ lam : Measure E4,
            IsOptimizer (thickenedShell lawZ r) lam ∧ supportLineCount (s r) lam = k} =
          ({6, 9, 10, 11, 12} : Set ℕ)) ∧
        (∀ lam : Measure E4, IsOptimizer (thickenedShell lawZ r) lam →
          (supportLineCount (s r) lam = 6 ↔
            ∃ g : E4 ≃ₗᵢ[ℝ] E4, IsShellSymmetry g ∧ lam = tetrahedralMeasure (s r) g)) := by
  obtain ⟨hγB, hγS, hmain, _⟩ := theorem2_proof
  obtain ⟨s, r₀, δ, hr₀_pos, hδ_pos, hfor, _, hs_asymp⟩ := hmain lawZ hlaw
  rw [Asymptotics.isBigO_iff] at hs_asymp
  obtain ⟨C, hC⟩ := hs_asymp
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨r_pos, hr_pos, hr_C⟩ := hC
  let γ : ℝ := coordSecondMoment lawZ
  have hγ_nn : 0 ≤ γ := by
    rcases hlaw with rfl | rfl
    · dsimp [γ]; rw [hγB]; norm_num
    · dsimp [γ]; rw [hγS]; norm_num
  let r₁ : ℝ := min r₀ (min (r_pos / 2) (min (1 / (16 * γ + 4)) (1 / (4 * max C 0 + 4))))
  refine ⟨s, r₁, lt_min hr₀_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
    fun r hr0 hrr => ?_⟩
  have hrr₀ : r ≤ r₀ := hrr.trans (min_le_left _ _)
  have hlt_rpos : r < r_pos :=
    lt_of_le_of_lt (hrr.trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
  have hbd := hr_C (by rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hlt_rpos) hr0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0.le 4)] at hbd
  have h4γ : 4 * γ * r ^ 2 ≤ 1 / 4 := by
    have h1 : r ≤ 1 / (16 * γ + 4) :=
      hrr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : r * (16 * γ + 4) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    have hr1 : r ≤ 1 / 4 := by
      have : 0 ≤ 16 * γ * r := by positivity
      linarith
    have hr2 : r ^ 2 ≤ r := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hr2 (show 0 ≤ 4 * γ by positivity)
    linarith [show 0 ≤ 4 * r by positivity]
  have hCr4 : C * r ^ 4 ≤ 1 / 4 := by
    have h1 : r ≤ 1 / (4 * max C 0 + 4) :=
      hrr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : r * (4 * max C 0 + 4) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    have hr1 : r ≤ 1 / 4 := by
      have : 0 ≤ 4 * max C 0 * r := mul_nonneg (mul_nonneg (by norm_num) (le_max_right C 0)) hr0.le
      linarith
    have hr4 : r ^ 4 ≤ r := by
      have hsq : r ^ 2 ≤ r := by nlinarith
      have h3 : r ^ 3 ≤ r := by nlinarith
      nlinarith
    have hle : C * r ^ 4 ≤ max C 0 * r := by
      calc C * r ^ 4 ≤ max C 0 * r ^ 4 :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hr0.le 4)
        _ ≤ max C 0 * r := mul_le_mul_of_nonneg_left hr4 (le_max_right C 0)
    linarith [show 0 ≤ 4 * r by positivity]
  have hs_pos : 0 < s r := by
    have hlo := (abs_le.mp hbd).1
    dsimp [γ] at h4γ
    linarith
  obtain ⟨_, _, _, _, hopt_unif, hsupp_all⟩ := hfor r hr0 hrr₀
  have hbridge := optimizer_iff_rescaled_normalized lawZ hlaw hs_pos hopt_unif hsupp_all
  obtain ⟨hcounts, h6char⟩ := section4_normalized_proof
  have hm_inv : Measurable (fun x : E4 => (s r)⁻¹ • x) := measurable_const_smul (s r)⁻¹
  have hm_fwd : Measurable (fun x : E4 => s r • x) := measurable_const_smul (s r)
  have hcomp_id1 : (fun x : E4 => s r • x) ∘ (fun x : E4 => (s r)⁻¹ • x) = id := by
    ext x; simp [smul_smul, mul_inv_cancel₀ hs_pos.ne']
  have hcomp_id2 : (fun x : E4 => (s r)⁻¹ • x) ∘ (fun x : E4 => s r • x) = id := by
    ext x; simp [smul_smul, inv_mul_cancel₀ hs_pos.ne']
  have hcount_eq : ∀ lam : Measure E4,
      supportLineCount (s r) lam = supportLineCount 1 (lam.map (fun x : E4 => (s r)⁻¹ • x)) := by
    intro lam
    unfold supportLineCount
    congr 1; congr 1
    ext u
    simp only [Finset.mem_filter, one_smul]
    refine and_congr_right fun _ => ?_
    have hpre : (fun x : E4 => (s r)⁻¹ • x) ⁻¹' {u} = {s r • u} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h; rw [← h, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      · intro h; rw [h, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
    rw [Measure.real, Measure.real, Measure.map_apply hm_inv (measurableSet_singleton u), hpre]
  have htet_map : ∀ g : E4 ≃ₗᵢ[ℝ] E4,
      (tetrahedralMeasure 1 g).map (fun x : E4 => s r • x) = tetrahedralMeasure (s r) g := by
    intro g
    have hmap_sum : ∀ (S : Finset E4),
        (∑ u ∈ S, Measure.dirac ((1 : ℝ) • g u)).map (fun x : E4 => s r • x) =
        ∑ u ∈ S, Measure.dirac (s r • g u) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a S' ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Measure.map_add _ _ hm_fwd, ih,
          Measure.map_dirac' hm_fwd, one_smul]
    unfold tetrahedralMeasure
    rw [Measure.map_smul]
    · rw [hmap_sum refTetEdges]
    · exact hm_fwd.aemeasurable
  have hfwd_opt : ∀ μ : Measure E4, IsNormalizedShellOpt μ →
      IsOptimizer (thickenedShell lawZ r) (μ.map (fun x : E4 => s r • x)) := by
    intro μ hμ
    rw [hbridge]
    refine ⟨?_, ?_⟩
    · have hmeas_sU : MeasurableSet ((fun u : E4 => s r • u) '' (shellU : Set E4)) :=
        ((shellU.finite_toSet.image _).isClosed).measurableSet
      rw [Measure.map_apply hm_fwd hmeas_sU.compl]
      have hpre : (fun x : E4 => s r • x) ⁻¹' ((fun u : E4 => s r • u) '' (shellU : Set E4))ᶜ =
          (shellU : Set E4)ᶜ := by
        ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image, Finset.mem_coe]
        refine not_congr ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
        rintro ⟨u, hu, heq⟩
        have hxu : u = x := smul_right_injective E4 hs_pos.ne' heq
        rwa [← hxu]
      rw [hpre]
      exact hμ.2.1
    · rwa [Measure.map_map hm_inv hm_fwd, hcomp_id2, Measure.map_id]
  refine ⟨hs_pos, hsupp_all, ?_, ?_⟩
  · rw [← hcounts]
    ext k
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨lam, hlam, rfl⟩
      exact ⟨lam.map (fun x => (s r)⁻¹ • x), ((hbridge lam).mp hlam).2, (hcount_eq lam).symm⟩
    · rintro ⟨μ, hμ, rfl⟩
      refine ⟨μ.map (fun x => s r • x), hfwd_opt μ hμ, ?_⟩
      rw [hcount_eq, Measure.map_map hm_inv hm_fwd, hcomp_id2, Measure.map_id]
  · intro lam hlam
    have hμ : IsNormalizedShellOpt (lam.map (fun x : E4 => (s r)⁻¹ • x)) :=
      ((hbridge lam).mp hlam).2
    rw [hcount_eq lam, h6char _ hμ]
    constructor
    · rintro ⟨g, hg, heq⟩
      refine ⟨g, hg, ?_⟩
      have h1 := congrArg (fun ν : Measure E4 => ν.map (fun x : E4 => s r • x)) heq
      rw [Measure.map_map hm_fwd hm_inv, hcomp_id1, Measure.map_id, htet_map g] at h1
      exact h1
    · rintro ⟨g, hg, rfl⟩
      refine ⟨g, hg, ?_⟩
      rw [← htet_map g, Measure.map_map hm_inv hm_fwd, hcomp_id2, Measure.map_id]

/-! ## Section 5: Proposition (Classification of minimizers omitting a direction) -/

/-- **Section 5 Proposition**:
1. The normalized even probabilities `λ` on `U` with `λ̂ ≥ -1/3` that omit `e₄` (`λ {e₄} = 0`)
   are precisely the measures `missingDirMeasure β b` with `MissingDirParams β b`.
2. In particular, there exists such an optimizing measure (having `11` support lines) whose
   weight vector is not in the convex hull of the six-line normalized optimizers. -/
theorem section5_proposition :
    (∀ lam : Measure E4,
      (IsNormalizedShellOpt lam ∧ lam {stdBasis 3} = 0) ↔
        ∃ β b : Fin 3 → ℝ, MissingDirParams β b ∧ lam = missingDirMeasure β b) ∧
    (∃ lam : Measure E4,
      IsNormalizedShellOpt lam ∧ lam {stdBasis 3} = 0 ∧
      supportLineCount 1 lam = 11 ∧
      shellWeightFn lam ∉
        convexHull ℝ {f : E4 → ℝ | ∃ μ : Measure E4,
          IsNormalizedShellOpt μ ∧ supportLineCount 1 μ = 6 ∧ f = shellWeightFn μ}) :=
  section5_proposition_proof

/-! ## Section 6: Theorem 3 (Sharp arithmetic oscillation of worst-case cost) -/

/-- **Theorem 3** (Section 6):
1. For all sufficiently small `r > 0`, the symmetric test `H` has worst cost `L(r)` on
   `{dist(ξ, U) ≤ r}` (`L(r) = H((1+r) e₁) = (3 + cos²(π r) - 4 cos(π r)) / 8`).
2. There exist absolute constants `c, C, r₀ > 0` such that for all `0 < r ≤ r₀`,
   `c r⁶ (1 - dist(1/r, 2ℤ)²) ≤ L(r) - W(r) ≤ C r⁶ dist(1/r, 2ℤ + 1)`.
3. For all sufficiently large odd integers `k`, `W(1/k) = L(1/k)`, and among `0 < r ≤ r₀`,
   `W(r) = L(r)` iff `1/r` is an odd integer.
4. `W(r) = π² r² / 8 + π⁴ r⁴ / 48 + O(r⁶)`, and there is no constant `c₆` such that
   `W(r) = π² r² / 8 + π⁴ r⁴ / 48 + c₆ r⁶ + o(r⁶)` as `r → 0+`. -/
theorem theorem3 :
    (∀ r : ℝ, symWorstL r = shellH ((1 + r) • stdBasis 0)) ∧
    (∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < r₀ ∧
      (∀ r : ℝ, 0 < r → r ≤ r₀ →
        sSup (shellH '' shellNeighborhood r) = symWorstL r ∧
        c * r ^ 6 * (1 - distEven (1 / r) ^ 2) ≤ symWorstL r - worstCost r ∧
        symWorstL r - worstCost r ≤ C * r ^ 6 * distOdd (1 / r) ∧
        (worstCost r = symWorstL r ↔ ∃ k : ℤ, Odd k ∧ 1 / r = (k : ℝ))) ∧
      (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Odd k →
        worstCost (1 / (k : ℝ)) = symWorstL (1 / (k : ℝ)))) ∧
    ((fun r : ℝ =>
        worstCost r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48))
        =O[𝓝[>] (0 : ℝ)] (fun r : ℝ => r ^ 6)) ∧
    (¬ ∃ c₆ : ℝ,
      (fun r : ℝ =>
        worstCost r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48 + c₆ * r ^ 6))
        =o[𝓝[>] (0 : ℝ)] (fun r : ℝ => r ^ 6)) :=
  theorem3_proof

/-! ## Section 1 supporting theorems (unconditional): example and clique obstruction -/

/-- **Section 1 Example**: For any orthogonal image `g '' U` of the shortest reciprocal shell,
including in `C` all grid differences within `4/N` of `g '' U` yields an accepted set `C`
for all sufficiently large `N`, and the entire `1/N` neighborhood of `g '' U` lies in `E_C`. -/
theorem section1_accepted_example (g : E4 ≃ₗᵢ[ℝ] E4) :
    ∃ N₁ : ℕ, 10 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
      let C : Finset E4 := (diffVN N).filter (fun d => ∃ u ∈ shellU, dist d (g u) ≤ 4 / (N : ℝ))
      Accepted N C ∧
      ∀ u ∈ shellU, ∀ x : E4, dist x (g u) ≤ 1 / (N : ℝ) → x ∈ E_C N C :=
  section1_accepted_example_proof g

/-- **Section 1 Clique Obstruction**: For any `ε > 0`, the open `ε`-neighborhood `A` of the
shortest reciprocal shell `U` fails the finite Gram condition with exact `-1/3` edge entries
(there is a finite subset `B ⊆ ℝ⁴` with no feasible PSD matrix having exact `-1/3` on all
pairs with difference in `A`). -/
theorem section1_clique_obstruction (ε : ℝ) (hε : 0 < ε) :
    let A : Set E4 := {x : E4 | ∃ u ∈ shellU, dist x u < ε}
    ∃ B : Finset E4, ¬ ∃ M : Matrix B B ℝ,
      M.PosSemidef ∧ (∀ p : B, M p p = 1) ∧
      (∀ p q : B, -(1 / 3 : ℝ) ≤ M p q) ∧
      (∀ p q : B, (p : E4) - (q : E4) ∈ A → M p q = -(1 / 3 : ℝ)) :=
  section1_clique_obstruction_proof ε hε

/-! ## Non-vacuity sanity witnesses -/

/-- Non-vacuity witness: `0 ∈ D₄`, `e₁ ∈ dualD4 \ D4`, `e₁ ∈ shellU`, and `stdBasis 0 ≠ 0`. -/
theorem witness_basic_objects :
    (0 : E4) ∈ D4 ∧ stdBasis 0 ∈ dualMinusD4 ∧ stdBasis 0 ∈ shellU ∧ stdBasis 0 ≠ 0 := by
  refine ⟨⟨fun _ => 0, fun i => by simp, by simp⟩, ?_, ?_, ?_⟩
  · refine ⟨Or.inl ⟨fun i => if i = 0 then 1 else 0, fun i => by
      change (if i = 0 then (1 : ℝ) else 0) = _
      by_cases h : i = 0 <;> simp [h]⟩, ?_⟩
    rintro ⟨z, hz, heven⟩
    have hz0 : z 0 = 1 := by
      have := hz 0
      change (1 : ℝ) = (z 0 : ℝ) at this
      exact_mod_cast this.symm
    have hz1 : z 1 = 0 := by
      have := hz 1
      change (0 : ℝ) = (z 1 : ℝ) at this
      exact_mod_cast this.symm
    have hz2 : z 2 = 0 := by
      have := hz 2
      change (0 : ℝ) = (z 2 : ℝ) at this
      exact_mod_cast this.symm
    have hz3 : z 3 = 0 := by
      have := hz 3
      change (0 : ℝ) = (z 3 : ℝ) at this
      exact_mod_cast this.symm
    have hsum : ∑ i : Fin 4, z i = 1 := by
      rw [Fin.sum_univ_four, hz0, hz1, hz2, hz3]
      norm_num
    rw [hsum] at heven
    exact Int.not_even_one heven
  · apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨(0, true), Finset.mem_univ _, by simp [signedAxisVec, boolSign]⟩
  · intro h
    have := congrArg (fun v : E4 => v 0) h
    change (1 : ℝ) = 0 at this
    norm_num at this

end CheckerboardWeights.Paper
