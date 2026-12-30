-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.VerticalInterchange
public import Annular.DecayTail

/-!
# Absolute convergence for the horizontal integrals

The partial transform can be estimated both from the direct profile and, by
Fourier inversion, from the dual profile. Using the smaller of the two bounds
gives an integrable factor in the horizontal variable and a summable factor
in the vertical frequency.
-/

@[expose] public section
noncomputable section

namespace Annular.Vertical

open D4GaussianOptimality FourierGaps Real FourierTransform MeasureTheory Filter Metric
open scoped InnerProductSpace SchwartzMap ENNReal

private def weight (x : V) : ℝ := ((1 + ‖x‖) ^ 5)⁻¹

private theorem weight_pos (x : V) : 0 < weight x := by
  unfold weight
  positivity

private theorem weight_le (x : V) : weight x ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))

private theorem weight_integrable : Integrable weight := by
  have hd : (Module.finrank ℝ V : ℝ) < ((5 : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  convert integrable_one_add_norm (μ := volume) hd using 1
  funext x
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rfl

/-- Apply the integral estimate for measures of bounded local mass to counting
measure on the checkerboard. -/
private theorem weight_summable_d4 : Summable fun v : D4 => weight v.val := by
  let μ := Measure.map (Subtype.val : D4 → V) Measure.count
  obtain ⟨N, hN⟩ := checkerboard_bounded
  have hb (y : V) : μ (ball y 1) ≤ ENNReal.ofReal (N : ℝ) := by
    let T : Finset D4 := (checkerboard.translate (-y)).window 1
    have he : (Subtype.val : D4 → V) ⁻¹' ball y 1 = (↑T : Set D4) := by
      ext v
      rw [Set.mem_preimage, mem_ball, dist_eq_norm, sub_eq_add_neg, Finset.mem_coe]
      exact (Config.mem_window (X := checkerboard.translate (-y)) (r := 1) (i := v)).symm
    unfold μ
    rw [Measure.map_apply measurable_subtypeVal measurableSet_ball,
      he, Measure.count_apply_finset, ENNReal.ofReal_natCast]
    exact_mod_cast hN (-y)
  obtain ⟨_, _, h⟩ := uniform_integral_inv_pow N 5 (by norm_num)
  have hi : Integrable weight μ := (h μ hb).1
  have h' := integrable_count_iff.mp (hi.comp_measurable measurable_subtypeVal)
  exact h'.congr fun v => Real.norm_of_nonneg (weight_pos v.val).le

private theorem weight_summable : Summable fun v : dualD4 => weight v.val := by
  apply reciprocal.summable_iff.mp
  refine Summable.of_nonneg_of_le (fun v => (weight_pos _).le) (fun v => ?_)
    (weight_summable_d4.mul_left (2 ^ 5))
  change weight (reciprocal v).val ≤ _
  unfold weight
  rw [reciprocal_norm, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_add, mul_one, ← mul_div_assoc]
  have h : ‖v.val‖ ≤ 2 * ‖v.val‖ / √2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num : √2 ≤ (2 : ℝ)) (norm_nonneg _)
  linarith

/- Apply the polynomial estimate for the central section at a radius whose
square is the sum of the two squared norms. -/
private theorem slice_majorant {p : ℝ → ℝ}
    (hs : ∃ s : 𝓢(V, ℂ), ⇑s = slice p 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ξ y : V,
      ‖slice p ξ y‖ ≤ A * weight ξ ^ 2 * weight y := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨A, hA⟩ := schwartz_pow_mul_norm_le s 15
  refine ⟨|A|, abs_nonneg _, fun ξ y => ?_⟩
  let r := √(‖ξ‖ ^ 2 + ‖y‖ ^ 2)
  let z : V := EuclideanSpace.single 0 r
  have hz : ‖z‖ ^ 2 = ‖ξ‖ ^ 2 + ‖y‖ ^ 2 := by
    simp [z, r, Real.sq_sqrt (by positivity : 0 ≤ ‖ξ‖ ^ 2 + ‖y‖ ^ 2)]
  have hs' : s z = slice p ξ y := by simp [hs, slice, hz]
  have hx : ‖ξ‖ ≤ ‖z‖ := by nlinarith [norm_nonneg z, sq_nonneg ‖y‖]
  have hy : ‖y‖ ≤ ‖z‖ := by nlinarith [norm_nonneg z, sq_nonneg ‖ξ‖]
  have hle : ((1 + ‖ξ‖) ^ 5) ^ 2 * (1 + ‖y‖) ^ 5 ≤ (1 + ‖z‖) ^ 15 := by
    rw [← pow_mul, show 15 = 5 * 2 + 5 by rfl, pow_add]
    gcongr
  unfold weight
  rw [inv_pow, mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀' (by positivity), ← hs']
  exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans ((hA z).trans (le_abs_self _))

private theorem integral_slice_majorant {p : ℝ → ℝ}
    (hs : ∀ ξ, ∃ s : 𝓢(V, ℂ), ⇑s = slice p ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ v : V,
      ‖(𝓕 (slice p ξ)) v‖ ≤ C * weight ξ ^ 2 := by
  obtain ⟨A, hA, h⟩ := slice_majorant (hs 0)
  refine ⟨A * ∫ y, weight y, mul_nonneg hA
    (integral_nonneg fun y => (weight_pos y).le), fun ξ v => ?_⟩
  obtain ⟨s, he⟩ := hs ξ
  have hi : Integrable (slice p ξ) := he ▸ s.integrable
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  calc
    _ ≤ ∫ y, A * weight ξ ^ 2 * weight y :=
      integral_mono hi.norm (weight_integrable.const_mul _) (h ξ)
    _ = _ := by rw [integral_const_mul]; ring

variable {g : Profiles}

theorem continuous_partial (hg : RadialPair g) (v : V) :
    Continuous (partialFourier g v) := by
  obtain ⟨A, hA, h⟩ := slice_majorant (direct_slice hg 0)
  have hc (ξ : V) : Continuous (slice g.direct ξ) := by
    obtain ⟨s, hs⟩ := direct_slice hg ξ
    rw [← hs]
    exact s.continuous
  unfold partialFourier
  simp_rw [Real.fourier_eq]
  refine continuous_of_dominated ?_ ?_ (weight_integrable.const_mul A) ?_
  · intro ξ
    apply Integrable.aestronglyMeasurable
    rw [Real.fourierIntegral_convergent_iff]
    obtain ⟨s, hs⟩ := direct_slice hg ξ
    rw [← hs]
    exact s.integrable
  · intro ξ
    refine Eventually.of_forall fun y => ?_
    rw [Circle.norm_smul]
    refine (h ξ y).trans (mul_le_mul_of_nonneg_right ?_ (weight_pos y).le)
    exact mul_le_of_le_one_right hA (pow_le_one₀ (weight_pos ξ).le (weight_le ξ))
  · refine Eventually.of_forall fun y => ?_
    have he : (fun ξ => slice g.direct ξ y) = slice g.direct y := by
      funext ξ
      simp [slice, add_comm]
    exact (show Continuous (fun ξ => slice g.direct ξ y) from he.symm ▸ hc y).const_smul _

theorem integrable_partial (hg : RadialPair g) (v : V) :
    Integrable (partialFourier g v) := by
  obtain ⟨C, hC, h⟩ := integral_slice_majorant (direct_slice hg)
  refine (weight_integrable.const_mul C).mono'
    (continuous_partial hg v).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  refine (h ξ v).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [sq]
  exact mul_le_of_le_one_right (weight_pos ξ).le (weight_le ξ)

/-- The assumed iterated transform also identifies the partial transform as
the inverse horizontal transform of a dual section. -/
theorem partial_eq_inverse (hg : RadialPair g) (hit : IteratedFourier g) (v : V) :
    partialFourier g v = 𝓕⁻ (slice g.dual v) := by
  have ht : 𝓕 (partialFourier g v) = slice g.dual v := by
    funext x
    exact (hit x v).trans (by unfold slice; rw [add_comm])
  have hi : Integrable (𝓕 (partialFourier g v)) := by
    obtain ⟨s, hs⟩ := dual_slice hg v
    rw [ht, ← hs]
    exact s.integrable
  rw [← ht]
  exact ((continuous_partial hg v).fourierInv_fourier_eq (integrable_partial hg v) hi).symm

private theorem partial_majorant (hg : RadialPair g) (hit : IteratedFourier g) :
    ∃ C : ℝ, ∀ v ξ : V, ‖partialFourier g v ξ‖ ≤ C * weight v * weight ξ := by
  obtain ⟨A, hA, ha⟩ := integral_slice_majorant (direct_slice hg)
  obtain ⟨B, hB, hb⟩ := integral_slice_majorant (dual_slice hg)
  refine ⟨max A B, fun v ξ => ?_⟩
  rcases le_total (weight ξ) (weight v) with h | h
  · refine (ha ξ v).trans ?_
    rw [sq, ← mul_assoc]
    have := weight_pos ξ
    gcongr
    exact le_max_left _ _
  · rw [partial_eq_inverse hg hit, Real.fourierInv_eq_fourier_neg]
    refine (hb v (-ξ)).trans ?_
    rw [sq, ← mul_assoc]
    have := weight_pos v
    have := weight_pos ξ
    gcongr
    exact le_max_right _ _

/-- Absolute convergence of the section integrals follows from the Schwartz
pair and its iterated transform, with no sign conditions on either profile. -/
theorem summable_sections (hg : RadialPair g) (hit : IteratedFourier g) :
    SummableSections g := by
  obtain ⟨C, h⟩ := partial_majorant hg hit
  refine ⟨integrable_partial hg, ?_⟩
  refine Summable.of_nonneg_of_le
    (fun v => integral_nonneg fun _ => norm_nonneg _) (fun v => ?_)
    ((weight_summable.mul_left C).mul_right (∫ ξ, weight ξ))
  rw [← integral_const_mul]
  exact integral_mono (integrable_partial hg _).norm (weight_integrable.const_mul _) (h _)

end Annular.Vertical
