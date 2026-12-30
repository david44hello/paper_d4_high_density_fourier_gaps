-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CheckerboardWeights.Core
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Section 3: Exact Cost on a Thickened Checkerboard Shell (Theorem 2)

Proves `theorem2_proof` unconditionally from Lean's three standard axioms, including
the exact `s(r) • U` support classification, and the rescaling bridge
`optimizer_iff_rescaled_normalized` used by Section 4.
-/

@[expose] public section
noncomputable section

namespace CheckerboardWeights

open Real MeasureTheory Filter Asymptotics
open scoped InnerProductSpace Matrix Topology ENNReal Classical BigOperators

/-! ## 1. Elementary Trig Bounds & Householder Transitivity on `S³` -/

private lemma cos_ge_one_sub_sq_div_two_s3 (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  wlog hx : 0 ≤ x with h
  · simpa [Real.cos_neg] using h (-x) (by linarith)
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ => (by fun_prop : DifferentiableAt ℝ f t).differentiableWithinAt) ?_
    intro t ht
    have hderiv : HasDerivAt f (-Real.sin t + t) t := by
      have h1 := Real.hasDerivAt_cos t
      have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
        convert ((hasDerivAt_pow 2 t).div_const 2).const_sub 1 using 1; ring
      convert h1.sub h2 using 1; ring
    rw [hderiv.deriv]
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    linarith [Real.sin_le ht0]
  have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, Real.cos_zero, sq, mul_zero, zero_div, sub_zero, sub_self] at h0
  linarith

private lemma sin_ge_sub_cube_div_six_s3 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ => (by fun_prop : DifferentiableAt ℝ f t).differentiableWithinAt) ?_
    intro t _
    have hderiv : HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := by
      have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
        convert (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6) using 1; ring
      exact (Real.hasDerivAt_sin t).sub h2
    rw [hderiv.deriv]
    linarith [cos_ge_one_sub_sq_div_two_s3 t]
  have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, Real.sin_zero] at h0
  linarith

private lemma cos_le_one_sub_sq_add_four_s3 (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  wlog hx : 0 ≤ x with h
  · have h1 := h (-x) (by linarith)
    rw [Real.cos_neg, neg_sq, show (-x) ^ 4 = x ^ 4 by ring] at h1
    exact h1
  let f : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ => (by fun_prop : DifferentiableAt ℝ f t).differentiableWithinAt) ?_
    intro t ht
    have hderiv : HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t := by
        convert (((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
          ((hasDerivAt_pow 4 t).div_const 24) using 1; ring
      convert h1.sub (Real.hasDerivAt_cos t) using 1; ring
    rw [hderiv.deriv]
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    linarith [sin_ge_sub_cube_div_six_s3 ht0]
  have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, Real.cos_zero] at h0
  linarith

private lemma abs_sin_sub_self_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  wlog hx : 0 ≤ x with h
  · have h1 := h (-x) (by linarith)
    rw [Real.sin_neg, abs_neg, show -Real.sin x - -x = -(Real.sin x - x) by ring, abs_neg] at h1
    exact h1
  rw [abs_of_nonneg hx, abs_le]
  constructor
  · linarith [sin_ge_sub_cube_div_six_s3 hx]
  · linarith [Real.sin_le hx, pow_nonneg hx 3]

private lemma sinc_ge_neg_inv_pi {y : ℝ} (hy : 0 < y) : -(1 / Real.pi) ≤ Real.sin y / y := by
  by_cases hpi : y ≤ Real.pi
  · have hsin : 0 ≤ Real.sin y := Real.sin_nonneg_of_mem_Icc ⟨hy.le, hpi⟩
    have hdiv : 0 ≤ Real.sin y / y := div_nonneg hsin hy.le
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    linarith [div_pos one_pos hpi_pos]
  · push Not at hpi
    have h1 : -1 ≤ Real.sin y := Real.neg_one_le_sin y
    have h2 : -(1 / y) ≤ Real.sin y / y := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right h1 hy.le
    have h3 : 1 / y ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi.le
    linarith

/-- Householder orthogonal reflection sending `stdBasis 0` to any unit vector `u` in `E4`. -/
private lemma exists_orth_map_stdBasis {u : E4} (hu : ‖u‖ = 1) :
    ∃ g : E4 ≃ₗᵢ[ℝ] E4, g (stdBasis 0) = u := by
  by_cases heq : u = stdBasis 0
  · exact ⟨LinearIsometryEquiv.refl ℝ E4, by simp [heq]⟩
  · let w : E4 := stdBasis 0 - u
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let f : E4 →ₗ[ℝ] E4 :=
      LinearMap.id - (2 / ‖w‖ ^ 2) • (innerSL ℝ w).toLinearMap.smulRight w
    have hf_apply : ∀ x : E4, f x = x - (2 / ‖w‖ ^ 2 * ⟪w, x⟫_ℝ) • w := by
      intro x
      simp [f, mul_smul]
    have hf_invol : ∀ x : E4, f (f x) = x := by
      intro x
      rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hne : ‖w‖ ^ 2 ≠ 0 := hw_pos.ne'
      have hcoeff : 2 / ‖w‖ ^ 2 * (⟪w, x⟫_ℝ - 2 / ‖w‖ ^ 2 * ⟪w, x⟫_ℝ * ‖w‖ ^ 2) =
          -(2 / ‖w‖ ^ 2 * ⟪w, x⟫_ℝ) := by field_simp; ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hf_norm : ∀ x : E4, ‖f x‖ = ‖x‖ := by
      intro x
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hf_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, real_inner_comm x w]
        have hne : ‖w‖ ^ 2 ≠ 0 := hw_pos.ne'
        field_simp; ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    let g : E4 ≃ₗᵢ[ℝ] E4 :=
      { toLinearEquiv := LinearEquiv.ofInvolutive f hf_invol
        norm_map' := hf_norm }
    refine ⟨g, ?_⟩
    change f (stdBasis 0) = u
    rw [hf_apply]
    have hin : 2 * ⟪w, stdBasis 0⟫_ℝ = ‖w‖ ^ 2 := by
      have hwsq : ‖w‖ ^ 2 = ‖stdBasis 0‖ ^ 2 - 2 * ⟪stdBasis 0, u⟫_ℝ + ‖u‖ ^ 2 := by
        simpa [w] using norm_sub_sq_real (stdBasis 0) u
      rw [norm_stdBasis, hu] at hwsq
      have h1 : ⟪w, stdBasis 0⟫_ℝ = 1 - ⟪stdBasis 0, u⟫_ℝ := by
        simp only [w, inner_sub_left, real_inner_self_eq_norm_sq, norm_stdBasis, one_pow]
        rw [real_inner_comm u (stdBasis 0)]
      linarith
    have hcoeff : 2 / ‖w‖ ^ 2 * ⟪w, stdBasis 0⟫_ℝ = 1 := by
      have hne : ‖w‖ ^ 2 ≠ 0 := hw_pos.ne'
      field_simp; linarith
    rw [hcoeff, one_smul]
    simp [w]

/-! ## 2. Probability Measures, `O(4)`-Invariance, `coordSecondMoment`, and 1D Marginals -/

private lemma vol_closedBall_E4_pos : 0 < volume (Metric.closedBall (0 : E4) 1) :=
  (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
    (measure_mono Metric.ball_subset_closedBall)

private lemma vol_closedBall_E4_lt_top : volume (Metric.closedBall (0 : E4) 1) < ⊤ :=
  measure_closedBall_lt_top

private lemma vol_closedBall_E4_ne_zero : volume (Metric.closedBall (0 : E4) 1) ≠ 0 :=
  vol_closedBall_E4_pos.ne'

private lemma vol_closedBall_E4_ne_top : volume (Metric.closedBall (0 : E4) 1) ≠ ⊤ :=
  vol_closedBall_E4_lt_top.ne

private lemma isProbabilityMeasure_unitBallProb : IsProbabilityMeasure unitBallProb := by
  constructor
  simp only [unitBallProb, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel vol_closedBall_E4_ne_zero vol_closedBall_E4_ne_top

private lemma unitBallProb_compl_closedBall :
    unitBallProb (Metric.closedBall (0 : E4) 1)ᶜ = 0 := by
  simp only [unitBallProb, smul_apply, Measure.restrict_apply measurableSet_closedBall.compl,
    Set.compl_inter_self, measure_empty, smul_eq_mul, mul_zero]

private lemma unitBallProb_singleton_zero : unitBallProb ({0} : Set E4) = 0 := by
  rw [unitBallProb, smul_apply, Measure.restrict_apply (measurableSet_singleton 0), smul_eq_mul]
  have h0 : volume ({0} : Set E4) = 0 := measure_singleton 0
  have hle : volume (({0} : Set E4) ∩ Metric.closedBall (0 : E4) 1) ≤ volume ({0} : Set E4) :=
    measure_mono Set.inter_subset_left
  rw [nonpos_iff_eq_zero.mp (hle.trans_eq h0), mul_zero]

private lemma measurable_radialProj : Measurable (fun x : E4 => ‖x‖⁻¹ • x) :=
  (continuous_norm.measurable.inv).smul measurable_id

private lemma isProbabilityMeasure_unitSphereProb : IsProbabilityMeasure unitSphereProb := by
  have := isProbabilityMeasure_unitBallProb
  constructor
  rw [unitSphereProb, Measure.map_apply measurable_radialProj MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma ae_norm_le_one_ball : ∀ᵐ z ∂unitBallProb, ‖z‖ ≤ 1 ∧ z ≠ 0 := by
  have h1 : ∀ᵐ z ∂unitBallProb, z ∈ Metric.closedBall (0 : E4) 1 := by
    rw [ae_iff]
    exact unitBallProb_compl_closedBall
  have h2 : ∀ᵐ z ∂unitBallProb, z ≠ 0 := by
    rw [ae_iff]
    simpa using unitBallProb_singleton_zero
  filter_upwards [h1, h2] with z hz1 hz2
  exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz1, hz2⟩

private lemma ae_norm_eq_one_sphere : ∀ᵐ z ∂unitSphereProb, ‖z‖ = 1 := by
  have := isProbabilityMeasure_unitBallProb
  have hmeas : MeasurableSet {z : E4 | ‖z‖ = 1} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  rw [ae_iff]
  change unitSphereProb {z : E4 | ‖z‖ = 1}ᶜ = 0
  rw [unitSphereProb, Measure.map_apply measurable_radialProj hmeas.compl]
  refine measure_mono_null ?_ (ae_iff.mp ae_norm_le_one_ball)
  intro x hx
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_setOf_eq, not_and, not_not] at hx ⊢
  intro _
  by_contra hne
  apply hx
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hne),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

private lemma measurePreserving_unitBallProb (g : E4 ≃ₗᵢ[ℝ] E4) :
    MeasurePreserving g unitBallProb unitBallProb := by
  have hvol : MeasurePreserving g volume volume := g.measurePreserving
  refine ⟨g.continuous.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply g.continuous.measurable hS]
  simp only [unitBallProb, Measure.smul_apply, Measure.restrict_apply hS,
    Measure.restrict_apply (g.continuous.measurable hS), smul_eq_mul]
  congr 1
  have hpre : g ⁻¹' (S ∩ Metric.closedBall (0 : E4) 1) =
      g ⁻¹' S ∩ Metric.closedBall (0 : E4) 1 := by
    ext x
    simp [Metric.mem_closedBall, dist_zero_right, g.norm_map]
  rw [← hpre, hvol.measure_preimage (hS.inter measurableSet_closedBall).nullMeasurableSet]

private lemma measurePreserving_unitSphereProb (g : E4 ≃ₗᵢ[ℝ] E4) :
    MeasurePreserving g unitSphereProb unitSphereProb := by
  refine ⟨g.continuous.measurable, ?_⟩
  rw [unitSphereProb, Measure.map_map g.continuous.measurable measurable_radialProj]
  have hcomm : (⇑g ∘ fun x : E4 => ‖x‖⁻¹ • x) = (fun x : E4 => ‖x‖⁻¹ • x) ∘ ⇑g := by
    ext x
    simp only [Function.comp_apply, map_smul, g.norm_map]
  rw [hcomm, ← Measure.map_map measurable_radialProj g.continuous.measurable,
    (measurePreserving_unitBallProb g).map_eq]

private lemma lawZ_props {lawZ : Measure E4}
    (hlaw : lawZ = unitBallProb ∨ lawZ = unitSphereProb) :
    IsProbabilityMeasure lawZ ∧
    (∀ g : E4 ≃ₗᵢ[ℝ] E4, MeasurePreserving g lawZ lawZ) ∧
    (∀ᵐ z ∂lawZ, ‖z‖ ≤ 1) := by
  rcases hlaw with rfl | rfl
  · refine ⟨isProbabilityMeasure_unitBallProb, measurePreserving_unitBallProb, ?_⟩
    filter_upwards [ae_norm_le_one_ball] with z hz using hz.1
  · refine ⟨isProbabilityMeasure_unitSphereProb, measurePreserving_unitSphereProb, ?_⟩
    filter_upwards [ae_norm_eq_one_sphere] with z hz using hz.le

private lemma fourierCos_lawZ_eq_radialB {lawZ : Measure E4}
    (hlaw : lawZ = unitBallProb ∨ lawZ = unitSphereProb) (x : E4) :
    fourierCos lawZ x = radialB lawZ ‖x‖ := by
  obtain ⟨hprob, hmp, _⟩ := lawZ_props hlaw
  by_cases hx : x = 0
  · subst hx; simp [fourierCos, radialB]
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : E4 := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_pos,
        inv_mul_cancel₀ hnorm_pos.ne']
    obtain ⟨g, hgu⟩ := exists_orth_map_stdBasis hu
    have hgx : g (‖x‖ • stdBasis 0) = x := by
      rw [map_smul, hgu]
      simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    have hcomp : (∫ z : E4, Real.cos (2 * Real.pi * ⟪x, g z⟫_ℝ) ∂lawZ) =
        ∫ z : E4, Real.cos (2 * Real.pi * ⟪x, z⟫_ℝ) ∂lawZ := by
      have h := integral_map g.continuous.measurable.aemeasurable
        (f := fun z : E4 => Real.cos (2 * Real.pi * ⟪x, z⟫_ℝ))
        (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable
        (μ := lawZ)
      rw [(hmp g).map_eq] at h
      exact h.symm
    rw [fourierCos, radialB, ← hcomp]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    have hin : ⟪x, g z⟫_ℝ = ‖x‖ * z 0 := by
      calc ⟪x, g z⟫_ℝ = ⟪g (‖x‖ • stdBasis 0), g z⟫_ℝ := by rw [hgx]
        _ = ⟪‖x‖ • stdBasis 0, z⟫_ℝ := g.inner_map_map _ _
        _ = ‖x‖ * ⟪stdBasis 0, z⟫_ℝ := real_inner_smul_left _ _ _
        _ = ‖x‖ * z 0 := by rw [real_inner_comm, inner_stdBasis]
    rw [hin]; ring_nf

private lemma four_mul_coordSecondMoment {lawZ : Measure E4}
    (hlaw : lawZ = unitBallProb ∨ lawZ = unitSphereProb) :
    4 * coordSecondMoment lawZ = ∫ z : E4, ‖z‖ ^ 2 ∂lawZ := by
  obtain ⟨hprob, hmp, hae⟩ := lawZ_props hlaw
  have hcoord : ∀ i : Fin 4, ∫ z : E4, (z i) ^ 2 ∂lawZ = coordSecondMoment lawZ := by
    intro i
    let g : E4 ≃ₗᵢ[ℝ] E4 := signedPerm (Equiv.swap 0 i) (fun _ => true)
    have hcomp : (∫ z : E4, (g z i) ^ 2 ∂lawZ) = ∫ z : E4, (z i) ^ 2 ∂lawZ := by
      have h := integral_map g.continuous.measurable.aemeasurable
        ((continuous_apply i |>.comp (PiLp.continuous_ofLp 2 _)).pow 2).aestronglyMeasurable
        (μ := lawZ)
      rw [(hmp g).map_eq] at h
      exact h.symm
    rw [coordSecondMoment, ← hcomp]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    have : (g z) i = z 0 := by
      change boolSign true * z (Equiv.swap 0 i i) = z 0
      simp [boolSign]
    rw [this]
  have hint : ∀ i : Fin 4, Integrable (fun z : E4 => (z i) ^ 2) lawZ := by
    intro i
    refine Integrable.of_bound (continuous_apply i |>.pow 2 |>.comp (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable 1 ?_
    filter_upwards [hae] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hi : |z i| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    have hi1 : |z i| ≤ 1 := hi.trans hz
    nlinarith [abs_nonneg (z i), sq_abs (z i)]
  have hsum : (∫ z : E4, ‖z‖ ^ 2 ∂lawZ) =
      (∫ z : E4, (z 0) ^ 2 ∂lawZ) + (∫ z : E4, (z 1) ^ 2 ∂lawZ) +
        (∫ z : E4, (z 2) ^ 2 ∂lawZ) + (∫ z : E4, (z 3) ^ 2 ∂lawZ) := by
    have heq : (fun z : E4 => ‖z‖ ^ 2) = fun z => ((z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2) + (z 3) ^ 2 := by
      ext z; rw [norm_sq_E4, Fin.sum_univ_four]
    rw [heq]
    have h01 : Integrable (fun z : E4 => (z 0) ^ 2 + (z 1) ^ 2) lawZ := (hint 0).add (hint 1)
    have h012 : Integrable (fun z : E4 => (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2) lawZ := h01.add (hint 2)
    rw [integral_add h012 (hint 3), integral_add h01 (hint 2), integral_add (hint 0) (hint 1)]
  rw [hsum, hcoord 0, hcoord 1, hcoord 2, hcoord 3]; ring

private lemma coordSecondMoment_unitSphereProb : coordSecondMoment unitSphereProb = 1 / 4 := by
  haveI := isProbabilityMeasure_unitSphereProb
  have h4 := four_mul_coordSecondMoment (Or.inr rfl)
  have hint1 : (∫ z : E4, ‖z‖ ^ 2 ∂unitSphereProb) = 1 := by
    have : (∫ z : E4, ‖z‖ ^ 2 ∂unitSphereProb) = ∫ _z : E4, (1 : ℝ) ∂unitSphereProb := by
      refine integral_congr_ae ?_
      filter_upwards [ae_norm_eq_one_sphere] with z hz
      rw [hz, one_pow]
    rw [this]; simp
  linarith

private lemma unitBallProb_closedBall_radius {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    unitBallProb (Metric.closedBall (0 : E4) r) = ENNReal.ofReal (r ^ 4) := by
  have hsub : Metric.closedBall (0 : E4) r ⊆ Metric.closedBall (0 : E4) 1 :=
    Metric.closedBall_subset_closedBall hr1
  simp only [unitBallProb, Measure.smul_apply, Measure.restrict_apply measurableSet_closedBall,
    Set.inter_eq_left.mpr hsub, smul_eq_mul]
  rw [Measure.addHaar_closedBall volume (0 : E4) hr0, ← Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : E4) 1]
  have hdim : Module.finrank ℝ E4 = 4 := by simp [E4]
  rw [hdim, ENNReal.ofReal_pow hr0, mul_left_comm,
    ENNReal.inv_mul_cancel vol_closedBall_E4_ne_zero vol_closedBall_E4_ne_top, mul_one]

private lemma coordSecondMoment_unitBallProb : coordSecondMoment unitBallProb = 1 / 6 := by
  have := isProbabilityMeasure_unitBallProb
  have h4 := four_mul_coordSecondMoment (Or.inl rfl)
  have h1sub : ∫ z : E4, (1 - ‖z‖ ^ 2) ∂unitBallProb = 1 / 3 := by
    have hnn : 0 ≤ᵐ[unitBallProb] fun z : E4 => 1 - ‖z‖ ^ 2 := by
      filter_upwards [ae_norm_le_one_ball] with z hz
      change (0 : ℝ) ≤ 1 - ‖z‖ ^ 2
      nlinarith [norm_nonneg z, hz.1]
    have hlint : ∫⁻ z : E4, ENNReal.ofReal (1 - ‖z‖ ^ 2) ∂unitBallProb = ENNReal.ofReal (1 / 3) := by
      have hlayer : ∀ z : E4, ‖z‖ ≤ 1 →
          ENNReal.ofReal (1 - ‖z‖ ^ 2) =
            ∫⁻ t in Set.Ioc (0 : ℝ) 1, (Set.Ici (‖z‖ ^ 2)).indicator (fun _ => (1 : ℝ≥0∞)) t := by
        intro z hz
        rw [lintegral_indicator measurableSet_Ici]
        simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
          Set.univ_inter]
        rw [Measure.restrict_apply measurableSet_Ici]
        have hinter : Set.Ici (‖z‖ ^ 2) ∩ Set.Ioc (0 : ℝ) 1 =
            if ‖z‖ = 0 then Set.Ioc (0 : ℝ) 1 else Set.Icc (‖z‖ ^ 2) 1 := by
          by_cases hz0 : ‖z‖ = 0
          · simp only [hz0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ↓reduceIte]
            ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, and_iff_right_iff_imp]
            exact fun h => h.1.le
          · simp only [hz0, ↓reduceIte]
            ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
            have hp : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0))
            constructor
            · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_lt_of_le hp h1, h2⟩
        rw [hinter]
        split_ifs with hz0
        · rw [Real.volume_Ioc, sub_zero, hz0]; simp
        · rw [Real.volume_Icc]
      have hcongr : ∫⁻ z : E4, ENNReal.ofReal (1 - ‖z‖ ^ 2) ∂unitBallProb =
          ∫⁻ z : E4, (∫⁻ t in Set.Ioc (0 : ℝ) 1,
            ({p : E4 × ℝ | ‖p.1‖ ^ 2 ≤ p.2}.indicator (fun _ => (1 : ℝ≥0∞)) (z, t))) ∂unitBallProb := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_norm_le_one_ball] with z hz
        rw [hlayer z hz.1]
        congr 1
      rw [hcongr]
      have hmeas_set : MeasurableSet {p : E4 × ℝ | ‖p.1‖ ^ 2 ≤ p.2} :=
        measurableSet_le ((continuous_norm.pow 2).comp continuous_fst).measurable continuous_snd.measurable
      have hmeas_fn : Measurable (fun p : E4 × ℝ =>
          ({p : E4 × ℝ | ‖p.1‖ ^ 2 ≤ p.2}.indicator (fun _ => (1 : ℝ≥0∞)) p)) :=
        measurable_const.indicator hmeas_set
      rw [lintegral_lintegral_swap (μ := unitBallProb) (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))
        (f := fun z t => ({p : E4 × ℝ | ‖p.1‖ ^ 2 ≤ p.2}.indicator (fun _ => (1 : ℝ≥0∞)) (z, t)))
        hmeas_fn.aemeasurable]
      have hinner : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          (∫⁻ z : E4, ({p : E4 × ℝ | ‖p.1‖ ^ 2 ≤ p.2}.indicator (fun _ => (1 : ℝ≥0∞)) (z, t)) ∂unitBallProb) =
            ENNReal.ofReal (t ^ 2) := by
        intro t ht
        have hset : {z : E4 | ‖z‖ ^ 2 ≤ t} = Metric.closedBall (0 : E4) (Real.sqrt t) := by
          ext z
          simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
          constructor
          · intro h; exact (Real.le_sqrt (norm_nonneg z) ht.1.le).mpr h
          · intro h
            have h1 := mul_le_mul h h (norm_nonneg z) (Real.sqrt_nonneg t)
            rw [← sq, Real.mul_self_sqrt ht.1.le] at h1
            exact h1
        have heq_ind : (fun z : E4 => ({p : E4 × ℝ | ‖p.1‖ ^ 2 ≤ p.2}.indicator (fun _ => (1 : ℝ≥0∞)) (z, t))) =
            Set.indicator (Metric.closedBall (0 : E4) (Real.sqrt t)) (fun _ => (1 : ℝ≥0∞)) := by
          ext z; rw [← hset]; simp [Set.indicator]
        rw [heq_ind, lintegral_indicator measurableSet_closedBall]
        simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        have hrt1 : Real.sqrt t ≤ 1 := by
          calc Real.sqrt t ≤ Real.sqrt 1 := Real.sqrt_le_sqrt ht.2
            _ = 1 := Real.sqrt_one
        rw [unitBallProb_closedBall_radius (Real.sqrt_nonneg t) hrt1]
        have hpow4 : (Real.sqrt t) ^ 4 = t ^ 2 := by
          have : (Real.sqrt t) ^ 4 = ((Real.sqrt t) ^ 2) ^ 2 := by ring
          rw [this, Real.sq_sqrt ht.1.le]
        rw [hpow4]
      rw [setLIntegral_congr_fun measurableSet_Ioc hinner]
      have hint_t2 : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by
        have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
          intro t _
          convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((continuous_pow 2).intervalIntegrable 0 1)]
        norm_num
      rw [← ofReal_integral_eq_lintegral_ofReal ((continuous_pow 2).integrableOn_Ioc)
        (ae_of_all _ fun t => sq_nonneg t),
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), hint_t2]
    have hcont : Continuous (fun z : E4 => 1 - ‖z‖ ^ 2) := continuous_const.sub (continuous_norm.pow 2)
    rw [integral_eq_lintegral_of_nonneg_ae hnn hcont.aestronglyMeasurable, hlint,
      ENNReal.toReal_ofReal (by norm_num)]
  have hint_norm : Integrable (fun z : E4 => ‖z‖ ^ 2) unitBallProb := by
    refine Integrable.of_bound (continuous_norm.pow 2).aestronglyMeasurable 1 ?_
    filter_upwards [ae_norm_le_one_ball] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg z, hz.1]
  have hdiff : ∫ z : E4, (1 - ‖z‖ ^ 2) ∂unitBallProb = 1 - ∫ z : E4, ‖z‖ ^ 2 ∂unitBallProb := by
    rw [integral_sub (integrable_const 1) hint_norm]; simp
  linarith

/-! ## 3. 1D Marginal Densities of `unitBallProb` and `unitSphereProb`, and Global `radialB` Bounds -/

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Measure-preserving splitting `E4 ≃ ℝ × E3` sending `x ↦ (x 0, (x 1, x 2, x 3))`. -/
private def e4SplitEquiv : E4 ≃ᵐ ℝ × E3 :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans <|
      (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

private lemma e4SplitEquiv_apply (x : E4) :
    e4SplitEquiv x = (x 0, WithLp.toLp 2 (fun i : Fin 3 => x i.succ)) := by
  rfl

private lemma e4SplitEquiv_norm_sq (x : E4) :
    ‖x‖ ^ 2 = (e4SplitEquiv x).1 ^ 2 + ‖(e4SplitEquiv x).2‖ ^ 2 := by
  rw [norm_sq_E4, Fin.sum_univ_four]
  have h3 : ‖(e4SplitEquiv x).2‖ ^ 2 = ∑ i : Fin 3, ((e4SplitEquiv x).2 i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs]
  rw [h3, Fin.sum_univ_three]
  simp only [e4SplitEquiv_apply, WithLp.ofLp_toLp, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have h2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  rw [h2]; ring

private lemma volume_preserving_e4Split :
    MeasurePreserving e4SplitEquiv volume (volume.prod volume) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 4)).symm
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)
      volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have h3 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 3))
  exact (h3.comp h2).comp h1

private lemma vol_closedBall_E3_pos : 0 < volume (Metric.closedBall (0 : E3) 1) :=
  (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
    (measure_mono Metric.ball_subset_closedBall)

private lemma vol_closedBall_E3_lt_top : volume (Metric.closedBall (0 : E3) 1) < ⊤ :=
  measure_closedBall_lt_top

/-- Constant `V₃ / V₄ > 0` for the 1D marginal density of `unitBallProb`. -/
private def cBall : ℝ :=
  (volume (Metric.closedBall (0 : E3) 1)).toReal / (volume (Metric.closedBall (0 : E4) 1)).toReal

private lemma cBall_pos : 0 < cBall := by
  unfold cBall
  exact div_pos (ENNReal.toReal_pos vol_closedBall_E3_pos.ne' vol_closedBall_E3_lt_top.ne)
    (ENNReal.toReal_pos vol_closedBall_E4_ne_zero vol_closedBall_E4_ne_top)

private def pBall (u : ℝ) : ℝ :=
  if |u| ≤ 1 then cBall * (1 - u ^ 2) ^ (3 / 2 : ℝ) else 0

private def pSphere (u : ℝ) : ℝ :=
  if |u| ≤ 1 then (3 / 4 : ℝ) * cBall * Real.sqrt (1 - u ^ 2) else 0

private lemma vol_slice_E3 {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : E3) R) =
      ENNReal.ofReal (R ^ 3) * volume (Metric.closedBall (0 : E3) 1) := by
  rw [Measure.addHaar_closedBall volume (0 : E3) hR, ← Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : E3) 1]
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  rw [hdim, ENNReal.ofReal_pow hR]

private lemma unitBallProb_map_coord0 :
    unitBallProb.map (fun z : E4 => z 0) =
      volume.withDensity (fun u => ENNReal.ofReal (pBall u)) := by
  have hm0 : Measurable (fun z : E4 => z 0) :=
    (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)).measurable
  ext S hS
  rw [Measure.map_apply hm0 hS, withDensity_apply _ hS]
  simp only [unitBallProb, smul_apply, Measure.restrict_apply (hm0 hS), smul_eq_mul]
  let A : Set (ℝ × E3) := {p | p.1 ∈ S ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1}
  have hA_meas : MeasurableSet A :=
    (hS.preimage measurable_fst).inter
      (measurableSet_le (((continuous_fst.pow 2).add (continuous_norm.comp continuous_snd |>.pow 2))).measurable
        measurable_const)
  have hpre : ((fun z : E4 => z 0) ⁻¹' S) ∩ Metric.closedBall (0 : E4) 1 = e4SplitEquiv ⁻¹' A := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, A,
      Set.mem_setOf_eq]
    have hns : ‖x‖ ≤ 1 ↔ ‖x‖ ^ 2 ≤ 1 := by
      constructor
      · intro h; nlinarith [norm_nonneg x]
      · intro h; nlinarith [norm_nonneg x]
    rw [hns, e4SplitEquiv_norm_sq x]
    rfl
  rw [hpre, volume_preserving_e4Split.measure_preimage hA_meas.nullMeasurableSet,
    Measure.prod_apply hA_meas]
  have hslice : ∀ u : ℝ,
      volume (Prod.mk u ⁻¹' A) =
        if u ∈ S then
          if |u| ≤ 1 then ENNReal.ofReal ((1 - u ^ 2) ^ (3 / 2 : ℝ)) * volume (Metric.closedBall (0 : E3) 1)
          else 0
        else 0 := by
    intro u
    by_cases huS : u ∈ S
    · simp only [huS, ↓reduceIte]
      by_cases hu1 : |u| ≤ 1
      · simp only [hu1, ↓reduceIte]
        have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
        have hset : Prod.mk u ⁻¹' A = Metric.closedBall (0 : E3) (Real.sqrt (1 - u ^ 2)) := by
          ext y
          simp only [Set.mem_preimage, A, Set.mem_setOf_eq, huS, true_and, Metric.mem_closedBall,
            dist_zero_right]
          constructor
          · intro h; exact (Real.le_sqrt (norm_nonneg y) h1u).mpr (by linarith)
          · intro h
            have hsq := mul_le_mul h h (norm_nonneg y) (Real.sqrt_nonneg _)
            rw [← sq, Real.mul_self_sqrt h1u] at hsq
            linarith
        rw [hset, vol_slice_E3 (Real.sqrt_nonneg _)]
        have hr3 : (Real.sqrt (1 - u ^ 2)) ^ 3 = (1 - u ^ 2) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1u]
          norm_num
        rw [hr3]
      · simp only [hu1, ↓reduceIte]
        have hempty : Prod.mk u ⁻¹' A = ∅ := by
          ext y
          simp only [Set.mem_preimage, A, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _
          push Not
          have hu2 : 1 < u ^ 2 := by
            have : 1 < |u| := not_le.mp hu1
            nlinarith [sq_abs u, abs_nonneg u]
          linarith [sq_nonneg ‖y‖]
        rw [hempty, measure_empty]
    · simp only [huS, ↓reduceIte]
      have hempty : Prod.mk u ⁻¹' A = ∅ := by
        ext y; simp [A, huS]
      rw [hempty, measure_empty]
  simp_rw [hslice]
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr vol_closedBall_E4_ne_zero)]
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun u => ?_
  by_cases huS : u ∈ S
  · simp only [huS, ↓reduceIte, Set.indicator_of_mem]
    by_cases hu1 : |u| ≤ 1
    · simp only [hu1, ↓reduceIte, pBall]
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
      have hrp : 0 ≤ (1 - u ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_nonneg h1u _
      have hv3 : volume (Metric.closedBall (0 : E3) 1) =
          ENNReal.ofReal (volume (Metric.closedBall (0 : E3) 1)).toReal :=
        (ENNReal.ofReal_toReal vol_closedBall_E3_lt_top.ne).symm
      have hv4 : (volume (Metric.closedBall (0 : E4) 1))⁻¹ =
          ENNReal.ofReal ((volume (Metric.closedBall (0 : E4) 1)).toReal)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos vol_closedBall_E4_ne_zero vol_closedBall_E4_ne_top),
          ENNReal.ofReal_toReal vol_closedBall_E4_ne_top]
      rw [hv3, hv4, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; unfold cBall; ring
    · simp only [hu1, ↓reduceIte, pBall, mul_zero, ENNReal.ofReal_zero]
  · simp only [huS, ↓reduceIte, mul_zero]
    exact (Set.indicator_of_notMem huS _).symm

private lemma unitSphereProb_Ioi_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    unitSphereProb.map (fun z : E4 => z 0) (Set.Ioi t) =
      ENNReal.ofReal (∫ u in t..1, pSphere u) := by
  have hm0 : Measurable (fun z : E4 => z 0) :=
    (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)).measurable
  rw [Measure.map_apply hm0 measurableSet_Ioi, unitSphereProb,
    Measure.map_apply measurable_radialProj (hm0 measurableSet_Ioi)]
  simp only [unitBallProb, Measure.smul_apply,
    Measure.restrict_apply (measurable_radialProj (hm0 measurableSet_Ioi)), smul_eq_mul]
  let a : ℝ := Real.sqrt (1 - t ^ 2) / t
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have ha_pos : 0 < a := div_pos (Real.sqrt_pos.mpr h1t) ht0
  let A : Set (ℝ × E3) :=
    {p | 0 < p.1 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1 ∧ ‖p.2‖ < a * p.1}
  have hA_meas : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_fst).inter <|
      (measurableSet_le ((continuous_fst.pow 2).add (continuous_norm.comp continuous_snd |>.pow 2)).measurable
        measurable_const).inter
      (measurableSet_lt (continuous_norm.comp continuous_snd).measurable (measurable_const.mul measurable_fst))
  have hpre : (fun x : E4 => ‖x‖⁻¹ • x) ⁻¹' ((fun z : E4 => z 0) ⁻¹' Set.Ioi t) ∩
      Metric.closedBall (0 : E4) 1 = e4SplitEquiv ⁻¹' A := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Metric.mem_closedBall,
      dist_zero_right, A, Set.mem_setOf_eq]
    have hx_coord : (‖x‖⁻¹ • x) 0 = ‖x‖⁻¹ * x 0 := rfl
    rw [hx_coord]
    have hns : ‖x‖ ≤ 1 ↔ ‖x‖ ^ 2 ≤ 1 := ⟨fun h => by nlinarith [norm_nonneg x], fun h => by nlinarith [norm_nonneg x]⟩
    rw [hns, e4SplitEquiv_norm_sq x]
    change (t < ‖x‖⁻¹ * (e4SplitEquiv x).1 ∧ (e4SplitEquiv x).1 ^ 2 + ‖(e4SplitEquiv x).2‖ ^ 2 ≤ 1) ↔
      (0 < (e4SplitEquiv x).1 ∧ (e4SplitEquiv x).1 ^ 2 + ‖(e4SplitEquiv x).2‖ ^ 2 ≤ 1 ∧
        ‖(e4SplitEquiv x).2‖ < a * (e4SplitEquiv x).1)
    set u := (e4SplitEquiv x).1
    set y := (e4SplitEquiv x).2
    have hnorm_eq : ‖x‖ ^ 2 = u ^ 2 + ‖y‖ ^ 2 := e4SplitEquiv_norm_sq x
    constructor
    · rintro ⟨ht_lt, hball⟩
      have hx_ne : ‖x‖ ≠ 0 := by
        intro h0; rw [h0, inv_zero, zero_mul] at ht_lt; linarith
      have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx_ne)
      have hu_gt : t * ‖x‖ < u := by
        have := mul_lt_mul_of_pos_left ht_lt hx_pos
        rw [← mul_assoc, mul_inv_cancel₀ hx_ne, one_mul] at this
        linarith
      have hu_pos : 0 < u := lt_trans (mul_pos ht0 hx_pos) hu_gt
      refine ⟨hu_pos, hball, ?_⟩
      have hsq : t ^ 2 * (u ^ 2 + ‖y‖ ^ 2) < u ^ 2 := by
        rw [← hnorm_eq]
        have : (t * ‖x‖) ^ 2 < u ^ 2 := by nlinarith [mul_pos ht0 hx_pos]
        linarith [show (t * ‖x‖) ^ 2 = t ^ 2 * ‖x‖ ^ 2 by ring]
      have hy_sq : ‖y‖ ^ 2 < (a * u) ^ 2 := by
        have ha2 : a ^ 2 = (1 - t ^ 2) / t ^ 2 := by
          simp only [a, div_pow, Real.sq_sqrt h1t.le]
        rw [mul_pow, ha2]
        have h1 : ‖y‖ ^ 2 * t ^ 2 < (1 - t ^ 2) * u ^ 2 := by linarith
        have hdiv : ‖y‖ ^ 2 < (1 - t ^ 2) * u ^ 2 / t ^ 2 := (lt_div_iff₀ (sq_pos_of_pos ht0)).mpr h1
        linarith [show (1 - t ^ 2) / t ^ 2 * u ^ 2 = (1 - t ^ 2) * u ^ 2 / t ^ 2 by ring]
      nlinarith [norm_nonneg y, mul_pos ha_pos hu_pos]
    · rintro ⟨hu_pos, hball, hy_lt⟩
      have hx_pos : 0 < ‖x‖ := by
        have : 0 < ‖x‖ ^ 2 := by rw [hnorm_eq]; nlinarith [sq_nonneg ‖y‖]
        nlinarith [norm_nonneg x]
      refine ⟨?_, hball⟩
      have ha2 : a ^ 2 = (1 - t ^ 2) / t ^ 2 := by
        simp only [a, div_pow, Real.sq_sqrt h1t.le]
      have hy_sq : ‖y‖ ^ 2 < (1 - t ^ 2) / t ^ 2 * u ^ 2 := by
        rw [← ha2, ← mul_pow]
        nlinarith [norm_nonneg y, mul_pos ha_pos hu_pos]
      have ht_sq : t ^ 2 * ‖x‖ ^ 2 < u ^ 2 := by
        rw [hnorm_eq]
        have hmul := mul_lt_mul_of_pos_left hy_sq (sq_pos_of_pos ht0)
        have hsimp : t ^ 2 * ((1 - t ^ 2) / t ^ 2 * u ^ 2) = (1 - t ^ 2) * u ^ 2 := by
          field_simp [ht0.ne']
        linarith
      have htu : t * ‖x‖ < u := by nlinarith [mul_pos ht0 hx_pos, hu_pos]
      have := mul_lt_mul_of_pos_left htu (inv_pos.mpr hx_pos)
      rw [mul_comm t ‖x‖, ← mul_assoc, inv_mul_cancel₀ hx_pos.ne', one_mul] at this
      exact this
  rw [hpre, volume_preserving_e4Split.measure_preimage hA_meas.nullMeasurableSet,
    Measure.prod_apply hA_meas]
  have hslice : ∀ u : ℝ,
      volume (Prod.mk u ⁻¹' A) =
        if u ∈ Set.Ioc 0 1 then
          if u ≤ t then ENNReal.ofReal ((a * u) ^ 3) * volume (Metric.closedBall (0 : E3) 1)
          else ENNReal.ofReal ((1 - u ^ 2) ^ (3 / 2 : ℝ)) * volume (Metric.closedBall (0 : E3) 1)
        else 0 := by
    intro u
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) 1
    · simp only [hu, ↓reduceIte]
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      by_cases hut : u ≤ t
      · simp only [hut, ↓reduceIte]
        have hset : Prod.mk u ⁻¹' A = Metric.ball (0 : E3) (a * u) := by
          ext y
          simp only [Set.mem_preimage, A, Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
          constructor
          · rintro ⟨_, _, hy⟩; exact hy
          · intro hy
            refine ⟨hu.1, ?_, hy⟩
            have ha2 : a ^ 2 = (1 - t ^ 2) / t ^ 2 := by
              simp only [a, div_pow, Real.sq_sqrt h1t.le]
            have hysq : ‖y‖ ^ 2 < (a * u) ^ 2 := by
              nlinarith [norm_nonneg y, mul_pos ha_pos hu.1]
            have hsum : u ^ 2 + (a * u) ^ 2 = u ^ 2 / t ^ 2 := by
              rw [mul_pow, ha2]; field_simp [ht0.ne']; ring
            have hu_t : u ^ 2 / t ^ 2 ≤ 1 := by
              rw [div_le_one (sq_pos_of_pos ht0)]; nlinarith [hu.1]
            linarith
        rw [hset, ← Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : E3),
          vol_slice_E3 (mul_nonneg ha_pos.le hu.1.le)]
      · simp only [hut, ↓reduceIte]
        push Not at hut
        have hset : Prod.mk u ⁻¹' A = Metric.closedBall (0 : E3) (Real.sqrt (1 - u ^ 2)) := by
          ext y
          simp only [Set.mem_preimage, A, Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
          constructor
          · rintro ⟨_, hball, _⟩
            exact (Real.le_sqrt (norm_nonneg y) h1u).mpr (by linarith)
          · intro hy
            have hysq : ‖y‖ ^ 2 ≤ 1 - u ^ 2 := by
              have h1 := mul_le_mul hy hy (norm_nonneg y) (Real.sqrt_nonneg _)
              rw [← sq, Real.mul_self_sqrt h1u] at h1; exact h1
            refine ⟨hu.1, by linarith, ?_⟩
            have ha2 : a ^ 2 = (1 - t ^ 2) / t ^ 2 := by
              simp only [a, div_pow, Real.sq_sqrt h1t.le]
            have hlt : 1 - u ^ 2 < (a * u) ^ 2 := by
              rw [mul_pow, ha2]
              have h1 : t ^ 2 < u ^ 2 := by nlinarith [ht0]
              have h2 : (1 - u ^ 2) * t ^ 2 < (1 - t ^ 2) * u ^ 2 := by linarith
              have hdiv := (lt_div_iff₀ (sq_pos_of_pos ht0)).mpr h2
              linarith [show (1 - t ^ 2) / t ^ 2 * u ^ 2 = (1 - t ^ 2) * u ^ 2 / t ^ 2 by ring]
            nlinarith [norm_nonneg y, mul_pos ha_pos hu.1]
        rw [hset, vol_slice_E3 (Real.sqrt_nonneg _)]
        have hr3 : (Real.sqrt (1 - u ^ 2)) ^ 3 = (1 - u ^ 2) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1u]; norm_num
        rw [hr3]
    · simp only [hu, ↓reduceIte]
      have hempty : Prod.mk u ⁻¹' A = ∅ := by
        ext y
        simp only [Set.mem_preimage, A, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hu0, hball, _⟩
        apply hu
        refine ⟨hu0, ?_⟩
        nlinarith [sq_nonneg ‖y‖]
      rw [hempty, measure_empty]
  simp_rw [hslice]
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr vol_closedBall_E4_ne_zero)]
  let f : ℝ → ℝ := fun u =>
    if u ≤ t then cBall * (a * u) ^ 3 else cBall * (1 - u ^ 2) ^ (3 / 2 : ℝ)
  have hf_eq : (fun u : ℝ =>
      (volume (Metric.closedBall (0 : E4) 1))⁻¹ *
        if u ∈ Set.Ioc 0 1 then
          if u ≤ t then ENNReal.ofReal ((a * u) ^ 3) * volume (Metric.closedBall (0 : E3) 1)
          else ENNReal.ofReal ((1 - u ^ 2) ^ (3 / 2 : ℝ)) * volume (Metric.closedBall (0 : E3) 1)
        else 0) =
      Set.indicator (Set.Ioc 0 1) (fun u => ENNReal.ofReal (f u)) := by
    ext u
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) 1
    · simp only [hu, ↓reduceIte, Set.indicator_of_mem, f]
      have hv3 : volume (Metric.closedBall (0 : E3) 1) =
          ENNReal.ofReal (volume (Metric.closedBall (0 : E3) 1)).toReal :=
        (ENNReal.ofReal_toReal vol_closedBall_E3_lt_top.ne).symm
      have hv4 : (volume (Metric.closedBall (0 : E4) 1))⁻¹ =
          ENNReal.ofReal ((volume (Metric.closedBall (0 : E4) 1)).toReal)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos vol_closedBall_E4_ne_zero vol_closedBall_E4_ne_top),
          ENNReal.ofReal_toReal vol_closedBall_E4_ne_top]
      split_ifs with hut
      · have hnn : 0 ≤ (a * u) ^ 3 := pow_nonneg (mul_nonneg ha_pos.le hu.1.le) 3
        rw [hv3, hv4, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold cBall; ring
      · have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hnn : 0 ≤ (1 - u ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_nonneg h1u _
        rw [hv3, hv4, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold cBall; ring
    · simp only [hu, ↓reduceIte, mul_zero]
      exact (Set.indicator_of_notMem hu _).symm
  rw [hf_eq, lintegral_indicator measurableSet_Ioc]
  have hf_int1 : IntervalIntegrable (fun u : ℝ => cBall * (a * u) ^ 3) volume 0 t :=
    (by fun_prop : Continuous fun u : ℝ => cBall * (a * u) ^ 3).intervalIntegrable 0 t
  have hf_int2 : IntervalIntegrable (fun u : ℝ => cBall * (1 - u ^ 2) ^ (3 / 2 : ℝ)) volume t 1 :=
    (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2))).const_mul cBall
      |>.intervalIntegrable t 1
  have hsplit_set : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 t ∪ Set.Ioc t 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc ht0.le ht1.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) t) (Set.Ioc t 1) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
  rw [hsplit_set, lintegral_union measurableSet_Ioc hdisj]
  have hl1 : ∫⁻ u in Set.Ioc 0 t, ENNReal.ofReal (f u) =
      ENNReal.ofReal (cBall * (1 / 4 : ℝ) * t * (1 - t ^ 2) ^ (3 / 2 : ℝ)) := by
    have hcongr : ∀ u ∈ Set.Ioc (0 : ℝ) t, ENNReal.ofReal (f u) = ENNReal.ofReal (cBall * (a * u) ^ 3) := by
      intro u hu; simp [f, hu.2]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
      ← ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le |>.mp hf_int1)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => mul_nonneg cBall_pos.le (pow_nonneg (mul_nonneg ha_pos.le hu.1.le) 3)),
      ← intervalIntegral.integral_of_le ht0.le]
    congr 1
    have hF : ∀ u ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ => cBall * a ^ 3 * x ^ 4 / 4) (cBall * (a * u) ^ 3) u := by
      intro u _
      convert ((hasDerivAt_pow 4 u).const_mul (cBall * a ^ 3)).div_const 4 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hf_int1]
    have ha3 : a ^ 3 * t ^ 4 = t * (1 - t ^ 2) ^ (3 / 2 : ℝ) := by
      have hr3 : (Real.sqrt (1 - t ^ 2)) ^ 3 = (1 - t ^ 2) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1t.le]; norm_num
      simp only [a, div_pow, hr3]
      field_simp [ht0.ne']
    have : cBall * a ^ 3 * t ^ 4 / 4 - cBall * a ^ 3 * 0 ^ 4 / 4 =
        cBall * (1 / 4) * (a ^ 3 * t ^ 4) := by ring
    rw [this, ha3]; ring
  have hl2 : ∫⁻ u in Set.Ioc t 1, ENNReal.ofReal (f u) =
      ENNReal.ofReal (∫ u in t..1, cBall * (1 - u ^ 2) ^ (3 / 2 : ℝ)) := by
    have hcongr : ∀ u ∈ Set.Ioc t 1, ENNReal.ofReal (f u) = ENNReal.ofReal (cBall * (1 - u ^ 2) ^ (3 / 2 : ℝ)) := by
      intro u hu; simp [f, not_le.mpr hu.1]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
      ← ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_iff_integrableOn_Ioc_of_le ht1.le |>.mp hf_int2)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
          mul_nonneg cBall_pos.le (Real.rpow_nonneg (by nlinarith [ht0, hu.1, hu.2]) _)),
      ← intervalIntegral.integral_of_le ht1.le]
  rw [hl1, hl2, ← ENNReal.ofReal_add
    (mul_nonneg (mul_nonneg (mul_nonneg cBall_pos.le (by norm_num)) ht0.le) (Real.rpow_nonneg h1t.le _))
    (intervalIntegral.integral_nonneg ht1.le fun u hu =>
      mul_nonneg cBall_pos.le (Real.rpow_nonneg (by nlinarith [ht0, hu.1, hu.2]) _))]
  congr 1
  -- FTC identity: V(t) = (1/4) cBall t (1 - t²)^(3/2) + ∫_t^1 cBall (1 - u²)^(3/2) = ∫_t^1 pSphere u
  let V : ℝ → ℝ := fun s =>
    cBall * (1 / 4 : ℝ) * s * (1 - s ^ 2) ^ (3 / 2 : ℝ) +
      ∫ u in s..1, cBall * (1 - u ^ 2) ^ (3 / 2 : ℝ)
  let G : ℝ → ℝ := fun s => ∫ u in s..1, (3 / 4 : ℝ) * cBall * Real.sqrt (1 - u ^ 2)
  have hVG_eq : V t = G t := by
    let D : ℝ → ℝ := fun s => V s - G s
    have hD_cont : ContinuousOn D (Set.Icc t 1) := by
      have hc1 : Continuous (fun s : ℝ => cBall * (1 / 4 : ℝ) * s * (1 - s ^ 2) ^ (3 / 2 : ℝ)) :=
        (by fun_prop : Continuous fun s : ℝ => cBall * (1 / 4 : ℝ) * s).mul
          (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2)))
      have hc2 : Continuous (fun s : ℝ => ∫ u in s..1, cBall * (1 - u ^ 2) ^ (3 / 2 : ℝ)) := by
        have hcont_int : Continuous (fun u : ℝ => cBall * (1 - u ^ 2) ^ (3 / 2 : ℝ)) :=
          (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2))).const_mul cBall
        have hprim := intervalIntegral.continuous_primitive (μ := volume)
          (fun a b => hcont_int.intervalIntegrable a b) 1
        have heq : (fun s : ℝ => ∫ u in s..1, cBall * (1 - u ^ 2) ^ (3 / 2 : ℝ)) =
            fun s => -(∫ u in (1 : ℝ)..s, cBall * (1 - u ^ 2) ^ (3 / 2 : ℝ)) := by
          ext s; rw [intervalIntegral.integral_symm]
        rw [heq]; exact hprim.neg
      have hc3 : Continuous G := by
        have hcont_g : Continuous (fun u : ℝ => (3 / 4 : ℝ) * cBall * Real.sqrt (1 - u ^ 2)) := by fun_prop
        have hprim := intervalIntegral.continuous_primitive (μ := volume)
          (fun a b => hcont_g.intervalIntegrable a b) 1
        have heq : G = fun s => -(∫ u in (1 : ℝ)..s, (3 / 4 : ℝ) * cBall * Real.sqrt (1 - u ^ 2)) := by
          ext s; simp only [G]; rw [intervalIntegral.integral_symm]
        rw [heq]; exact hprim.neg
      exact ((hc1.add hc2).sub hc3).continuousOn
    have hD_deriv : ∀ s ∈ Set.Ioo t 1, HasDerivAt D 0 s := by
      intro s hs
      have h1s : 0 < 1 - s ^ 2 := by nlinarith [ht0, hs.1, hs.2]
      have hpow : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ (3 / 2 : ℝ))
          ((3 / 2 : ℝ) * (1 - s ^ 2) ^ ((3 / 2 : ℝ) - 1) * (-2 * s)) s := by
        have hinner : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * s) s := by
          convert (hasDerivAt_pow 2 s).const_sub 1 using 1; ring
        have hrp := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl h1s.ne')).comp s hinner
        exact hrp
      have hterm1 : HasDerivAt (fun x : ℝ => cBall * (1 / 4 : ℝ) * x * (1 - x ^ 2) ^ (3 / 2 : ℝ))
          (cBall * (1 / 4 : ℝ) * (1 - s ^ 2) ^ (3 / 2 : ℝ) +
            cBall * (1 / 4 : ℝ) * s * ((3 / 2 : ℝ) * (1 - s ^ 2) ^ ((3 / 2 : ℝ) - 1) * (-2 * s))) s := by
        have hlin : HasDerivAt (fun x : ℝ => cBall * (1 / 4 : ℝ) * x) (cBall * (1 / 4 : ℝ)) s := by
          simpa using (hasDerivAt_id' s).const_mul (cBall * (1 / 4 : ℝ))
        exact hlin.mul hpow
      have hcont_int : Continuous (fun u : ℝ => cBall * (1 - u ^ 2) ^ (3 / 2 : ℝ)) :=
        (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2))).const_mul cBall
      have hterm2 : HasDerivAt (fun x : ℝ => ∫ u in x..1, cBall * (1 - u ^ 2) ^ (3 / 2 : ℝ))
          (-(cBall * (1 - s ^ 2) ^ (3 / 2 : ℝ))) s := by
        have h1 := intervalIntegral.integral_hasDerivAt_right (hcont_int.intervalIntegrable 1 s)
          (hcont_int.stronglyMeasurableAtFilter volume (𝓝 s)) hcont_int.continuousAt
        have hfun : (fun x : ℝ => -(∫ u in (1 : ℝ)..x, cBall * (1 - u ^ 2) ^ (3 / 2 : ℝ))) =
            fun x => ∫ u in x..1, cBall * (1 - u ^ 2) ^ (3 / 2 : ℝ) := by
          ext x; rw [intervalIntegral.integral_symm x 1]; ring
        rw [← hfun]; exact h1.neg
      have hcont_g : Continuous (fun u : ℝ => (3 / 4 : ℝ) * cBall * Real.sqrt (1 - u ^ 2)) := by fun_prop
      have hterm3 : HasDerivAt G (-((3 / 4 : ℝ) * cBall * Real.sqrt (1 - s ^ 2))) s := by
        have h1 := intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 1 s)
          (hcont_g.stronglyMeasurableAtFilter volume (𝓝 s)) hcont_g.continuousAt
        have hfun : (fun x : ℝ => -(∫ u in (1 : ℝ)..x, (3 / 4 : ℝ) * cBall * Real.sqrt (1 - u ^ 2))) = G := by
          ext x; simp only [G]; rw [intervalIntegral.integral_symm x 1]; ring
        rw [← hfun]; exact h1.neg
      convert (hterm1.add hterm2).sub hterm3 using 1
      have hhalf : (1 - s ^ 2) ^ ((3 / 2 : ℝ) - 1) = Real.sqrt (1 - s ^ 2) := by
        rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      have h32 : (1 - s ^ 2) ^ (3 / 2 : ℝ) = (1 - s ^ 2) * Real.sqrt (1 - s ^ 2) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h1s, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      rw [hhalf, h32]; ring
    have hD_const : D t = D 1 := by
      obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope D (fun _ => 0) ht1 hD_cont hD_deriv
      have h0 := (eq_div_iff (sub_pos.mpr ht1).ne').mp hslope
      linarith
    have hD1 : D 1 = 0 := by
      simp [D, V, G, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    linarith [hD_const, hD1]
  change V t = ∫ u in t..1, pSphere u
  rw [hVG_eq]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le ht1.le] at hu
  have habs : |u| ≤ 1 := by rw [abs_of_nonneg (ht0.le.trans hu.1)]; exact hu.2
  simp [pSphere, habs]

private lemma unitSphereProb_map_coord0 :
    unitSphereProb.map (fun z : E4 => z 0) =
      volume.withDensity (fun u => ENNReal.ofReal (pSphere u)) := by
  haveI := isProbabilityMeasure_unitSphereProb
  have hm0 : Measurable (fun z : E4 => z 0) :=
    (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)).measurable
  let μ : Measure ℝ := unitSphereProb.map (fun z : E4 => z 0)
  let ν : Measure ℝ := volume.withDensity (fun u => ENNReal.ofReal (pSphere u))
  haveI : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hm0 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμ_even : μ.map Neg.neg = μ := by
    rw [Measure.map_map measurable_neg hm0]
    have hneg : Neg.neg ∘ (fun z : E4 => z 0) = (fun z : E4 => z 0) ∘ (LinearIsometryEquiv.neg ℝ : E4 → E4) := by
      ext z; simp
    rw [hneg, ← Measure.map_map hm0 (LinearIsometryEquiv.neg ℝ).continuous.measurable,
      (measurePreserving_unitSphereProb (LinearIsometryEquiv.neg ℝ)).map_eq]
  have hμ_noatom : ∀ t : ℝ, μ {t} = 0 := by
    intro t
    by_cases ht0 : t = 0
    · subst ht0
      rw [Measure.map_apply hm0 (measurableSet_singleton 0), unitSphereProb,
        Measure.map_apply measurable_radialProj (hm0 (measurableSet_singleton 0))]
      simp only [unitBallProb, Measure.smul_apply,
        Measure.restrict_apply (measurable_radialProj (hm0 (measurableSet_singleton 0))), smul_eq_mul]
      have hsub : (fun x : E4 => ‖x‖⁻¹ • x) ⁻¹' ((fun z : E4 => z 0) ⁻¹' {0}) ∩
          Metric.closedBall (0 : E4) 1 ⊆ e4SplitEquiv ⁻¹' ({0} ×ˢ Set.univ) := by
        intro x hx
        rcases hx with ⟨hx0, _⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx0
        change ‖x‖⁻¹ * x 0 = 0 at hx0
        have h0 : x 0 = 0 := by
          rcases mul_eq_zero.mp hx0 with h1 | h2
          · have : ‖x‖ = 0 := inv_eq_zero.mp h1
            rw [norm_eq_zero.mp this]; simp
          · exact h2
        simp [e4SplitEquiv_apply, h0]
      have hvol0 : volume (e4SplitEquiv ⁻¹' (({0} : Set ℝ) ×ˢ (Set.univ : Set E3))) = 0 := by
        rw [volume_preserving_e4Split.measure_preimage ((measurableSet_singleton 0).prod MeasurableSet.univ).nullMeasurableSet,
          Measure.prod_prod, Real.volume_singleton, zero_mul]
      rw [le_zero_iff.mp ((measure_mono hsub).trans_eq hvol0), mul_zero]
    · by_cases ht1 : 1 ≤ |t|
      · by_cases hteq : |t| = 1
        · have hsub : (fun x : E4 => ‖x‖⁻¹ • x) ⁻¹' ((fun z : E4 => z 0) ⁻¹' {t}) ∩
              Metric.closedBall (0 : E4) 1 ⊆ e4SplitEquiv ⁻¹' (Set.univ ×ˢ ({0} : Set E3)) := by
            intro x hx
            rcases hx with ⟨hx0, _⟩
            simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx0
            change ‖x‖⁻¹ * x 0 = t at hx0
            have hxn : ‖x‖ ≠ 0 := by
              intro h0; rw [h0, inv_zero, zero_mul] at hx0; exact ht0 hx0.symm
            have hsq : (x 0) ^ 2 = ‖x‖ ^ 2 := by
              have : |x 0| = ‖x‖ := by
                have := congrArg abs hx0
                rw [abs_mul, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hxn)), hteq] at this
                exact ((inv_mul_eq_one₀ hxn).mp this).symm
              rw [← sq_abs, this]
            have hy0 : ‖(e4SplitEquiv x).2‖ = 0 := by
              have hns := e4SplitEquiv_norm_sq x
              have : ‖(e4SplitEquiv x).2‖ ^ 2 = 0 := by
                change ‖x‖ ^ 2 = (x 0) ^ 2 + ‖(e4SplitEquiv x).2‖ ^ 2 at hns; linarith
              nlinarith [norm_nonneg (e4SplitEquiv x).2]
            simp [norm_eq_zero.mp hy0]
          rw [Measure.map_apply hm0 (measurableSet_singleton t), unitSphereProb,
            Measure.map_apply measurable_radialProj (hm0 (measurableSet_singleton t))]
          simp only [unitBallProb, Measure.smul_apply,
            Measure.restrict_apply (measurable_radialProj (hm0 (measurableSet_singleton t))), smul_eq_mul]
          have hvol0 : volume (e4SplitEquiv ⁻¹' ((Set.univ : Set ℝ) ×ˢ ({0} : Set E3))) = 0 := by
            rw [volume_preserving_e4Split.measure_preimage (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
              Measure.prod_prod, measure_singleton, mul_zero]
          rw [le_zero_iff.mp ((measure_mono hsub).trans_eq hvol0), mul_zero]
        · have hgt : 1 < |t| := lt_of_le_of_ne ht1 (Ne.symm hteq)
          rw [Measure.map_apply hm0 (measurableSet_singleton t)]
          refine measure_mono_null ?_ (ae_iff.mp ae_norm_eq_one_sphere)
          intro z hz
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
          simp only [Set.mem_setOf_eq]
          intro hnorm
          have : |z 0| ≤ 1 := by
            rw [← hnorm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
          rw [hz] at this; linarith
      · push Not at ht1
        have hpos : ∀ s : ℝ, 0 < s → s < 1 → μ {s} = 0 := by
          intro s hs0 hs1
          have hle : ∀ ε : ℝ, 0 < ε → s + ε < 1 → s - ε > 0 →
              μ {s} ≤ μ (Set.Ioi (s - ε)) - μ (Set.Ioi (s + ε)) := by
            intro ε hε h1 h2
            have hsub : {s} ⊆ Set.Ioi (s - ε) \ Set.Ioi (s + ε) := by
              intro x hx
              rw [Set.mem_singleton_iff.mp hx]
              exact ⟨by simp only [Set.mem_Ioi]; linarith, by simp only [Set.mem_Ioi]; linarith⟩
            calc μ {s} ≤ μ (Set.Ioi (s - ε) \ Set.Ioi (s + ε)) := measure_mono hsub
              _ = μ (Set.Ioi (s - ε)) - μ (Set.Ioi (s + ε)) := by
                rw [measure_diff (Set.Ioi_subset_Ioi (by linarith)) measurableSet_Ioi.nullMeasurableSet
                  (measure_ne_top _ _)]
          -- Continuity of s ↦ ∫_s^1 pSphere u
          have hlim : Tendsto (fun n : ℕ =>
              ENNReal.ofReal (∫ u in (s - min (s / 2) ((1 - s) / 2) / (n + 1 : ℝ))..1, pSphere u) -
              ENNReal.ofReal (∫ u in (s + min (s / 2) ((1 - s) / 2) / (n + 1 : ℝ))..1, pSphere u))
              atTop (𝓝 0) := by
            have hcont_p : Continuous pSphere := by
              have : pSphere = fun u => (3 / 4 : ℝ) * cBall * Real.sqrt (1 - u ^ 2) := by
                ext u; unfold pSphere
                split_ifs with h
                · rfl
                · have : 1 - u ^ 2 ≤ 0 := by
                    have : 1 < |u| := not_le.mp h
                    nlinarith [sq_abs u, abs_nonneg u]
                  rw [Real.sqrt_eq_zero_of_nonpos this, mul_zero]
              rw [this]; fun_prop
            have hcont_I : Continuous (fun x : ℝ => ∫ u in x..1, pSphere u) := by
              have hprim := intervalIntegral.continuous_primitive (μ := volume) (fun a b => hcont_p.intervalIntegrable a b) 1
              have heq : (fun x : ℝ => ∫ u in x..1, pSphere u) = fun x => -(∫ u in (1 : ℝ)..x, pSphere u) := by
                ext x; rw [intervalIntegral.integral_symm]
              rw [heq]; exact hprim.neg
            have hδ0 : Tendsto (fun n : ℕ => min (s / 2) ((1 - s) / 2) / (n + 1 : ℝ)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            have hsub_t := (hcont_I.tendsto s).comp (by simpa using tendsto_const_nhds.sub hδ0)
            have hadd_t := (hcont_I.tendsto s).comp (by simpa using tendsto_const_nhds.add hδ0)
            have hdiff_t : Tendsto (fun n : ℕ =>
                (∫ u in (s - min (s / 2) ((1 - s) / 2) / (n + 1 : ℝ))..1, pSphere u) -
                (∫ u in (s + min (s / 2) ((1 - s) / 2) / (n + 1 : ℝ))..1, pSphere u)) atTop (𝓝 0) := by
              simpa using hsub_t.sub hadd_t
            have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hdiff_t
            simp only [ENNReal.ofReal_zero] at hof
            refine hof.congr fun n => ?_
            have hnn2 : 0 ≤ ∫ u in (s + min (s / 2) ((1 - s) / 2) / (n + 1 : ℝ))..1, pSphere u := by
              refine intervalIntegral.integral_nonneg ?_ (fun u _ => ?_)
              · have hm : min (s / 2) ((1 - s) / 2) ≤ (1 - s) / 2 := min_le_right _ _
                have hdiv : min (s / 2) ((1 - s) / 2) / (n + 1 : ℝ) ≤ (1 - s) / 2 :=
                  div_le_of_le_mul₀ (by positivity) (by linarith) (by nlinarith)
                linarith
              · unfold pSphere; split_ifs
                · exact mul_nonneg (mul_nonneg (by norm_num) cBall_pos.le) (Real.sqrt_nonneg _)
                · rfl
            exact (ENNReal.ofReal_sub _ hnn2)
          have hle_all : ∀ n : ℕ, μ {s} ≤
              ENNReal.ofReal (∫ u in (s - min (s / 2) ((1 - s) / 2) / (n + 1 : ℝ))..1, pSphere u) -
              ENNReal.ofReal (∫ u in (s + min (s / 2) ((1 - s) / 2) / (n + 1 : ℝ))..1, pSphere u) := by
            intro n
            set ε := min (s / 2) ((1 - s) / 2) / (n + 1 : ℝ)
            have hε_pos : 0 < ε := div_pos (lt_min (by linarith) (by linarith)) (by positivity)
            have hε1 : ε ≤ s / 2 := div_le_of_le_mul₀ (by positivity) (by linarith) (by
              have := min_le_left (s / 2) ((1 - s) / 2); nlinarith)
            have hε2 : ε ≤ (1 - s) / 2 := div_le_of_le_mul₀ (by positivity) (by linarith) (by
              have := min_le_right (s / 2) ((1 - s) / 2); nlinarith)
            have h := hle ε hε_pos (by linarith) (by linarith)
            rw [unitSphereProb_Ioi_pos (by linarith) (by linarith),
              unitSphereProb_Ioi_pos (by linarith) (by linarith)] at h
            exact h
          exact le_zero_iff.mp (ge_of_tendsto hlim (Eventually.of_forall hle_all))
        rcases lt_or_gt_of_ne ht0 with hneg | hpos'
        · have hneg' : μ {t} = μ {-t} := by
            rw [← hμ_even, Measure.map_apply measurable_neg (measurableSet_singleton (-t))]
            congr 1; ext x; simp [neg_eq_iff_eq_neg]
          rw [hneg']
          exact hpos (-t) (by linarith) (by rw [abs_of_neg hneg] at ht1; exact ht1)
        · exact hpos t hpos' (by rw [abs_of_pos hpos'] at ht1; exact ht1)
  have hp_cont : Continuous pSphere := by
    have : pSphere = fun u => (3 / 4 : ℝ) * cBall * Real.sqrt (1 - u ^ 2) := by
      ext u; unfold pSphere
      split_ifs with h
      · rfl
      · have : 1 - u ^ 2 ≤ 0 := by
          have : 1 < |u| := not_le.mp h
          nlinarith [sq_abs u, abs_nonneg u]
        rw [Real.sqrt_eq_zero_of_nonpos this, mul_zero]
    rw [this]; fun_prop
  have hp_nn : ∀ u, 0 ≤ pSphere u := fun u => by
    unfold pSphere; split_ifs
    · exact mul_nonneg (mul_nonneg (by norm_num) cBall_pos.le) (Real.sqrt_nonneg _)
    · rfl
  have hp_even : ∀ u, pSphere (-u) = pSphere u := fun u => by simp [pSphere]
  have hμ_ge1 : ∀ t : ℝ, 1 ≤ t → μ (Set.Ioi t) = 0 := by
    intro t ht
    rw [Measure.map_apply hm0 measurableSet_Ioi]
    refine measure_mono_null ?_ (ae_iff.mp ae_norm_eq_one_sphere)
    intro z hz
    simp only [Set.mem_preimage, Set.mem_Ioi] at hz
    simp only [Set.mem_setOf_eq]
    intro hnorm
    have hle : z 0 ≤ 1 := by
      have : |z 0| ≤ 1 := by rw [← hnorm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
      exact (abs_le.mp this).2
    linarith
  have hμ_Ioi_zero : μ (Set.Ioi (0 : ℝ)) = 1 / 2 := by
    have h1 : μ (Set.Ioi 0) + μ (Set.Iio 0) = 1 := by
      have hu : Set.Ioi (0 : ℝ) ∪ Set.Iio 0 = ({0} : Set ℝ)ᶜ := by
        ext x
        simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_compl_iff, Set.mem_singleton_iff]
        exact ⟨fun h => by rcases h with h | h <;> linarith, fun h => lt_or_gt_of_ne (Ne.symm h)⟩
      have hd : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio 0) := by
        rw [Set.disjoint_left]; intro x hx1 hx2; linarith [Set.mem_Ioi.mp hx1, Set.mem_Iio.mp hx2]
      rw [← measure_union hd measurableSet_Iio, hu,
        measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), hμ_noatom 0,
        measure_univ, tsub_zero]
    have h2 : μ (Set.Iio (0 : ℝ)) = μ (Set.Ioi 0) := by
      rw [← hμ_even, Measure.map_apply measurable_neg measurableSet_Ioi]
      congr 1; ext x; simp
    rw [h2] at h1
    have h2eq : (2 : ℝ≥0∞) * μ (Set.Ioi 0) = 1 := by rw [two_mul]; exact h1
    have : μ (Set.Ioi 0) = (2 : ℝ≥0∞)⁻¹ * 1 := by
      rw [← h2eq, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    simpa [div_eq_mul_inv] using this
  have hI01 : ∫ u in (0 : ℝ)..1, pSphere u = 1 / 2 := by
    have hcont_I : Continuous (fun x : ℝ => ∫ u in x..1, pSphere u) := by
      have hprim := intervalIntegral.continuous_primitive (μ := volume) (fun a b => hp_cont.intervalIntegrable a b) 1
      have heq : (fun x : ℝ => ∫ u in x..1, pSphere u) = fun x => -(∫ u in (1 : ℝ)..x, pSphere u) := by
        ext x; rw [intervalIntegral.integral_symm]
      rw [heq]; exact hprim.neg
    have hlim_int : Tendsto (fun n : ℕ => ENNReal.ofReal (∫ u in (1 / (n + 2 : ℝ))..1, pSphere u))
        atTop (𝓝 (ENNReal.ofReal (∫ u in (0 : ℝ)..1, pSphere u))) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((hcont_I.tendsto 0).comp h0)
    have hlim_meas : Tendsto (fun n : ℕ => μ (Set.Ioi (1 / (n + 2 : ℝ)))) atTop (𝓝 (μ (Set.Ioi 0))) := by
      have hmono : Monotone (fun n : ℕ => Set.Ioi (1 / (n + 2 : ℝ))) := by
        intro m n hmn x hx
        simp only [Set.mem_Ioi] at hx ⊢
        have hle : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 / (m + 2 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
        linarith
      have hunion : (⋃ n : ℕ, Set.Ioi (1 / (n + 2 : ℝ))) = Set.Ioi 0 := by
        ext x; simp only [Set.mem_iUnion, Set.mem_Ioi]
        constructor
        · rintro ⟨n, hn⟩; exact lt_trans (by positivity) hn
        · intro hx
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / x)
          refine ⟨n, ?_⟩
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < (n : ℝ) * x := (div_lt_iff₀ hx).mp hn
          nlinarith
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop hmono
    have heq_seq : ∀ n : ℕ, μ (Set.Ioi (1 / (n + 2 : ℝ))) =
        ENNReal.ofReal (∫ u in (1 / (n + 2 : ℝ))..1, pSphere u) := fun n =>
      unitSphereProb_Ioi_pos (by positivity) (by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
    simp_rw [heq_seq] at hlim_meas
    have huniq := tendsto_nhds_unique hlim_int hlim_meas
    rw [hμ_Ioi_zero] at huniq
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..1, pSphere u :=
      intervalIntegral.integral_nonneg (by norm_num) fun u _ => hp_nn u
    have hto := congrArg ENNReal.toReal huniq
    rw [ENNReal.toReal_ofReal hnn] at hto
    simpa [ENNReal.toReal_div] using hto
  have hν_Ioi : ∀ t : ℝ, ν (Set.Ioi t) =
      if 1 ≤ t then 0
      else if 0 < t then ENNReal.ofReal (∫ u in t..1, pSphere u)
      else if -1 ≤ t then ENNReal.ofReal (1 - ∫ u in (-t)..1, pSphere u)
      else 1 := by
    intro t
    rw [withDensity_apply _ measurableSet_Ioi]
    have hzero_out : ∀ u : ℝ, 1 < |u| → ENNReal.ofReal (pSphere u) = 0 := by
      intro u hu; simp [pSphere, not_le.mpr hu]
    split_ifs with h1 h2 h3
    · refine setLIntegral_eq_zero measurableSet_Ioi fun u hu => ?_
      exact hzero_out u (by rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hu])]; linarith [Set.mem_Ioi.mp hu])
    · push Not at h1
      have hsplit : Set.Ioi t = Set.Ioc t 1 ∪ Set.Ioi 1 := by
        ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun hu => by by_cases h : u ≤ 1; exact Or.inl ⟨hu, h⟩; exact Or.inr (not_le.mp h),
          fun h => by rcases h with ⟨hu, _⟩ | hu; exact hu; linarith⟩
      have hd : Disjoint (Set.Ioc t 1) (Set.Ioi 1) := by
        rw [Set.disjoint_left]; intro u hu1 hu2; linarith [hu1.2, Set.mem_Ioi.mp hu2]
      rw [hsplit, lintegral_union measurableSet_Ioi hd,
        setLIntegral_eq_zero measurableSet_Ioi (fun u hu =>
          hzero_out u (by rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hu])]; exact Set.mem_Ioi.mp hu)),
        add_zero,
        ← ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_iff_integrableOn_Ioc_of_le h1.le |>.mp
          (hp_cont.intervalIntegrable t 1)) (ae_of_all _ fun u => hp_nn u),
        ← intervalIntegral.integral_of_le h1.le]
    · push Not at h1 h2
      have hsplit : Set.Ioi t = Set.Ioc t 1 ∪ Set.Ioi 1 := by
        ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun hu => by by_cases h : u ≤ 1; exact Or.inl ⟨hu, h⟩; exact Or.inr (not_le.mp h),
          fun h => by rcases h with ⟨hu, _⟩ | hu; exact hu; linarith⟩
      have hd : Disjoint (Set.Ioc t 1) (Set.Ioi 1) := by
        rw [Set.disjoint_left]; intro u hu1 hu2; linarith [hu1.2, Set.mem_Ioi.mp hu2]
      rw [hsplit, lintegral_union measurableSet_Ioi hd,
        setLIntegral_eq_zero measurableSet_Ioi (fun u hu =>
          hzero_out u (by rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hu])]; exact Set.mem_Ioi.mp hu)),
        add_zero,
        ← ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith) |>.mp
          (hp_cont.intervalIntegrable t 1)) (ae_of_all _ fun u => hp_nn u),
        ← intervalIntegral.integral_of_le (by linarith : t ≤ 1)]
      congr 1
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hp_cont.intervalIntegrable (μ := volume) t 0) (hp_cont.intervalIntegrable (μ := volume) 0 1)
      have hneg_int : ∫ u in t..0, pSphere u = ∫ u in (0 : ℝ)..(-t), pSphere u := by
        have hc := intervalIntegral.integral_comp_neg (f := pSphere) (a := (0 : ℝ)) (b := -t)
        simp only [neg_zero, neg_neg] at hc
        rw [← hc]
        exact intervalIntegral.integral_congr fun u _ => hp_even u
      have h01_split := intervalIntegral.integral_add_adjacent_intervals
        (hp_cont.intervalIntegrable (μ := volume) 0 (-t)) (hp_cont.intervalIntegrable (μ := volume) (-t) 1)
      linarith [hI01]
    · push Not at h1 h2 h3
      have hsplit : Set.Ioi t = Set.Ioc t (-1 : ℝ) ∪ (Set.Ioc (-1 : ℝ) 1 ∪ Set.Ioi (1 : ℝ)) := by
        ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hu
          by_cases hu1 : u ≤ -1
          · exact Or.inl ⟨hu, hu1⟩
          · by_cases hu2 : u ≤ 1
            · exact Or.inr (Or.inl ⟨not_le.mp hu1, hu2⟩)
            · exact Or.inr (Or.inr (not_le.mp hu2))
        · rintro (⟨hu, _⟩ | (⟨hu, _⟩ | hu)) <;> linarith
      have hd1 : Disjoint (Set.Ioc t (-1 : ℝ)) (Set.Ioc (-1 : ℝ) 1 ∪ Set.Ioi (1 : ℝ)) := by
        rw [Set.disjoint_left]; intro u hu1 hu2
        rcases hu2 with hu2 | hu2
        · linarith [hu1.2, hu2.1]
        · linarith [hu1.2, Set.mem_Ioi.mp hu2]
      have hd2 : Disjoint (Set.Ioc (-1 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
        rw [Set.disjoint_left]; intro u hu1 hu2; linarith [hu1.2, Set.mem_Ioi.mp hu2]
      rw [hsplit, lintegral_union (measurableSet_Ioc.union measurableSet_Ioi) hd1,
        lintegral_union measurableSet_Ioi hd2]
      have hz1 : ∫⁻ u in Set.Ioc t (-1 : ℝ), ENNReal.ofReal (pSphere u) = 0 := by
        have hae : ∀ᵐ u ∂volume.restrict (Set.Ioc t (-1 : ℝ)), ENNReal.ofReal (pSphere u) = 0 := by
          have : volume.restrict (Set.Ioc t (-1 : ℝ)) {-1} = 0 := by simp
          filter_upwards [ae_restrict_mem measurableSet_Ioc, compl_mem_ae_iff.mpr this] with u hu hne
          have hlt : u < -1 := lt_of_le_of_ne hu.2 hne
          exact hzero_out u (by rw [abs_of_neg (by linarith)]; linarith)
        exact lintegral_eq_zero_iff (by measurability) |>.mpr hae
      have hz2 : ∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal (pSphere u) = 0 :=
        setLIntegral_eq_zero measurableSet_Ioi fun u hu =>
          hzero_out u (by rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hu])]; exact Set.mem_Ioi.mp hu)
      rw [hz1, hz2, zero_add, add_zero,
        ← ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num) |>.mp
          (hp_cont.intervalIntegrable (-1) 1)) (ae_of_all _ fun u => hp_nn u),
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have htot : ∫ u in (-1 : ℝ)..1, pSphere u = 1 := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hp_cont.intervalIntegrable (μ := volume) (-1) 0)
          (hp_cont.intervalIntegrable (μ := volume) 0 1)
        have hneg_int : ∫ u in (-1 : ℝ)..0, pSphere u = ∫ u in (0 : ℝ)..1, pSphere u := by
          have hc := intervalIntegral.integral_comp_neg (f := pSphere) (a := (0 : ℝ)) (b := 1)
          simp only [neg_zero] at hc
          rw [← hc]
          exact intervalIntegral.integral_congr fun u _ => hp_even u
        linarith [hI01]
      rw [htot, ENNReal.ofReal_one]
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    have hlim_ν : Tendsto (fun n : ℕ => ν (Set.Ioi (-(n + 2 : ℝ)))) atTop (𝓝 (ν Set.univ)) := by
      have hmono : Monotone (fun n : ℕ => Set.Ioi (-(n + 2 : ℝ))) := by
        intro m n hmn x hx; simp only [Set.mem_Ioi] at hx ⊢
        have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
        linarith
      have hunion : (⋃ n : ℕ, Set.Ioi (-(n + 2 : ℝ))) = Set.univ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_Ioi, Set.mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_gt (-x)
        exact ⟨n, by linarith⟩
      rw [← hunion]; exact tendsto_measure_iUnion_atTop hmono
    have hconst : ∀ n : ℕ, ν (Set.Ioi (-(n + 2 : ℝ))) = 1 := fun n => by
      rw [hν_Ioi]
      have hlt : -(n + 2 : ℝ) < -1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
    simp_rw [hconst] at hlim_ν
    exact tendsto_nhds_unique hlim_ν tendsto_const_nhds
  have hμ_Ioi_eq_ν : ∀ t : ℝ, μ (Set.Ioi t) = ν (Set.Ioi t) := by
    intro t
    rw [hν_Ioi]
    split_ifs with h1 h2 h3
    · exact hμ_ge1 t h1
    · exact unitSphereProb_Ioi_pos h2 (not_le.mp h1)
    · push Not at h1 h2
      by_cases ht0 : t = 0
      · subst ht0; rw [hμ_Ioi_zero, neg_zero, hI01]
        have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rw [hhalf, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      · have ht_neg : t < 0 := lt_of_le_of_ne h2 ht0
        by_cases htm1 : t = -1
        · subst htm1
          have hcompl : μ (Set.Ioi (-1 : ℝ)) = 1 - μ (Set.Iic (-1 : ℝ)) := by
            rw [show Set.Ioi (-1 : ℝ) = (Set.Iic (-1 : ℝ))ᶜ from Set.compl_Iic.symm,
              measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ]
          have hIic : μ (Set.Iic (-1 : ℝ)) = 0 := by
            have h1' : μ (Set.Iio (-1 : ℝ)) = μ (Set.Ioi 1) := by
              rw [← hμ_even, Measure.map_apply measurable_neg measurableSet_Ioi]
              congr 1; ext x; simp
            have hu : Set.Iic (-1 : ℝ) = Set.Iio (-1 : ℝ) ∪ {-1} := by
              ext x; simp [le_iff_lt_or_eq]
            rw [hu, measure_union (by rw [Set.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; linarith)
              (measurableSet_singleton _), h1', hμ_ge1 1 le_rfl, hμ_noatom (-1), add_zero]
          rw [hcompl, hIic, tsub_zero]
          simp
        · have hneg_lt1 : -t < 1 := by
            have : -1 < t := lt_of_le_of_ne h3 (Ne.symm htm1)
            linarith
          have hcompl : μ (Set.Ioi t) = 1 - μ (Set.Iic t) := by
            rw [show Set.Ioi t = (Set.Iic t)ᶜ from Set.compl_Iic.symm,
              measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ]
          have hIic : μ (Set.Iic t) = μ (Set.Ioi (-t)) := by
            have hu : Set.Iic t = Set.Iio t ∪ {t} := by ext x; simp [le_iff_lt_or_eq]
            rw [hu, measure_union (by rw [Set.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; linarith)
              (measurableSet_singleton _), hμ_noatom t, add_zero, ← hμ_even,
              Measure.map_apply measurable_neg measurableSet_Ioi]
            congr 1; ext x; simp [lt_neg]
          rw [hcompl, hIic, unitSphereProb_Ioi_pos (by linarith) hneg_lt1]
          have hnn : 0 ≤ ∫ u in (-t)..1, pSphere u :=
            intervalIntegral.integral_nonneg hneg_lt1.le fun u _ => hp_nn u
          rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hnn]
    · push Not at h1 h2 h3
      have hcompl : μ (Set.Ioi t) = 1 - μ (Set.Iic t) := by
        rw [show Set.Ioi t = (Set.Iic t)ᶜ from Set.compl_Iic.symm,
          measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ]
      have hIic : μ (Set.Iic t) = 0 := by
        have hu : Set.Iic t = Set.Iio t ∪ {t} := by ext x; simp [le_iff_lt_or_eq]
        have hIio : μ (Set.Iio t) = μ (Set.Ioi (-t)) := by
          rw [← hμ_even, Measure.map_apply measurable_neg measurableSet_Ioi]
          congr 1; ext x; simp [lt_neg]
        rw [hu, measure_union (by rw [Set.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; linarith)
          (measurableSet_singleton _), hμ_noatom t, add_zero, hIio]
        exact hμ_ge1 (-t) (by linarith)
      rw [hcompl, hIic, tsub_zero]
  refine Measure.ext_of_Iic μ ν fun t => ?_
  have h1 : μ (Set.Iic t) = 1 - μ (Set.Ioi t) := by
    rw [show Set.Iic t = (Set.Ioi t)ᶜ from Set.compl_Ioi.symm,
      measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ]
  have h2 : ν (Set.Iic t) = 1 - ν (Set.Ioi t) := by
    rw [show Set.Iic t = (Set.Ioi t)ᶜ from Set.compl_Ioi.symm,
      measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ]
  rw [h1, h2, hμ_Ioi_eq_ν t]

/-- Unified global bounds for `radialB lawZ` from a smooth even decreasing density on `[0, 1]`. -/
private lemma radialB_global_of_density {lawZ : Measure E4}
    (hlaw : lawZ = unitBallProb ∨ lawZ = unitSphereProb)
    {p p' : ℝ → ℝ}
    (hmap : lawZ.map (fun z : E4 => z 0) = volume.withDensity (fun u => ENNReal.ofReal (p u)))
    (hp_cont : Continuous p)
    (hp_nn : ∀ u, 0 ≤ p u)
    (hp_even : ∀ u, p (-u) = p u)
    (hp_zero : ∀ u, 1 ≤ |u| → p u = 0)
    (hp_pos_open : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < p u)
    (hp_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt p (p' u) u)
    (hp'_cont : ContinuousOn p' (Set.Ioo (0 : ℝ) 1))
    (hp'_nonpos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, p' u ≤ 0) :
    (∀ t : ℝ, -(1 / Real.pi) ≤ radialB lawZ t) ∧
    (∀ t : ℝ, 0 < t → radialB lawZ t < 1) ∧
    (∀ t : ℝ, 0 < t → |radialB lawZ t| ≤ p 0 / (Real.pi * t)) := by
  obtain ⟨hprob, _, _⟩ := lawZ_props hlaw
  have hm0 : Measurable (fun z : E4 => z 0) :=
    (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)).measurable
  have hB_eq : ∀ t : ℝ, radialB lawZ t = ∫ u in (0 : ℝ)..1, 2 * p u * Real.cos (2 * Real.pi * t * u) := by
    intro t
    rw [radialB]
    have hcomp := integral_map hm0.aemeasurable
      (f := fun u : ℝ => Real.cos (2 * Real.pi * t * u))
      (by fun_prop : Continuous fun u : ℝ => Real.cos (2 * Real.pi * t * u)).aestronglyMeasurable
      (μ := lawZ)
    rw [← hcomp, hmap, integral_withDensity_eq_integral_toReal_smul
      (by fun_prop : Measurable fun u => ENNReal.ofReal (p u)) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hsimp : (fun u : ℝ => (ENNReal.ofReal (p u)).toReal • Real.cos (2 * Real.pi * t * u)) =
        fun u => p u * Real.cos (2 * Real.pi * t * u) := by
      ext u; rw [ENNReal.toReal_ofReal (hp_nn u), smul_eq_mul]
    rw [hsimp]
    have hzero_out : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → p u * Real.cos (2 * Real.pi * t * u) = 0 := by
      intro u hu
      have h1 : 1 ≤ |u| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hu
        rcases hu with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hp_zero u h1, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hc : Continuous (fun u : ℝ => p u * Real.cos (2 * Real.pi * t * u)) :=
      hp_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)]
    have hleft : (∫ u in (-1 : ℝ)..0, p u * Real.cos (2 * Real.pi * t * u)) =
        ∫ u in (0 : ℝ)..1, p u * Real.cos (2 * Real.pi * t * u) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun u => p u * Real.cos (2 * Real.pi * t * u)) (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun u _ => by rw [hp_even u, mul_neg, Real.cos_neg]
    rw [hleft, ← two_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => by ring
  have hnorm_p : ∫ u in (0 : ℝ)..1, 2 * p u = 1 := by
    have h0 := hB_eq 0
    simp only [radialB, mul_zero, zero_mul, Real.cos_zero, integral_const, probReal_univ,
      smul_eq_mul, mul_one] at h0
    exact h0.symm
  -- Helper IBP on [a, b] ⊂ (0, 1) for any t > 0
  have hibp : ∀ (t : ℝ), 0 < t → ∀ (a b : ℝ), 0 < a → a < b → b < 1 →
      (∫ u in a..b, 2 * p u * Real.cos (2 * Real.pi * t * u)) =
        2 * p b * (Real.sin (2 * Real.pi * t * b) / (2 * Real.pi * t)) -
        2 * p a * (Real.sin (2 * Real.pi * t * a) / (2 * Real.pi * t)) +
        ∫ u in a..b, (-2 * p' u) * (Real.sin (2 * Real.pi * t * u) / (2 * Real.pi * t)) := by
    intro t ht a b ha hab hb
    have h2pt : 2 * Real.pi * t ≠ 0 := by positivity
    let u_fn : ℝ → ℝ := fun x => 2 * p x
    let u'_fn : ℝ → ℝ := fun x => 2 * p' x
    let v_fn : ℝ → ℝ := fun x => Real.sin (2 * Real.pi * t * x) / (2 * Real.pi * t)
    let v'_fn : ℝ → ℝ := fun x => Real.cos (2 * Real.pi * t * x)
    have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u_fn (u'_fn x) x := by
      intro x hx
      rw [Set.uIcc_of_le hab.le] at hx
      exact (hp_deriv x ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩).const_mul 2
    have hv : ∀ x ∈ Set.uIcc a b, HasDerivAt v_fn (v'_fn x) x := by
      intro x _
      have h1 : HasDerivAt (fun y => Real.sin (2 * Real.pi * t * y))
          (Real.cos (2 * Real.pi * t * x) * (2 * Real.pi * t * 1)) x := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_sin (2 * Real.pi * t * x)).comp x ((hasDerivAt_id' x).const_mul (2 * Real.pi * t))
      convert h1.div_const (2 * Real.pi * t) using 1
      dsimp only [v'_fn]; field_simp
    have hu'_int : IntervalIntegrable u'_fn volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab.le]
      exact (hp'_cont.mono (fun x (hx : x ∈ Set.Icc a b) => ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩)).const_mul 2
    have hv'_int : IntervalIntegrable v'_fn volume a b :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    dsimp only [u_fn, u'_fn, v_fn, v'_fn] at hparts
    rw [hparts]
    have hneg_int : -(∫ x in a..b, 2 * p' x * (Real.sin (2 * Real.pi * t * x) / (2 * Real.pi * t))) =
        ∫ x in a..b, (-2 * p' x) * (Real.sin (2 * Real.pi * t * x) / (2 * Real.pi * t)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => by ring
    linarith
  have hibp_id : ∀ (a b : ℝ), 0 < a → a < b → b < 1 →
      (∫ u in a..b, (-2 * u * p' u)) =
        (∫ u in a..b, 2 * p u) - 2 * b * p b + 2 * a * p a := by
    intro a b ha hab hb
    have hF : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y => 2 * y * p y) (2 * p x + 2 * x * p' x) x := by
      intro x hx
      rw [Set.uIcc_of_le hab.le] at hx
      have h1 : HasDerivAt (fun y => 2 * y) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
      have h2 := hp_deriv x ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
      convert h1.mul h2 using 1
    have hint1 : IntervalIntegrable (fun x => 2 * p x) volume a b :=
      (hp_cont.const_mul 2).intervalIntegrable a b
    have hint2 : IntervalIntegrable (fun x => 2 * x * p' x) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab.le]
      exact ((continuous_const.mul continuous_id).continuousOn).mul
        (hp'_cont.mono (fun x (hx : x ∈ Set.Icc a b) => ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    have hneg : (∫ u in a..b, (-2 * u * p' u)) = -(∫ u in a..b, 2 * u * p' u) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ => by ring
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- (1) radialB lawZ t ≥ -1 / π for all t
    intro t
    by_cases ht0 : t = 0
    · subst ht0
      simp only [radialB, mul_zero, zero_mul, Real.cos_zero, integral_const, probReal_univ,
        smul_eq_mul, mul_one]
      have : 0 < 1 / Real.pi := div_pos one_pos Real.pi_pos
      linarith
    · have hpos_case : ∀ s : ℝ, 0 < s → -(1 / Real.pi) ≤ radialB lawZ s := by
        intro s hs
        -- Bound on [ε, 1 - ε] as ε → 0+
        have hseq : ∀ n : ℕ,
            2 * p (1 - 1 / (n + 3 : ℝ)) * (Real.sin (2 * Real.pi * s * (1 - 1 / (n + 3 : ℝ))) / (2 * Real.pi * s)) -
            2 * p (1 / (n + 3 : ℝ)) * (Real.sin (2 * Real.pi * s * (1 / (n + 3 : ℝ))) / (2 * Real.pi * s)) -
            (1 / Real.pi) * ((∫ u in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), 2 * p u) -
              2 * (1 - 1 / (n + 3 : ℝ)) * p (1 - 1 / (n + 3 : ℝ)) +
              2 * (1 / (n + 3 : ℝ)) * p (1 / (n + 3 : ℝ))) ≤
            ∫ u in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), 2 * p u * Real.cos (2 * Real.pi * s * u) := by
          intro n
          set ε : ℝ := 1 / (n + 3 : ℝ)
          have hε0 : 0 < ε := by positivity
          have hε1 : ε < 1 - ε := by
            have : (3 : ℝ) ≤ n + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have : ε ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) this
            linarith
          have h1ε : 1 - ε < 1 := by linarith
          rw [hibp s hs ε (1 - ε) hε0 hε1 h1ε, ← hibp_id ε (1 - ε) hε0 hε1 h1ε]
          have hmono : -(1 / Real.pi) * (∫ u in ε..(1 - ε), (-2 * u * p' u)) ≤
              ∫ u in ε..(1 - ε), (-2 * p' u) * (Real.sin (2 * Real.pi * s * u) / (2 * Real.pi * s)) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_mono_on hε1.le ?_ ?_ ?_
            · refine (ContinuousOn.intervalIntegrable ?_)
              rw [Set.uIcc_of_le hε1.le]
              exact continuousOn_const.mul (((continuous_const.mul continuous_id).continuousOn).mul
                (hp'_cont.mono fun x (hx : x ∈ Set.Icc ε (1 - ε)) => ⟨lt_of_lt_of_le hε0 hx.1, lt_of_le_of_lt hx.2 h1ε⟩))
            · refine (ContinuousOn.intervalIntegrable ?_)
              rw [Set.uIcc_of_le hε1.le]
              exact (continuousOn_const.mul
                (hp'_cont.mono fun x (hx : x ∈ Set.Icc ε (1 - ε)) => ⟨lt_of_lt_of_le hε0 hx.1, lt_of_le_of_lt hx.2 h1ε⟩)).mul
                (by fun_prop : Continuous fun x : ℝ => Real.sin (2 * Real.pi * s * x) / (2 * Real.pi * s)).continuousOn
            · intro u hu
              have hu0 : 0 < u := lt_of_lt_of_le hε0 hu.1
              have hu1 : u < 1 := lt_of_le_of_lt hu.2 h1ε
              have hwt : 0 ≤ -2 * u * p' u := by
                have := hp'_nonpos u ⟨hu0, hu1⟩; nlinarith
              have hsinc := sinc_ge_neg_inv_pi (by positivity : 0 < 2 * Real.pi * s * u)
              have hid : (-2 * p' u) * (Real.sin (2 * Real.pi * s * u) / (2 * Real.pi * s)) =
                  (-2 * u * p' u) * (Real.sin (2 * Real.pi * s * u) / (2 * Real.pi * s * u)) := by
                field_simp [hu0.ne', hs.ne', Real.pi_ne_zero]
              rw [hid]
              have := mul_le_mul_of_nonneg_left hsinc hwt
              linarith
          linarith
        have hε_tend : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1ε_tend : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub hε_tend
        have hcont_rhs : Continuous (fun u : ℝ => 2 * p u * Real.cos (2 * Real.pi * s * u)) :=
          (hp_cont.const_mul 2).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
        have hlim_rhs : Tendsto (fun n : ℕ =>
            ∫ u in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), 2 * p u * Real.cos (2 * Real.pi * s * u))
            atTop (𝓝 (radialB lawZ s)) := by
          rw [hB_eq s]
          have hprim := intervalIntegral.continuous_primitive (μ := volume) (fun a b => hcont_rhs.intervalIntegrable a b) 0
          have h1 := (hprim.tendsto 1).comp h1ε_tend
          have h2 := (hprim.tendsto 0).comp hε_tend
          have hsub := h1.sub h2
          simp only [intervalIntegral.integral_same, sub_zero] at hsub
          refine hsub.congr fun n => ?_
          dsimp only [Function.comp_apply]
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hcont_rhs.intervalIntegrable (μ := volume) 0 (1 / (n + 3 : ℝ)))
            (hcont_rhs.intervalIntegrable (μ := volume) (1 / (n + 3 : ℝ)) (1 - 1 / (n + 3 : ℝ)))
          linarith only [hadd]
        have hlim_p_int : Tendsto (fun n : ℕ =>
            ∫ u in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), 2 * p u) atTop (𝓝 1) := by
          have hlim_int : Tendsto (fun n : ℕ =>
              ∫ u in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), 2 * p u)
              atTop (𝓝 (∫ u in (0 : ℝ)..1, 2 * p u)) := by
            have hprim := intervalIntegral.continuous_primitive (μ := volume) (fun a b => (hp_cont.const_mul 2).intervalIntegrable a b) 0
            have hsub := ((hprim.tendsto 1).comp h1ε_tend).sub ((hprim.tendsto 0).comp hε_tend)
            simp only [intervalIntegral.integral_same, sub_zero] at hsub
            refine hsub.congr fun n => ?_
            dsimp only [Function.comp_apply]
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              ((hp_cont.const_mul 2).intervalIntegrable (μ := volume) 0 (1 / (n + 3 : ℝ)))
              ((hp_cont.const_mul 2).intervalIntegrable (μ := volume) (1 / (n + 3 : ℝ)) (1 - 1 / (n + 3 : ℝ)))
            exact (eq_sub_of_add_eq' hadd).symm
          rwa [hnorm_p] at hlim_int
        have hlim_lhs : Tendsto (fun n : ℕ =>
            2 * p (1 - 1 / (n + 3 : ℝ)) * (Real.sin (2 * Real.pi * s * (1 - 1 / (n + 3 : ℝ))) / (2 * Real.pi * s)) -
            2 * p (1 / (n + 3 : ℝ)) * (Real.sin (2 * Real.pi * s * (1 / (n + 3 : ℝ))) / (2 * Real.pi * s)) -
            (1 / Real.pi) * ((∫ u in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), 2 * p u) -
              2 * (1 - 1 / (n + 3 : ℝ)) * p (1 - 1 / (n + 3 : ℝ)) +
              2 * (1 / (n + 3 : ℝ)) * p (1 / (n + 3 : ℝ)))) atTop (𝓝 (-(1 / Real.pi))) := by
          have hp1 : p 1 = 0 := hp_zero 1 (by simp)
          have ht1 : Tendsto (fun n : ℕ => p (1 - 1 / (n + 3 : ℝ))) atTop (𝓝 0) := by
            have := (hp_cont.tendsto 1).comp h1ε_tend
            rw [hp1] at this; exact this
          have ht2 : Tendsto (fun n : ℕ => p (1 / (n + 3 : ℝ))) atTop (𝓝 (p 0)) :=
            (hp_cont.tendsto 0).comp hε_tend
          have hs1 : Tendsto (fun n : ℕ => Real.sin (2 * Real.pi * s * (1 - 1 / (n + 3 : ℝ))) / (2 * Real.pi * s))
              atTop (𝓝 (Real.sin (2 * Real.pi * s * 1) / (2 * Real.pi * s))) :=
            ((by fun_prop : Continuous fun x : ℝ => Real.sin (2 * Real.pi * s * x) / (2 * Real.pi * s)).tendsto 1).comp h1ε_tend
          have hs2 : Tendsto (fun n : ℕ => Real.sin (2 * Real.pi * s * (1 / (n + 3 : ℝ))) / (2 * Real.pi * s))
              atTop (𝓝 0) := by
            have h := ((by fun_prop : Continuous fun x : ℝ => Real.sin (2 * Real.pi * s * x) / (2 * Real.pi * s)).tendsto 0).comp hε_tend
            simp only [mul_zero, Real.sin_zero, zero_div] at h
            exact h
          have hcomb := (((ht1.const_mul 2).mul hs1).sub ((ht2.const_mul 2).mul hs2)).sub
            (((hlim_p_int.sub ((h1ε_tend.const_mul 2).mul ht1)).add
              ((hε_tend.const_mul 2).mul ht2)).const_mul (1 / Real.pi))
          simpa using hcomb
        exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hseq)
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · have hneg' : radialB lawZ (-t) = radialB lawZ t := by
          simp only [radialB]; refine integral_congr_ae (ae_of_all _ fun z => ?_)
          dsimp only; rw [show 2 * Real.pi * -t * z 0 = -(2 * Real.pi * t * z 0) by ring, Real.cos_neg]
        rw [← hneg']; exact hpos_case (-t) (neg_pos.mpr hneg)
      · exact hpos_case t hpos
  · -- (2) radialB lawZ t < 1 for all t > 0
    intro t ht
    rw [hB_eq t]
    have hlt : 0 < ∫ u in (0 : ℝ)..1, 2 * p u * (1 - Real.cos (2 * Real.pi * t * u)) := by
      have hcont : Continuous (fun u : ℝ => 2 * p u * (1 - Real.cos (2 * Real.pi * t * u))) :=
        (hp_cont.const_mul 2).mul (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      let u₀ : ℝ := min (1 / (4 * t)) (1 / 2)
      have hu0_pos : 0 < u₀ := lt_min (by positivity) (by norm_num)
      have hu0_lt1 : u₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hcos_lt : Real.cos (2 * Real.pi * t * u₀) < 1 := by
        have harg_pos : 0 < 2 * Real.pi * t * u₀ := by positivity
        have harg_le : 2 * Real.pi * t * u₀ ≤ Real.pi / 2 := by
          have h1 : u₀ ≤ 1 / (4 * t) := min_le_left _ _
          have : 2 * Real.pi * t * u₀ ≤ 2 * Real.pi * t * (1 / (4 * t)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have hsimp : 2 * Real.pi * t * (1 / (4 * t)) = Real.pi / 2 := by field_simp [ht.ne']; ring
          linarith
        have hsq_lt : (2 * Real.pi * t * u₀) ^ 2 ≤ 4 := by
          have hpi : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
          nlinarith
        have hub := cos_le_one_sub_sq_add_four_s3 (2 * Real.pi * t * u₀)
        have h4 : (2 * Real.pi * t * u₀) ^ 4 ≤ 4 * (2 * Real.pi * t * u₀) ^ 2 := by
          have : (2 * Real.pi * t * u₀) ^ 4 = (2 * Real.pi * t * u₀) ^ 2 * (2 * Real.pi * t * u₀) ^ 2 := by ring
          nlinarith [sq_nonneg (2 * Real.pi * t * u₀)]
        have hpos_sq : 0 < (2 * Real.pi * t * u₀) ^ 2 := sq_pos_of_pos harg_pos
        linarith
      have hval_pos : 0 < 2 * p u₀ * (1 - Real.cos (2 * Real.pi * t * u₀)) :=
        mul_pos (mul_pos two_pos (hp_pos_open u₀ ⟨hu0_pos, hu0_lt1⟩)) (sub_pos.mpr hcos_lt)
      exact intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
        (fun u _ => mul_nonneg (mul_nonneg two_pos.le (hp_nn u)) (sub_nonneg.mpr (Real.cos_le_one _)))
        ⟨u₀, ⟨hu0_pos.le, hu0_lt1.le⟩, hval_pos⟩
    have hsplit : (∫ u in (0 : ℝ)..1, 2 * p u * (1 - Real.cos (2 * Real.pi * t * u))) =
        (∫ u in (0 : ℝ)..1, 2 * p u) - ∫ u in (0 : ℝ)..1, 2 * p u * Real.cos (2 * Real.pi * t * u) := by
      have heq : (fun u : ℝ => 2 * p u * (1 - Real.cos (2 * Real.pi * t * u))) =
          fun u => 2 * p u - 2 * p u * Real.cos (2 * Real.pi * t * u) := by ext u; ring
      have hc1 : Continuous (fun u : ℝ => 2 * p u) := hp_cont.const_mul 2
      have hc2 : Continuous (fun u : ℝ => 2 * p u * Real.cos (2 * Real.pi * t * u)) :=
        hc1.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      rw [heq, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
    linarith [hnorm_p]
  · -- (3) |radialB lawZ t| ≤ p 0 / (π * t) for all t > 0
    intro t ht
    have hseq' : ∀ n : ℕ,
        |∫ u in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), 2 * p u * Real.cos (2 * Real.pi * t * u)| ≤
          p (1 - 1 / (n + 3 : ℝ)) / (Real.pi * t) +
          2 * p (1 / (n + 3 : ℝ)) * (|Real.sin (2 * Real.pi * t * (1 / (n + 3 : ℝ)))| / (2 * Real.pi * t)) +
          (p (1 / (n + 3 : ℝ)) - p (1 - 1 / (n + 3 : ℝ))) / (Real.pi * t) := by
      intro n
      set ε : ℝ := 1 / (n + 3 : ℝ)
      have hε0 : 0 < ε := by positivity
      have hε1 : ε < 1 - ε := by
        have : (3 : ℝ) ≤ n + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have : ε ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) this
        linarith
      have h1ε : 1 - ε < 1 := by linarith
      rw [hibp t ht ε (1 - ε) hε0 hε1 h1ε]
      have h2pt : 0 < 2 * Real.pi * t := by positivity
      have hb1 : |2 * p (1 - ε) * (Real.sin (2 * Real.pi * t * (1 - ε)) / (2 * Real.pi * t))| ≤
          p (1 - ε) / (Real.pi * t) := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos two_pos, abs_of_nonneg (hp_nn _), abs_of_pos h2pt]
        have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.abs_sin_le_one (2 * Real.pi * t * (1 - ε))) h2pt.le)
          (mul_nonneg two_pos.le (hp_nn (1 - ε)))
        calc 2 * p (1 - ε) * (|Real.sin (2 * Real.pi * t * (1 - ε))| / (2 * Real.pi * t))
            ≤ 2 * p (1 - ε) * (1 / (2 * Real.pi * t)) := this
          _ = p (1 - ε) / (Real.pi * t) := by field_simp [ht.ne', Real.pi_ne_zero]
      have hb2 : |2 * p ε * (Real.sin (2 * Real.pi * t * ε) / (2 * Real.pi * t))| =
          2 * p ε * (|Real.sin (2 * Real.pi * t * ε)| / (2 * Real.pi * t)) := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos two_pos, abs_of_nonneg (hp_nn _), abs_of_pos h2pt]
      have hb3 : |∫ u in ε..(1 - ε), (-2 * p' u) * (Real.sin (2 * Real.pi * t * u) / (2 * Real.pi * t))| ≤
          (p ε - p (1 - ε)) / (Real.pi * t) := by
        have hint_negp : IntervalIntegrable (fun u => (-2 * p' u) / (2 * Real.pi * t)) volume ε (1 - ε) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hε1.le]
          exact ((continuousOn_const.mul
            (hp'_cont.mono fun x (hx : x ∈ Set.Icc ε (1 - ε)) => ⟨lt_of_lt_of_le hε0 hx.1, lt_of_le_of_lt hx.2 h1ε⟩)).div_const _)
        have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hε1.le
          (f := fun u => (-2 * p' u) * (Real.sin (2 * Real.pi * t * u) / (2 * Real.pi * t)))
        have hmono : (∫ u in ε..(1 - ε), |(-2 * p' u) * (Real.sin (2 * Real.pi * t * u) / (2 * Real.pi * t))|) ≤
            ∫ u in ε..(1 - ε), (-2 * p' u) / (2 * Real.pi * t) := by
          refine intervalIntegral.integral_mono_on hε1.le ?_ hint_negp ?_
          · refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le hε1.le]
            exact ((continuousOn_const.mul
              (hp'_cont.mono fun x (hx : x ∈ Set.Icc ε (1 - ε)) => ⟨lt_of_lt_of_le hε0 hx.1, lt_of_le_of_lt hx.2 h1ε⟩)).mul
              (by fun_prop : Continuous fun x : ℝ => Real.sin (2 * Real.pi * t * x) / (2 * Real.pi * t)).continuousOn).abs
          · intro u hu
            have hnp : 0 ≤ -2 * p' u := by
              have := hp'_nonpos u ⟨lt_of_lt_of_le hε0 hu.1, lt_of_le_of_lt hu.2 h1ε⟩; linarith
            rw [abs_mul, abs_of_nonneg hnp, abs_div, abs_of_pos h2pt]
            have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.abs_sin_le_one (2 * Real.pi * t * u)) h2pt.le) hnp
            simpa [div_eq_mul_inv] using this
        have hftc : (∫ u in ε..(1 - ε), (-2 * p' u) / (2 * Real.pi * t)) =
            (p ε - p (1 - ε)) / (Real.pi * t) := by
          have hF : ∀ x ∈ Set.uIcc ε (1 - ε),
              HasDerivAt (fun y => -2 * p y / (2 * Real.pi * t)) ((-2 * p' x) / (2 * Real.pi * t)) x := by
            intro x hx
            rw [Set.uIcc_of_le hε1.le] at hx
            exact ((hp_deriv x ⟨lt_of_lt_of_le hε0 hx.1, lt_of_le_of_lt hx.2 h1ε⟩).const_mul (-2)).div_const _
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_negp]
          field_simp [ht.ne', Real.pi_ne_zero]; ring
        linarith
      calc |2 * p (1 - ε) * (Real.sin (2 * Real.pi * t * (1 - ε)) / (2 * Real.pi * t)) -
              2 * p ε * (Real.sin (2 * Real.pi * t * ε) / (2 * Real.pi * t)) +
              ∫ u in ε..(1 - ε), (-2 * p' u) * (Real.sin (2 * Real.pi * t * u) / (2 * Real.pi * t))|
          ≤ |2 * p (1 - ε) * (Real.sin (2 * Real.pi * t * (1 - ε)) / (2 * Real.pi * t)) -
              2 * p ε * (Real.sin (2 * Real.pi * t * ε) / (2 * Real.pi * t))| +
            |∫ u in ε..(1 - ε), (-2 * p' u) * (Real.sin (2 * Real.pi * t * u) / (2 * Real.pi * t))| := abs_add_le _ _
        _ ≤ |2 * p (1 - ε) * (Real.sin (2 * Real.pi * t * (1 - ε)) / (2 * Real.pi * t))| +
            |2 * p ε * (Real.sin (2 * Real.pi * t * ε) / (2 * Real.pi * t))| +
            |∫ u in ε..(1 - ε), (-2 * p' u) * (Real.sin (2 * Real.pi * t * u) / (2 * Real.pi * t))| := by
            linarith [abs_sub (2 * p (1 - ε) * (Real.sin (2 * Real.pi * t * (1 - ε)) / (2 * Real.pi * t)))
              (2 * p ε * (Real.sin (2 * Real.pi * t * ε) / (2 * Real.pi * t)))]
        _ ≤ _ := by linarith
    have hε_tend : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1ε_tend : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hε_tend
    have hcont_rhs : Continuous (fun u : ℝ => 2 * p u * Real.cos (2 * Real.pi * t * u)) :=
      (hp_cont.const_mul 2).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hlim_lhs : Tendsto (fun n : ℕ =>
        |∫ u in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), 2 * p u * Real.cos (2 * Real.pi * t * u)|)
        atTop (𝓝 |radialB lawZ t|) := by
      rw [hB_eq t]
      have hprim := intervalIntegral.continuous_primitive (μ := volume) (fun a b => hcont_rhs.intervalIntegrable a b) 0
      have hsub := ((hprim.tendsto 1).comp h1ε_tend).sub ((hprim.tendsto 0).comp hε_tend)
      simp only [intervalIntegral.integral_same, sub_zero] at hsub
      have hcon : Tendsto (fun n : ℕ =>
          ∫ u in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), 2 * p u * Real.cos (2 * Real.pi * t * u))
          atTop (𝓝 (∫ u in (0 : ℝ)..1, 2 * p u * Real.cos (2 * Real.pi * t * u))) :=
        hsub.congr fun n => by
          dsimp only [Function.comp_apply]
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hcont_rhs.intervalIntegrable (μ := volume) 0 (1 / (n + 3 : ℝ)))
            (hcont_rhs.intervalIntegrable (μ := volume) (1 / (n + 3 : ℝ)) (1 - 1 / (n + 3 : ℝ)))
          linarith only [hadd]
      exact continuous_abs.continuousAt.tendsto.comp hcon
    have hlim_rhs : Tendsto (fun n : ℕ =>
        p (1 - 1 / (n + 3 : ℝ)) / (Real.pi * t) +
        2 * p (1 / (n + 3 : ℝ)) * (|Real.sin (2 * Real.pi * t * (1 / (n + 3 : ℝ)))| / (2 * Real.pi * t)) +
        (p (1 / (n + 3 : ℝ)) - p (1 - 1 / (n + 3 : ℝ))) / (Real.pi * t))
        atTop (𝓝 (p 0 / (Real.pi * t))) := by
      have hp1 : p 1 = 0 := hp_zero 1 (by simp)
      have ht1 : Tendsto (fun n : ℕ => p (1 - 1 / (n + 3 : ℝ))) atTop (𝓝 0) := by
        have := (hp_cont.tendsto 1).comp h1ε_tend
        rw [hp1] at this; exact this
      have ht2 : Tendsto (fun n : ℕ => p (1 / (n + 3 : ℝ))) atTop (𝓝 (p 0)) :=
        (hp_cont.tendsto 0).comp hε_tend
      have hs2 : Tendsto (fun n : ℕ => |Real.sin (2 * Real.pi * t * (1 / (n + 3 : ℝ)))| / (2 * Real.pi * t))
          atTop (𝓝 0) := by
        have h := ((by fun_prop : Continuous fun x : ℝ => |Real.sin (2 * Real.pi * t * x)| / (2 * Real.pi * t)).tendsto 0).comp hε_tend
        simp only [mul_zero, Real.sin_zero, abs_zero, zero_div] at h
        exact h
      have hcomb := ((ht1.div_const (Real.pi * t)).add ((ht2.const_mul 2).mul hs2)).add
        ((ht2.sub ht1).div_const (Real.pi * t))
      simpa using hcomb
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hseq')

private lemma radialB_global_bounds {lawZ : Measure E4}
    (hlaw : lawZ = unitBallProb ∨ lawZ = unitSphereProb) :
    (∀ t : ℝ, -(1 / Real.pi) ≤ radialB lawZ t) ∧
    (∀ t : ℝ, 0 < t → radialB lawZ t < 1) ∧
    ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ t : ℝ, 0 < t → |radialB lawZ t| ≤ C_dec / t := by
  rcases hlaw with rfl | rfl
  · have hp_cont : Continuous pBall := by
      have : pBall = fun u => cBall * (max 0 (1 - u ^ 2)) ^ (3 / 2 : ℝ) := by
        ext u; unfold pBall
        split_ifs with h
        · have : 0 ≤ 1 - u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
          rw [max_eq_right this]
        · have : 1 - u ^ 2 ≤ 0 := by have : 1 < |u| := not_le.mp h; nlinarith [sq_abs u, abs_nonneg u]
          rw [max_eq_left this, Real.zero_rpow (by norm_num), mul_zero]
      rw [this]
      exact (Continuous.rpow_const (continuous_const.max (by fun_prop))
        (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2))).const_mul cBall
    let p' : ℝ → ℝ := fun u => cBall * (-3 * u * Real.sqrt (1 - u ^ 2))
    have hres := radialB_global_of_density (Or.inl rfl) unitBallProb_map_coord0 hp_cont
      (fun u => by unfold pBall; split_ifs with h; exact mul_nonneg cBall_pos.le (Real.rpow_nonneg (by nlinarith [sq_abs u, abs_nonneg u]) _); rfl)
      (fun u => by simp [pBall])
      (fun u hu => by
        unfold pBall; split_ifs with h
        · have heq : |u| = 1 := le_antisymm h hu
          have : 1 - u ^ 2 = 0 := by rw [← sq_abs, heq]; norm_num
          rw [this, Real.zero_rpow (by norm_num), mul_zero]
        · rfl)
      (fun u hu => by
        have habs : |u| ≤ 1 := by rw [abs_of_pos hu.1]; exact hu.2.le
        simp only [pBall, habs, ↓reduceIte]
        exact mul_pos cBall_pos (Real.rpow_pos_of_pos (by nlinarith [hu.1, hu.2]) _))
      (fun u hu => by
        have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have heq : pBall =ᶠ[𝓝 u] fun x => cBall * (1 - x ^ 2) ^ (3 / 2 : ℝ) := by
          filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
          have habs : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2.le
          simp [pBall, habs]
        have hinner : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * u) u := by
          convert (hasDerivAt_pow 2 u).const_sub 1 using 1; ring
        have hrp := ((Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl h1u.ne')).comp u hinner).const_mul cBall
        refine (hrp.congr_of_eventuallyEq heq).congr_deriv ?_
        dsimp only [p']
        rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring)
      (by fun_prop : Continuous p').continuousOn
      (fun u hu => by
        dsimp only [p']
        have hrt : 0 ≤ Real.sqrt (1 - u ^ 2) := Real.sqrt_nonneg _
        have h1 : -3 * u * Real.sqrt (1 - u ^ 2) ≤ 0 := by nlinarith [hu.1]
        exact mul_nonpos_of_nonneg_of_nonpos cBall_pos.le h1)
    refine ⟨hres.1, hres.2.1, pBall 0 / Real.pi, ?_, fun t ht => ?_⟩
    · have : pBall 0 = cBall := by simp [pBall]
      rw [this]; exact div_pos cBall_pos Real.pi_pos
    · have := hres.2.2 t ht
      rwa [div_mul_eq_div_div] at this
  · have hp_cont : Continuous pSphere := by
      have : pSphere = fun u => (3 / 4 : ℝ) * cBall * Real.sqrt (1 - u ^ 2) := by
        ext u; unfold pSphere
        split_ifs with h
        · rfl
        · have : 1 - u ^ 2 ≤ 0 := by have : 1 < |u| := not_le.mp h; nlinarith [sq_abs u, abs_nonneg u]
          rw [Real.sqrt_eq_zero_of_nonpos this, mul_zero]
      rw [this]; fun_prop
    let p' : ℝ → ℝ := fun u => (3 / 4 : ℝ) * cBall * (-u / Real.sqrt (1 - u ^ 2))
    have hres := radialB_global_of_density (Or.inr rfl) unitSphereProb_map_coord0 (p' := p') hp_cont
      (fun u => by
        unfold pSphere; split_ifs
        · exact mul_nonneg (mul_nonneg (by norm_num) cBall_pos.le) (Real.sqrt_nonneg _)
        · rfl)
      (fun u => by simp [pSphere])
      (fun u hu => by
        unfold pSphere; split_ifs with h
        · have heq : |u| = 1 := le_antisymm h hu
          have : 1 - u ^ 2 = 0 := by rw [← sq_abs, heq]; norm_num
          rw [this, Real.sqrt_zero, mul_zero]
        · rfl)
      (fun u hu => by
        have habs : |u| ≤ 1 := by rw [abs_of_pos hu.1]; exact hu.2.le
        simp only [pSphere, habs, ↓reduceIte]
        exact mul_pos (mul_pos (by norm_num) cBall_pos) (Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2])))
      (fun u hu => by
        have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have heq : pSphere =ᶠ[𝓝 u] fun x => (3 / 4 : ℝ) * cBall * Real.sqrt (1 - x ^ 2) := by
          filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
          have habs : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2.le
          simp [pSphere, habs]
        have hinner : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * u) u := by
          convert (hasDerivAt_pow 2 u).const_sub 1 using 1; ring
        have hsq := ((Real.hasDerivAt_sqrt h1u.ne').comp u hinner).const_mul ((3 / 4 : ℝ) * cBall)
        refine (hsq.congr_of_eventuallyEq heq).congr_deriv ?_
        dsimp only [p']
        have hrt : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1u).ne'
        field_simp)
      (by
        intro u hu
        have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hrt : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1u).ne'
        have hc : ContinuousAt p' u :=
          continuousAt_const.mul (continuousAt_id.neg.div
            ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt) hrt)
        exact hc.continuousWithinAt)
      (fun u hu => by
        dsimp only [p']
        have hrt : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2])
        have hdiv : -u / Real.sqrt (1 - u ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) hrt.le
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) cBall_pos.le) hdiv)
    refine ⟨hres.1, hres.2.1, pSphere 0 / Real.pi, ?_, fun t ht => ?_⟩
    · have : pSphere 0 = (3 / 4 : ℝ) * cBall := by simp [pSphere]
      rw [this]; exact div_pos (mul_pos (by norm_num) cBall_pos) Real.pi_pos
    · have := hres.2.2 t ht
      rwa [div_mul_eq_div_div] at this

/-! ## 4. Derivatives and Taylor Bounds for `radialB` and `shellM (t • e₀)` -/

private def radialB' (lawZ : Measure E4) (t : ℝ) : ℝ :=
  ∫ z : E4, -(2 * Real.pi * z 0) * Real.sin (2 * Real.pi * t * z 0) ∂lawZ

private def radialB'' (lawZ : Measure E4) (t : ℝ) : ℝ :=
  ∫ z : E4, -(4 * Real.pi ^ 2 * (z 0) ^ 2) * Real.cos (2 * Real.pi * t * z 0) ∂lawZ

private lemma hasDerivAt_radialB {lawZ : Measure E4}
    (hlaw : lawZ = unitBallProb ∨ lawZ = unitSphereProb) (t : ℝ) :
    HasDerivAt (radialB lawZ) (radialB' lawZ t) t := by
  obtain ⟨hprob, _, hae⟩ := lawZ_props hlaw
  let F : ℝ → E4 → ℝ := fun s z => Real.cos (2 * Real.pi * s * z 0)
  let F' : ℝ → E4 → ℝ := fun s z => -(2 * Real.pi * z 0) * Real.sin (2 * Real.pi * s * z 0)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t one_pos)
    (F := F) (F' := F') (bound := fun _ => 2 * Real.pi)
    (Eventually.of_forall fun s =>
      (Real.continuous_cos.comp (continuous_const.mul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)))).aestronglyMeasurable)
    (Integrable.of_bound (Real.continuous_cos.comp
      (continuous_const.mul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)))).aestronglyMeasurable 1
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
    ((continuous_const.mul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _))).neg.mul
      (Real.continuous_sin.comp (continuous_const.mul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _))))).aestronglyMeasurable
    (by
      filter_upwards [hae] with z hz s _
      have hz0 : |z 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0 : |z 0| ≤ ‖z‖).trans hz
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
      have h1 : |z 0| * |Real.sin (2 * Real.pi * s * z 0)| ≤ 1 := by
        nlinarith [abs_nonneg (z 0), Real.abs_sin_le_one (2 * Real.pi * s * z 0), abs_nonneg (Real.sin (2 * Real.pi * s * z 0))]
      nlinarith [Real.pi_pos])
    (integrable_const (2 * Real.pi))
    (ae_of_all _ fun z s _ => by
      have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * x * z 0) (2 * Real.pi * z 0) s := by
        convert ((hasDerivAt_id' s).const_mul (2 * Real.pi)).mul_const (z 0) using 1; ring
      have hc : HasDerivAt (fun x : ℝ => Real.cos (2 * Real.pi * x * z 0))
          (-Real.sin (2 * Real.pi * s * z 0) * (2 * Real.pi * z 0)) s := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_cos (2 * Real.pi * s * z 0)).comp s hlin
      convert hc using 1; ring)
  exact hres.2

private lemma hasDerivAt_radialB' {lawZ : Measure E4}
    (hlaw : lawZ = unitBallProb ∨ lawZ = unitSphereProb) (t : ℝ) :
    HasDerivAt (radialB' lawZ) (radialB'' lawZ t) t := by
  obtain ⟨hprob, _, hae⟩ := lawZ_props hlaw
  let F : ℝ → E4 → ℝ := fun s z => -(2 * Real.pi * z 0) * Real.sin (2 * Real.pi * s * z 0)
  let F' : ℝ → E4 → ℝ := fun s z => -(4 * Real.pi ^ 2 * (z 0) ^ 2) * Real.cos (2 * Real.pi * s * z 0)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t one_pos)
    (F := F) (F' := F') (bound := fun _ => 4 * Real.pi ^ 2)
    (Eventually.of_forall fun s =>
      ((continuous_const.mul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _))).neg.mul
        (Real.continuous_sin.comp (continuous_const.mul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _))))).aestronglyMeasurable)
    (Integrable.of_bound ((continuous_const.mul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _))).neg.mul
        (Real.continuous_sin.comp (continuous_const.mul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _))))).aestronglyMeasurable
      (2 * Real.pi) (by
        filter_upwards [hae] with z hz
        have hz0 : |z 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0 : |z 0| ≤ ‖z‖).trans hz
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
        have hprod : |z 0| * |Real.sin (2 * Real.pi * t * z 0)| ≤ 1 := by
          nlinarith [abs_nonneg (z 0), Real.abs_sin_le_one (2 * Real.pi * t * z 0), abs_nonneg (Real.sin (2 * Real.pi * t * z 0))]
        nlinarith [Real.pi_pos]))
    (((continuous_const.mul ((continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)).pow 2)).neg).mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _))))).aestronglyMeasurable
    (by
      filter_upwards [hae] with z hz s _
      have hz0 : (z 0) ^ 2 ≤ 1 := by
        have h1 : |z 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0 : |z 0| ≤ ‖z‖).trans hz
        rw [← sq_abs]; nlinarith [abs_nonneg (z 0)]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (sq_nonneg Real.pi), abs_of_nonneg (sq_nonneg (z 0))]
      have h1 : (z 0) ^ 2 * |Real.cos (2 * Real.pi * s * z 0)| ≤ 1 := by
        nlinarith [sq_nonneg (z 0), Real.abs_cos_le_one (2 * Real.pi * s * z 0), abs_nonneg (Real.cos (2 * Real.pi * s * z 0))]
      nlinarith [sq_nonneg Real.pi])
    (integrable_const (4 * Real.pi ^ 2))
    (ae_of_all _ fun z s _ => by
      have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * x * z 0) (2 * Real.pi * z 0) s := by
        convert ((hasDerivAt_id' s).const_mul (2 * Real.pi)).mul_const (z 0) using 1; ring
      have hs : HasDerivAt (fun x : ℝ => Real.sin (2 * Real.pi * x * z 0))
          (Real.cos (2 * Real.pi * s * z 0) * (2 * Real.pi * z 0)) s := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_sin (2 * Real.pi * s * z 0)).comp s hlin
      convert hs.const_mul (-(2 * Real.pi * z 0)) using 1; ring)
  exact hres.2

private lemma radialB_taylor {lawZ : Measure E4}
    (hlaw : lawZ = unitBallProb ∨ lawZ = unitSphereProb) (t : ℝ) :
    |radialB lawZ t - (1 - 2 * Real.pi ^ 2 * coordSecondMoment lawZ * t ^ 2)| ≤
      (2 / 3 : ℝ) * Real.pi ^ 4 * t ^ 4 ∧
    |radialB' lawZ t - (-(4 * Real.pi ^ 2 * coordSecondMoment lawZ * t))| ≤
      (8 / 3 : ℝ) * Real.pi ^ 4 * |t| ^ 3 ∧
    |radialB'' lawZ t - (-(4 * Real.pi ^ 2 * coordSecondMoment lawZ))| ≤
      8 * Real.pi ^ 4 * t ^ 2 := by
  obtain ⟨hprob, _, hae⟩ := lawZ_props hlaw
  have hint_z2 : Integrable (fun z : E4 => (z 0) ^ 2) lawZ := by
    refine Integrable.of_bound ((continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)).pow 2).aestronglyMeasurable 1 ?_
    filter_upwards [hae] with z hz
    have h1 : |z 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0 : |z 0| ≤ ‖z‖).trans hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith [abs_nonneg (z 0)]
  refine ⟨?_, ?_, ?_⟩
  · have hlin : 1 - 2 * Real.pi ^ 2 * coordSecondMoment lawZ * t ^ 2 =
        ∫ z : E4, (1 - (2 * Real.pi * t * z 0) ^ 2 / 2) ∂lawZ := by
      have heq : (fun z : E4 => 1 - (2 * Real.pi * t * z 0) ^ 2 / 2) =
          fun z => 1 - (2 * Real.pi ^ 2 * t ^ 2) * (z 0) ^ 2 := by ext z; ring
      rw [heq, integral_sub (integrable_const 1) (hint_z2.const_mul _), integral_const_mul]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, coordSecondMoment]; ring
    rw [radialB, hlin, ← integral_sub]
    · calc |∫ z, (Real.cos (2 * Real.pi * t * z 0) - (1 - (2 * Real.pi * t * z 0) ^ 2 / 2)) ∂lawZ|
          ≤ ∫ z, |Real.cos (2 * Real.pi * t * z 0) - (1 - (2 * Real.pi * t * z 0) ^ 2 / 2)| ∂lawZ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _z, ((2 / 3 : ℝ) * Real.pi ^ 4 * t ^ 4) ∂lawZ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
              (integrable_const _) ?_
            filter_upwards [hae] with z hz
            have hz0 : |z 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0 : |z 0| ≤ ‖z‖).trans hz
            have hz4 : (z 0) ^ 4 ≤ 1 := by
              have h2 : (z 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0)]
              nlinarith [sq_nonneg (z 0)]
            have hlb := cos_ge_one_sub_sq_div_two_s3 (2 * Real.pi * t * z 0)
            have hub := cos_le_one_sub_sq_add_four_s3 (2 * Real.pi * t * z 0)
            rw [abs_of_nonneg (by linarith)]
            have hpow : (2 * Real.pi * t * z 0) ^ 4 / 24 = (2 / 3 : ℝ) * Real.pi ^ 4 * t ^ 4 * (z 0) ^ 4 := by ring
            have : (2 / 3 : ℝ) * Real.pi ^ 4 * t ^ 4 * (z 0) ^ 4 ≤ (2 / 3 : ℝ) * Real.pi ^ 4 * t ^ 4 * 1 :=
              mul_le_mul_of_nonneg_left hz4 (by positivity)
            linarith
        _ = (2 / 3 : ℝ) * Real.pi ^ 4 * t ^ 4 := by simp
    · exact Integrable.of_bound (Real.continuous_cos.comp
        (continuous_const.mul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)))).aestronglyMeasurable 1
        (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    · have : (fun z : E4 => 1 - (2 * Real.pi * t * z 0) ^ 2 / 2) =
          fun z => 1 - (2 * Real.pi ^ 2 * t ^ 2) * (z 0) ^ 2 := by ext z; ring
      rw [this]; exact (integrable_const 1).sub (hint_z2.const_mul _)
  · have hlin : -(4 * Real.pi ^ 2 * coordSecondMoment lawZ * t) =
        ∫ z : E4, -(2 * Real.pi * z 0) * (2 * Real.pi * t * z 0) ∂lawZ := by
      have heq : (fun z : E4 => -(2 * Real.pi * z 0) * (2 * Real.pi * t * z 0)) =
          fun z => -(4 * Real.pi ^ 2 * t) * (z 0) ^ 2 := by ext z; ring
      rw [heq, integral_const_mul]; simp only [coordSecondMoment]; ring
    rw [radialB', hlin, ← integral_sub]
    · calc |∫ z, (-(2 * Real.pi * z 0) * Real.sin (2 * Real.pi * t * z 0) -
              -(2 * Real.pi * z 0) * (2 * Real.pi * t * z 0)) ∂lawZ|
          ≤ ∫ z, |-(2 * Real.pi * z 0) * (Real.sin (2 * Real.pi * t * z 0) - 2 * Real.pi * t * z 0)| ∂lawZ := by
            have heq : (fun z : E4 => -(2 * Real.pi * z 0) * Real.sin (2 * Real.pi * t * z 0) -
                -(2 * Real.pi * z 0) * (2 * Real.pi * t * z 0)) =
                fun z => -(2 * Real.pi * z 0) * (Real.sin (2 * Real.pi * t * z 0) - 2 * Real.pi * t * z 0) := by
              ext z; ring
            rw [heq]; exact abs_integral_le_integral_abs
        _ ≤ ∫ _z, ((8 / 3 : ℝ) * Real.pi ^ 4 * |t| ^ 3) ∂lawZ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
              (integrable_const _) ?_
            filter_upwards [hae] with z hz
            have hz0 : |z 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0 : |z 0| ≤ ‖z‖).trans hz
            have hz4 : |z 0| ^ 4 ≤ 1 := by
              have h2 : |z 0| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (z 0)]
              nlinarith [sq_nonneg |z 0|]
            rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
            have hsin := abs_sin_sub_self_le (2 * Real.pi * t * z 0)
            have hcube : |2 * Real.pi * t * z 0| ^ 3 / 6 = (4 / 3 : ℝ) * Real.pi ^ 3 * |t| ^ 3 * |z 0| ^ 3 := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]; ring
            rw [hcube] at hsin
            have h1 := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ 2 * Real.pi * |z 0|)
            have h2 : 2 * Real.pi * |z 0| * ((4 / 3 : ℝ) * Real.pi ^ 3 * |t| ^ 3 * |z 0| ^ 3) =
                (8 / 3 : ℝ) * Real.pi ^ 4 * |t| ^ 3 * |z 0| ^ 4 := by ring
            have h3 : (8 / 3 : ℝ) * Real.pi ^ 4 * |t| ^ 3 * |z 0| ^ 4 ≤
                (8 / 3 : ℝ) * Real.pi ^ 4 * |t| ^ 3 * 1 :=
              mul_le_mul_of_nonneg_left hz4 (by positivity)
            linarith
        _ = (8 / 3 : ℝ) * Real.pi ^ 4 * |t| ^ 3 := by simp
    · refine Integrable.of_bound ((continuous_const.mul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _))).neg.mul
        (Real.continuous_sin.comp (continuous_const.mul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _))))).aestronglyMeasurable
        (2 * Real.pi) ?_
      filter_upwards [hae] with z hz
      have hz0 : |z 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0 : |z 0| ≤ ‖z‖).trans hz
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
      have hprod : |z 0| * |Real.sin (2 * Real.pi * t * z 0)| ≤ 1 := by
        nlinarith [abs_nonneg (z 0), Real.abs_sin_le_one (2 * Real.pi * t * z 0), abs_nonneg (Real.sin (2 * Real.pi * t * z 0))]
      nlinarith [Real.pi_pos]
    · have heq : (fun z : E4 => -(2 * Real.pi * z 0) * (2 * Real.pi * t * z 0)) =
          fun z => -(4 * Real.pi ^ 2 * t) * (z 0) ^ 2 := by ext z; ring
      rw [heq]; exact hint_z2.const_mul _
  · have hlin : -(4 * Real.pi ^ 2 * coordSecondMoment lawZ) =
        ∫ z : E4, -(4 * Real.pi ^ 2 * (z 0) ^ 2) ∂lawZ := by
      have heq : (fun z : E4 => -(4 * Real.pi ^ 2 * (z 0) ^ 2)) =
          fun z => -(4 * Real.pi ^ 2) * (z 0) ^ 2 := by ext z; ring
      rw [heq, integral_const_mul]; simp only [coordSecondMoment]; ring
    rw [radialB'', hlin, ← integral_sub]
    · calc |∫ z, (-(4 * Real.pi ^ 2 * (z 0) ^ 2) * Real.cos (2 * Real.pi * t * z 0) -
              -(4 * Real.pi ^ 2 * (z 0) ^ 2)) ∂lawZ|
          ≤ ∫ z, |(4 * Real.pi ^ 2 * (z 0) ^ 2) * (1 - Real.cos (2 * Real.pi * t * z 0))| ∂lawZ := by
            have heq : (fun z : E4 => -(4 * Real.pi ^ 2 * (z 0) ^ 2) * Real.cos (2 * Real.pi * t * z 0) -
                -(4 * Real.pi ^ 2 * (z 0) ^ 2)) =
                fun z => (4 * Real.pi ^ 2 * (z 0) ^ 2) * (1 - Real.cos (2 * Real.pi * t * z 0)) := by
              ext z; ring
            rw [heq]; exact abs_integral_le_integral_abs
        _ ≤ ∫ _z, (8 * Real.pi ^ 4 * t ^ 2) ∂lawZ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
              (integrable_const _) ?_
            filter_upwards [hae] with z hz
            have hz0 : |z 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0 : |z 0| ≤ ‖z‖).trans hz
            have hz4 : (z 0) ^ 4 ≤ 1 := by
              have h2 : (z 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0)]
              nlinarith [sq_nonneg (z 0)]
            have h1c : |1 - Real.cos (2 * Real.pi * t * z 0)| ≤ (2 * Real.pi * t * z 0) ^ 2 / 2 := by
              have hl := cos_ge_one_sub_sq_div_two_s3 (2 * Real.pi * t * z 0)
              have hu := Real.cos_le_one (2 * Real.pi * t * z 0)
              rw [abs_of_nonneg (by linarith)]; linarith
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ 2 * (z 0) ^ 2)]
            have h1 := mul_le_mul_of_nonneg_left h1c (by positivity : 0 ≤ 4 * Real.pi ^ 2 * (z 0) ^ 2)
            have h2 : 4 * Real.pi ^ 2 * (z 0) ^ 2 * ((2 * Real.pi * t * z 0) ^ 2 / 2) =
                8 * Real.pi ^ 4 * t ^ 2 * (z 0) ^ 4 := by ring
            have h3 : 8 * Real.pi ^ 4 * t ^ 2 * (z 0) ^ 4 ≤ 8 * Real.pi ^ 4 * t ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hz4 (by positivity)
            linarith
        _ = 8 * Real.pi ^ 4 * t ^ 2 := by simp
    · refine Integrable.of_bound (((continuous_const.mul ((continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)).pow 2)).neg).mul
        (Real.continuous_cos.comp (continuous_const.mul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _))))).aestronglyMeasurable
        (4 * Real.pi ^ 2) ?_
      filter_upwards [hae] with z hz
      have hz0 : (z 0) ^ 2 ≤ 1 := by
        have h1 : |z 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0 : |z 0| ≤ ‖z‖).trans hz
        rw [← sq_abs]; nlinarith [abs_nonneg (z 0)]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ 2 * (z 0) ^ 2)]
      have hprod : (z 0) ^ 2 * |Real.cos (2 * Real.pi * t * z 0)| ≤ 1 := by
        nlinarith [sq_nonneg (z 0), Real.abs_cos_le_one (2 * Real.pi * t * z 0), abs_nonneg (Real.cos (2 * Real.pi * t * z 0))]
      nlinarith [sq_nonneg Real.pi]
    · have heq : (fun z : E4 => -(4 * Real.pi ^ 2 * (z 0) ^ 2)) =
          fun z => -(4 * Real.pi ^ 2) * (z 0) ^ 2 := by ext z; ring
      rw [heq]; exact hint_z2.const_mul _

/-! ## 5. Convolution Formula and Exact Polar-Angle Minimizer on `s(r) • U` -/

private lemma isProbabilityMeasure_thickenedShell {lawZ : Measure E4}
    (hlaw : lawZ = unitBallProb ∨ lawZ = unitSphereProb) (r : ℝ) :
    IsProbabilityMeasure (thickenedShell lawZ r) := by
  obtain ⟨hprobZ, _, _⟩ := lawZ_props hlaw
  haveI := uniformShell_isEvenProb.1
  haveI : IsProbabilityMeasure (lawZ.map (fun z : E4 => r • z)) :=
    ⟨by rw [Measure.map_apply (measurable_const_smul r) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  unfold thickenedShell
  infer_instance

private lemma fourierCos_thickenedShell {lawZ : Measure E4}
    (hlaw : lawZ = unitBallProb ∨ lawZ = unitSphereProb) (r : ℝ) (x : E4) :
    fourierCos (thickenedShell lawZ r) x = shellM x * radialB lawZ (r * ‖x‖) := by
  obtain ⟨hprobZ, hmpZ, _⟩ := lawZ_props hlaw
  haveI := uniformShell_isEvenProb.1
  let ν : Measure E4 := lawZ.map (fun z : E4 => r • z)
  haveI : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply (measurable_const_smul r) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν_even : ν.map (fun y => -y) = ν := by
    rw [Measure.map_map measurable_neg (measurable_const_smul r)]
    have hcomm : (fun y : E4 => -y) ∘ (fun z : E4 => r • z) =
        (fun z : E4 => r • z) ∘ (LinearIsometryEquiv.neg ℝ : E4 → E4) := by ext z; simp
    rw [hcomm, ← Measure.map_map (measurable_const_smul r) (LinearIsometryEquiv.neg ℝ).continuous.measurable,
      (hmpZ (LinearIsometryEquiv.neg ℝ)).map_eq]
  rw [fourierCos, thickenedShell, Measure.conv]
  have hcont_add : Continuous (fun p : E4 × E4 => Real.cos (2 * Real.pi * ⟪x, p.1 + p.2⟫_ℝ)) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner (continuous_fst.add continuous_snd)))
  rw [integral_map continuous_add.measurable.aemeasurable
    (f := fun y : E4 => Real.cos (2 * Real.pi * ⟪x, y⟫_ℝ))
    (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable]
  have hint_prod : Integrable (fun p : E4 × E4 => Real.cos (2 * Real.pi * ⟪x, p.1 + p.2⟫_ℝ))
      (uniformShell.prod ν) :=
    Integrable.of_bound hcont_add.aestronglyMeasurable 1
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [integral_prod _ hint_prod]
  have hsin_zero : ∫ y : E4, Real.sin (2 * Real.pi * ⟪x, y⟫_ℝ) ∂ν = 0 := by
    have hcomp := integral_map measurable_neg.aemeasurable
      (f := fun y : E4 => Real.sin (2 * Real.pi * ⟪x, y⟫_ℝ))
      (Real.continuous_sin.comp (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable
      (μ := ν)
    rw [hν_even] at hcomp
    have hneg : ∫ y : E4, Real.sin (2 * Real.pi * ⟪x, -y⟫_ℝ) ∂ν =
        -(∫ y : E4, Real.sin (2 * Real.pi * ⟪x, y⟫_ℝ) ∂ν) := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only; rw [inner_neg_right, mul_neg, Real.sin_neg]
    linarith
  have hinner : ∀ u : E4,
      (∫ y : E4, Real.cos (2 * Real.pi * ⟪x, u + y⟫_ℝ) ∂ν) =
        Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ) * fourierCos ν x := by
    intro u
    have hrew : (fun y : E4 => Real.cos (2 * Real.pi * ⟪x, u + y⟫_ℝ)) =
        fun y => Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ) * Real.cos (2 * Real.pi * ⟪x, y⟫_ℝ) -
          Real.sin (2 * Real.pi * ⟪x, u⟫_ℝ) * Real.sin (2 * Real.pi * ⟪x, y⟫_ℝ) := by
      ext y; rw [inner_add_right, mul_add, Real.cos_add]
    rw [hrew, integral_sub, integral_const_mul, integral_const_mul, hsin_zero, mul_zero, sub_zero]
    · rfl
    · exact (Integrable.of_bound (Real.continuous_cos.comp
        (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable 1
        (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).const_mul _
    · exact (Integrable.of_bound (Real.continuous_sin.comp
        (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable 1
        (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).const_mul _
  simp_rw [hinner]
  rw [integral_mul_const]
  have hfc_unif : (∫ u : E4, Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ) ∂uniformShell) = shellM x :=
    fourierCos_uniformShell x
  have hfc_ν : fourierCos ν x = radialB lawZ (r * ‖x‖) := by
    rw [fourierCos]
    dsimp only [ν]
    rw [integral_map (measurable_const_smul r).aemeasurable
      (f := fun y : E4 => Real.cos (2 * Real.pi * ⟪x, y⟫_ℝ))
      (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable]
    have heq : (∫ z : E4, Real.cos (2 * Real.pi * ⟪x, r • z⟫_ℝ) ∂lawZ) = fourierCos lawZ (r • x) := by
      rw [fourierCos]; refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only; rw [real_inner_smul_right, real_inner_smul_left]
    rw [heq, fourierCos_lawZ_eq_radialB hlaw (r • x), norm_smul, Real.norm_eq_abs]
    by_cases hr : 0 ≤ r
    · rw [abs_of_nonneg hr]
    · rw [abs_of_neg (not_le.mp hr), neg_mul]
      simp only [radialB]; refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only; rw [show 2 * Real.pi * -(r * ‖x‖) * z 0 = -(2 * Real.pi * (r * ‖x‖) * z 0) by ring, Real.cos_neg]
  rw [hfc_unif, hfc_ν]

private lemma integral_weightOf_thickenedShell {lawZ : Measure E4}
    (hlaw : lawZ = unitBallProb ∨ lawZ = unitSphereProb) (r : ℝ)
    (lam : Measure E4) [IsProbabilityMeasure lam] :
    (∫ ξ : E4, weightOf lam ξ ∂thickenedShell lawZ r) =
      1 / 4 + (3 / 4 : ℝ) * ∫ x : E4, shellM x * radialB lawZ (r * ‖x‖) ∂lam := by
  haveI := isProbabilityMeasure_thickenedShell hlaw r
  have hcont : Continuous (fun p : E4 × E4 => Real.cos (2 * Real.pi * ⟪p.1, p.2⟫_ℝ)) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_fst.inner continuous_snd))
  have hint_prod : Integrable (fun p : E4 × E4 => Real.cos (2 * Real.pi * ⟪p.1, p.2⟫_ℝ))
      ((thickenedShell lawZ r).prod lam) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hswap : (∫ ξ : E4, fourierCos lam ξ ∂thickenedShell lawZ r) =
      ∫ x : E4, shellM x * radialB lawZ (r * ‖x‖) ∂lam := by
    calc (∫ ξ : E4, fourierCos lam ξ ∂thickenedShell lawZ r)
        = ∫ ξ : E4, ∫ x : E4, Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) ∂lam ∂thickenedShell lawZ r := rfl
      _ = ∫ x : E4, ∫ ξ : E4, Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) ∂thickenedShell lawZ r ∂lam :=
          integral_integral_swap hint_prod
      _ = ∫ x : E4, fourierCos (thickenedShell lawZ r) x ∂lam := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          rw [fourierCos]
          refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
          dsimp only; rw [real_inner_comm]
      _ = ∫ x : E4, shellM x * radialB lawZ (r * ‖x‖) ∂lam := by
          refine integral_congr_ae (ae_of_all _ fun x => fourierCos_thickenedShell hlaw r x)
  have hrew : (fun ξ : E4 => weightOf lam ξ) = fun ξ => 1 / 4 + (3 / 4 : ℝ) * fourierCos lam ξ := by
    ext ξ; unfold weightOf; ring
  have hint_fc : Integrable (fourierCos lam) (thickenedShell lawZ r) :=
    Integrable.of_bound fourierCos_continuous.aestronglyMeasurable 1
      (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact fourierCos_abs_le_one ξ)
  rw [hrew, integral_add (integrable_const _) (hint_fc.const_mul _), integral_const_mul, hswap]
  simp

private def m1 (t : ℝ) : ℝ := (Real.cos (Real.pi * t) ^ 2 + 4 * Real.cos (Real.pi * t) + 1) / 6

private def m1' (t : ℝ) : ℝ := -(Real.pi / 3) * Real.sin (Real.pi * t) * (Real.cos (Real.pi * t) + 2)

private def m1'' (t : ℝ) : ℝ :=
  -(Real.pi ^ 2 / 3) * (Real.cos (Real.pi * t) * (Real.cos (Real.pi * t) + 2) - Real.sin (Real.pi * t) ^ 2)

private lemma shellM_smul_stdBasis (t : ℝ) : shellM (t • stdBasis 0) = m1 t := by
  rw [shellM_product_formula, Fin.sum_univ_four, Fin.prod_univ_four, m1]
  have h0 : (t • stdBasis 0) 0 = t := by simp [stdBasis]
  have h1 : (t • stdBasis 0) 1 = 0 := by simp [stdBasis]
  have h2 : (t • stdBasis 0) 2 = 0 := by simp [stdBasis]
  have h3 : (t • stdBasis 0) 3 = 0 := by simp [stdBasis]
  rw [h0, h1, h2, h3]
  simp only [mul_zero, Real.cos_zero, one_pow, mul_one]
  ring

private lemma hasDerivAt_m1 (t : ℝ) : HasDerivAt m1 (m1' t) t := by
  have hc : HasDerivAt (fun x : ℝ => Real.cos (Real.pi * x)) (-Real.sin (Real.pi * t) * Real.pi) t := by
    have h1 : HasDerivAt (fun x : ℝ => Real.cos (Real.pi * x)) (-Real.sin (Real.pi * t) * (Real.pi * 1)) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_cos (Real.pi * t)).comp t ((hasDerivAt_id' t).const_mul Real.pi)
    convert h1 using 1; ring
  have hsq : HasDerivAt (fun x : ℝ => Real.cos (Real.pi * x) ^ 2)
      (2 * Real.cos (Real.pi * t) * (-Real.sin (Real.pi * t) * Real.pi)) t := by
    convert hc.pow 2 using 1; ring
  have hsum : HasDerivAt m1
      ((2 * Real.cos (Real.pi * t) * (-Real.sin (Real.pi * t) * Real.pi) +
        4 * (-Real.sin (Real.pi * t) * Real.pi)) / 6) t :=
    ((hsq.add (hc.const_mul 4)).add_const 1).div_const 6
  refine hsum.congr_deriv ?_
  unfold m1'; ring

private lemma hasDerivAt_m1' (t : ℝ) : HasDerivAt m1' (m1'' t) t := by
  have hc : HasDerivAt (fun x : ℝ => Real.cos (Real.pi * x)) (-Real.sin (Real.pi * t) * Real.pi) t := by
    have h1 : HasDerivAt (fun x : ℝ => Real.cos (Real.pi * x)) (-Real.sin (Real.pi * t) * (Real.pi * 1)) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_cos (Real.pi * t)).comp t ((hasDerivAt_id' t).const_mul Real.pi)
    convert h1 using 1; ring
  have hs : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x)) (Real.cos (Real.pi * t) * Real.pi) t := by
    have h1 : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x)) (Real.cos (Real.pi * t) * (Real.pi * 1)) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id' t).const_mul Real.pi)
    convert h1 using 1; ring
  have hmul : HasDerivAt m1'
      (-(Real.pi / 3) * (Real.cos (Real.pi * t) * Real.pi) * (Real.cos (Real.pi * t) + 2) +
        (-(Real.pi / 3) * Real.sin (Real.pi * t)) * (-Real.sin (Real.pi * t) * Real.pi)) t :=
    (hs.const_mul (-(Real.pi / 3))).mul (hc.add_const 2)
  refine hmul.congr_deriv ?_
  unfold m1''; ring

/-- Polar-angle strict minimality near `stdBasis 0`: on `ball (stdBasis 0) (1/24)`,
`shellM x ≥ shellM (‖x‖ • stdBasis 0) + (π² / 36) (‖x‖² - (x 0)²)`. -/
private lemma shellM_ge_radial_near_stdBasis {x : E4} (hx : dist x (stdBasis 0) < 1 / 24) :
    shellM (‖x‖ • stdBasis 0) + (Real.pi ^ 2 / 36) * (‖x‖ ^ 2 - (x 0) ^ 2) ≤ shellM x := by
  have hdiff : ‖x - stdBasis 0‖ < 1 / 24 := by simpa [dist_eq_norm] using hx
  have hx0_abs : |x 0 - 1| < 1 / 24 := by
    have h1 : |x 0 - 1| ≤ ‖x - stdBasis 0‖ := by
      have := PiLp.norm_apply_le (x - stdBasis 0) 0
      simpa [Real.norm_eq_abs, stdBasis] using this
    exact lt_of_le_of_lt h1 hdiff
  have hx0_lo : 23 / 24 < x 0 := by linarith [(abs_lt.mp hx0_abs).1]
  have hx0_hi : x 0 < 25 / 24 := by linarith [(abs_lt.mp hx0_abs).2]
  have ht_abs : |‖x‖ - 1| < 1 / 24 := by
    have h1 : |‖x‖ - ‖stdBasis 0‖| ≤ ‖x - stdBasis 0‖ := abs_norm_sub_norm_le x (stdBasis 0)
    rw [norm_stdBasis] at h1
    exact lt_of_le_of_lt h1 hdiff
  have ht_lo : 23 / 24 < ‖x‖ := by linarith [(abs_lt.mp ht_abs).1]
  have ht_hi : ‖x‖ < 25 / 24 := by linarith [(abs_lt.mp ht_abs).2]
  have hxj_abs : ∀ j : Fin 4, j ≠ 0 → |x j| < 1 / 24 := by
    intro j hj
    have h1 : |x j| ≤ ‖x - stdBasis 0‖ := by
      have := PiLp.norm_apply_le (x - stdBasis 0) j
      simpa [Real.norm_eq_abs, stdBasis, hj] using this
    exact lt_of_le_of_lt h1 hdiff
  set c0 := Real.cos (Real.pi * x 0)
  set c1 := Real.cos (Real.pi * x 1)
  set c2 := Real.cos (Real.pi * x 2)
  set c3 := Real.cos (Real.pi * x 3)
  have hc0_le : c0 ≤ -(11 / 12 : ℝ) := by
    have hpi_eq : Real.pi * x 0 = Real.pi * (x 0 - 1) + Real.pi := by ring
    have harg : |Real.pi * (x 0 - 1)| ≤ 1 / 6 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_lt_four, abs_nonneg (x 0 - 1)]
    have hcos := cos_ge_one_sub_sq_div_two_s3 (Real.pi * (x 0 - 1))
    have hsq : (Real.pi * (x 0 - 1)) ^ 2 ≤ 1 / 36 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.pi * (x 0 - 1))]
    dsimp only [c0]; rw [hpi_eq, Real.cos_add_pi]; linarith
  have hcj_bounds : ∀ j : Fin 4, j ≠ 0 →
      (11 / 12 : ℝ) ≤ Real.cos (Real.pi * x j) ∧
      (5 / 12 : ℝ) * Real.pi ^ 2 * (x j) ^ 2 ≤ 1 - Real.cos (Real.pi * x j) := by
    intro j hj
    have harg : |Real.pi * x j| ≤ 1 / 6 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_lt_four, hxj_abs j hj, abs_nonneg (x j)]
    have hsq : (Real.pi * x j) ^ 2 ≤ 1 / 36 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.pi * x j)]
    have h1 := cos_ge_one_sub_sq_div_two_s3 (Real.pi * x j)
    have h2 := cos_le_one_sub_sq_add_four_s3 (Real.pi * x j)
    have h4 : (Real.pi * x j) ^ 4 ≤ (1 / 36 : ℝ) * (Real.pi * x j) ^ 2 := by
      have : (Real.pi * x j) ^ 4 = (Real.pi * x j) ^ 2 * (Real.pi * x j) ^ 2 := by ring
      nlinarith [sq_nonneg (Real.pi * x j)]
    constructor
    · linarith
    · have : (Real.pi * x j) ^ 2 = Real.pi ^ 2 * (x j) ^ 2 := by ring
      linarith
  have ⟨hc1_lo, hc1_gap⟩ := hcj_bounds 1 (by decide)
  have ⟨hc2_lo, hc2_gap⟩ := hcj_bounds 2 (by decide)
  have ⟨hc3_lo, hc3_gap⟩ := hcj_bounds 3 (by decide)
  have hd1 : 0 ≤ 1 - c1 := sub_nonneg.mpr (Real.cos_le_one _)
  have hd2 : 0 ≤ 1 - c2 := sub_nonneg.mpr (Real.cos_le_one _)
  have hd3 : 0 ≤ 1 - c3 := sub_nonneg.mpr (Real.cos_le_one _)
  have hstep1 : (5 / 72 : ℝ) * Real.pi ^ 2 * (‖x‖ ^ 2 - (x 0) ^ 2) ≤
      shellM x - shellM (x 0 • stdBasis 0) := by
    have hdiff_M : 6 * (shellM x - shellM (x 0 • stdBasis 0)) =
        (c1 ^ 2 - 1) + (c2 ^ 2 - 1) + (c3 ^ 2 - 1) + 4 * (-c0) * (1 - c1 * c2 * c3) := by
      rw [shellM_product_formula, shellM_smul_stdBasis, m1, Fin.sum_univ_four, Fin.prod_univ_four]
      ring
    have hsq_lb : -2 * ((1 - c1) + (1 - c2) + (1 - c3)) ≤ (c1 ^ 2 - 1) + (c2 ^ 2 - 1) + (c3 ^ 2 - 1) := by
      have h1 : c1 ≤ 1 := Real.cos_le_one _
      have h2 : c2 ≤ 1 := Real.cos_le_one _
      have h3 : c3 ≤ 1 := Real.cos_le_one _
      nlinarith
    have hprod_lb : (121 / 144 : ℝ) * ((1 - c1) + (1 - c2) + (1 - c3)) ≤ 1 - c1 * c2 * c3 := by
      have hid : 1 - c1 * c2 * c3 = (1 - c1) + c1 * (1 - c2) + (c1 * c2) * (1 - c3) := by ring
      rw [hid]
      have h12 : (121 / 144 : ℝ) ≤ c1 * c2 := by nlinarith
      have hc1_le : (121 / 144 : ℝ) ≤ c1 := by linarith
      nlinarith
    have h4c0 : 3 * ((1 - c1) + (1 - c2) + (1 - c3)) ≤ 4 * (-c0) * (1 - c1 * c2 * c3) := by
      have hmul : 4 * (11 / 12 : ℝ) * ((121 / 144 : ℝ) * ((1 - c1) + (1 - c2) + (1 - c3))) ≤
          4 * (-c0) * (1 - c1 * c2 * c3) := by
        exact mul_le_mul (by linarith) hprod_lb (by positivity) (by linarith)
      have hconst : (3 : ℝ) ≤ 4 * (11 / 12) * (121 / 144) := by norm_num
      have hsum_nn : 0 ≤ (1 - c1) + (1 - c2) + (1 - c3) := by linarith
      nlinarith
    have hSperp : ‖x‖ ^ 2 - (x 0) ^ 2 = (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
      rw [norm_sq_E4, Fin.sum_univ_four]; ring
    rw [hSperp]
    linarith
  have hstep2 : |shellM (x 0 • stdBasis 0) - shellM (‖x‖ • stdBasis 0)| ≤
      (Real.pi ^ 2 / 24) * (‖x‖ ^ 2 - (x 0) ^ 2) := by
    rw [shellM_smul_stdBasis, shellM_smul_stdBasis]
    have hx0_le_t : x 0 ≤ ‖x‖ := by
      have h1 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
      rw [abs_of_pos (by linarith)] at h1; exact h1
    by_cases heq : x 0 = ‖x‖
    · rw [heq, sub_self, abs_zero, sub_self, mul_zero]
    · have hlt : x 0 < ‖x‖ := lt_of_le_of_ne hx0_le_t heq
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope m1 m1' hlt
        (fun s _ => (hasDerivAt_m1 s).continuousAt.continuousWithinAt)
        (fun s _ => hasDerivAt_m1 s)
      have hdiff_eq : m1 ‖x‖ - m1 (x 0) = m1' ξ * (‖x‖ - x 0) := by
        have := (eq_div_iff (sub_pos.mpr hlt).ne').mp hslope
        linarith
      have hξ_abs : |ξ - 1| ≤ 1 / 24 := by
        rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
      have hm1'_bd : |m1' ξ| ≤ Real.pi ^ 2 / 24 := by
        unfold m1'
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos Real.pi_pos (by norm_num))]
        have hsin_bd : |Real.sin (Real.pi * ξ)| ≤ Real.pi / 24 := by
          have hpi_eq : Real.pi * ξ = Real.pi * (ξ - 1) + Real.pi := by ring
          rw [hpi_eq, Real.sin_add_pi, abs_neg]
          calc |Real.sin (Real.pi * (ξ - 1))| ≤ |Real.pi * (ξ - 1)| := Real.abs_sin_le_abs
            _ = Real.pi * |ξ - 1| := by rw [abs_mul, abs_of_pos Real.pi_pos]
            _ ≤ Real.pi * (1 / 24) := mul_le_mul_of_nonneg_left hξ_abs Real.pi_pos.le
            _ = Real.pi / 24 := by ring
        have hcos_bd : |Real.cos (Real.pi * ξ) + 2| ≤ 3 := by
          have h := abs_le.mp (Real.abs_cos_le_one (Real.pi * ξ))
          rw [abs_le]; constructor <;> linarith
        have h1 : Real.pi / 3 * |Real.sin (Real.pi * ξ)| ≤ Real.pi ^ 2 / 72 := by
          have := mul_le_mul_of_nonneg_left hsin_bd (by positivity : 0 ≤ Real.pi / 3)
          linarith [show Real.pi / 3 * (Real.pi / 24) = Real.pi ^ 2 / 72 by ring]
        have h2 := mul_le_mul h1 hcos_bd (abs_nonneg _) (by positivity)
        linarith [show Real.pi ^ 2 / 72 * 3 = Real.pi ^ 2 / 24 by ring]
      have hsub_le : ‖x‖ - x 0 ≤ ‖x‖ ^ 2 - (x 0) ^ 2 := by
        have hsum_ge1 : 1 ≤ ‖x‖ + x 0 := by linarith
        nlinarith [sub_pos.mpr hlt]
      rw [abs_sub_comm, hdiff_eq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul hm1'_bd hsub_le (sub_pos.mpr hlt).le (by positivity)
  have h2 := (abs_le.mp hstep2).1
  linarith

/-! ## 6. Main Theorem 2 Proof and Rescaling Bridge -/

private lemma dualD4_norm_ge_one {x : E4} (hx : x ∈ dualD4) (hne : x ≠ 0) : 1 ≤ ‖x‖ := by
  have h1 : 1 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_E4, Fin.sum_univ_four]
    rcases hx with ⟨z, hz⟩ | ⟨z, hz⟩
    · have hex : ∃ i : Fin 4, z i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hne; ext i; rw [hz i, hall i]; simp
      obtain ⟨i, hi⟩ := hex
      have hzi : (1 : ℝ) ≤ (z i : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ |z i| := Int.one_le_abs hi
        have h1' : (1 : ℝ) ≤ |(z i : ℝ)| := by exact_mod_cast this
        rw [← sq_abs]; nlinarith [abs_nonneg (z i : ℝ)]
      have hsum : (x i) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
        rw [← Fin.sum_univ_four (f := fun j : Fin 4 => (x j) ^ 2)]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      rw [hz i] at hsum; linarith
    · have hhalf : ∀ i : Fin 4, (1 / 4 : ℝ) ≤ (x i) ^ 2 := by
        intro i
        rw [hz i]
        have hdist : (1 / 2 : ℝ) ≤ |(z i : ℝ) + 1 / 2| := by
          rcases le_or_gt 0 (z i) with h | h
          · have : (0 : ℝ) ≤ (z i : ℝ) := by exact_mod_cast h
            rw [abs_of_pos (by linarith)]; linarith
          · have : (z i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
            rw [abs_of_neg (by linarith)]; linarith
        rw [← sq_abs]; nlinarith [abs_nonneg ((z i : ℝ) + 1 / 2)]
      linarith [hhalf 0, hhalf 1, hhalf 2, hhalf 3]
  nlinarith [norm_nonneg x]

private lemma shellM_gap_away_from_shellU :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ x : E4, ‖x‖ ≤ 1 →
      (∀ u ∈ shellU, 1 / 24 ≤ dist x u) → -(1 / 3 : ℝ) + η₀ ≤ shellM x := by
  let K : Set E4 := Metric.closedBall (0 : E4) 1 \ ⋃ u ∈ shellU, Metric.ball u (1 / 24)
  have hK_closed : IsClosed K :=
    Metric.isClosed_closedBall.sdiff (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have hK_compact : IsCompact K := isCompact_closedBall (0 : E4) 1 |>.of_isClosed_subset hK_closed Set.sdiff_subset
  have hK_ne : K.Nonempty := by
    refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_zero_left, not_exists]
    intro u hu hlt
    rw [norm_eq_one_of_mem_shellU hu] at hlt
    norm_num at hlt
  have hM_cont : Continuous shellM := by
    have heq : shellM = fourierCos uniformShell := funext fun x => (fourierCos_uniformShell x).symm
    have := uniformShell_isEvenProb.1
    rw [heq]; exact fourierCos_continuous
  obtain ⟨x₀, hx₀, hmin⟩ := hK_compact.exists_isMinOn hK_ne hM_cont.continuousOn
  have hgt : -(1 / 3 : ℝ) < shellM x₀ := by
    refine lt_of_le_of_ne (shellM_ge_neg_one_third x₀) ?_
    intro heq
    have hdm : x₀ ∈ dualMinusD4 := (shellM_eq_neg_one_third_iff x₀).mp heq.symm
    have hx0_ne : x₀ ≠ 0 := by
      intro h0; subst h0
      exact hdm.2 ⟨fun _ => 0, fun i => by simp, by simp⟩
    have hnorm_ge : 1 ≤ ‖x₀‖ := dualD4_norm_ge_one hdm.1 hx0_ne
    have hnorm_le : ‖x₀‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx₀.1
    have hmemU : x₀ ∈ shellU := by
      have : x₀ ∈ shortestShell := ⟨hdm.1, le_antisymm hnorm_le hnorm_ge⟩
      rw [← shellU_eq_shortestShell] at this
      exact this
    exact hx₀.2 (Set.mem_biUnion hmemU (Metric.mem_ball_self (by norm_num)))
  refine ⟨shellM x₀ + 1 / 3, by linarith, fun x hx1 hfar => ?_⟩
  have hxK : x ∈ K := by
    refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx1, ?_⟩
    simp only [Set.mem_iUnion, Metric.mem_ball, not_exists]
    intro u hu hlt
    exact not_lt.mpr (hfar u hu) hlt
  have hle : shellM x₀ ≤ shellM x := hmin hxK
  linarith

private lemma uniformDilatedShell_compl_eq_zero (s : ℝ) :
    uniformDilatedShell s ((fun u : E4 => s • u) '' (shellU : Set E4))ᶜ = 0 := by
  have hsum_apply : ∀ (t : Finset E4) (S : Set E4),
      (∑ u ∈ t, Measure.dirac (s • u)) S = ∑ u ∈ t, Measure.dirac (s • u) S := by
    intro t S
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.coe_add, Pi.add_apply, ih]
  rw [uniformDilatedShell, smul_apply, hsum_apply, smul_eq_mul]
  have hzero : ∀ u ∈ shellU, Measure.dirac (s • u) ((fun v : E4 => s • v) '' (shellU : Set E4))ᶜ = 0 := by
    intro u hu
    rw [Measure.dirac_apply' _ ((Finset.finite_toSet shellU).image _).isClosed.measurableSet.compl]
    have hmem : s • u ∈ (fun v : E4 => s • v) '' (shellU : Set E4) := ⟨u, hu, rfl⟩
    simp [hmem]
  rw [Finset.sum_eq_zero hzero, mul_zero]

private lemma radialB_sup_tail_lt_one {lawZ : Measure E4}
    (hlaw : lawZ = unitBallProb ∨ lawZ = unitSphereProb) {tB : ℝ} (htB : 0 < tB) :
    ∃ εB : ℝ, 0 < εB ∧ ∀ t : ℝ, tB ≤ t → radialB lawZ t ≤ 1 - εB := by
  obtain ⟨_, hlt1, C_dec, hC_pos, hdec⟩ := radialB_global_bounds hlaw
  let M : ℝ := max (tB + 1) (2 * C_dec)
  have hM_gt : tB ≤ M := le_trans (by linarith) (le_max_left _ _)
  have hB_cont : Continuous (radialB lawZ) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radialB hlaw t).continuousAt
  obtain ⟨t₀, ht₀, hmax⟩ := (isCompact_Icc (a := tB) (b := M)).exists_isMaxOn
    (Set.nonempty_Icc.mpr hM_gt) hB_cont.continuousOn
  have ht0_lt : radialB lawZ t₀ < 1 := hlt1 t₀ (lt_of_lt_of_le htB ht₀.1)
  refine ⟨min (1 - radialB lawZ t₀) (1 / 2), lt_min (by linarith) (by norm_num), fun t ht => ?_⟩
  by_cases htM : t ≤ M
  · have hle : radialB lawZ t ≤ radialB lawZ t₀ := hmax ⟨ht, htM⟩
    have hm : min (1 - radialB lawZ t₀) (1 / 2) ≤ 1 - radialB lawZ t₀ := min_le_left _ _
    linarith
  · push Not at htM
    have ht_pos : 0 < t := lt_of_lt_of_le htB ht
    have hbd := hdec t ht_pos
    have hle_half : C_dec / t ≤ 1 / 2 := by
      rw [div_le_iff₀ ht_pos]
      have : 2 * C_dec ≤ M := le_max_right _ _
      linarith
    have h1 := (abs_le.mp hbd).2
    linarith [min_le_right (1 - radialB lawZ t₀) (1 / 2)]

set_option maxHeartbeats 800000 in
/-- Core per-law proof of Theorem 2 for `lawZ ∈ {unitBallProb, unitSphereProb}`. -/
private lemma theorem2_for_lawZ {lawZ : Measure E4}
    (hlaw : lawZ = unitBallProb ∨ lawZ = unitSphereProb) :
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
        (fun r : ℝ => r ^ 4) := by
  set γ := coordSecondMoment lawZ
  have hγ_bounds : (1 / 6 : ℝ) ≤ γ ∧ γ ≤ 1 / 4 := by
    rcases hlaw with rfl | rfl
    · rw [show γ = 1 / 6 from coordSecondMoment_unitBallProb]; norm_num
    · rw [show γ = 1 / 4 from coordSecondMoment_unitSphereProb]; norm_num
  have hγ_pos : 0 < γ := by linarith
  obtain ⟨hB_ge_neg_pi, _, _, _, _⟩ := radialB_global_bounds hlaw
  obtain ⟨η₀, hη₀_pos, hM_gap⟩ := shellM_gap_away_from_shellU
  let tB : ℝ := 1 / (8 * Real.pi)
  have htB_pos : 0 < tB := by positivity
  obtain ⟨εB, hεB_pos, hB_tail⟩ := radialB_sup_tail_lt_one hlaw htB_pos
  -- Derivative & second derivative of φ_r(t) = m1 t * B(r * t)
  let gD : ℝ → ℝ → ℝ := fun r t =>
    m1' t * radialB lawZ (r * t) + r * m1 t * radialB' lawZ (r * t)
  let gD' : ℝ → ℝ → ℝ := fun r t =>
    m1'' t * radialB lawZ (r * t) + 2 * r * m1' t * radialB' lawZ (r * t) +
      r ^ 2 * m1 t * radialB'' lawZ (r * t)
  have hderiv_φ : ∀ r t : ℝ,
      HasDerivAt (fun u : ℝ => shellM (u • stdBasis 0) * radialB lawZ (r * u)) (gD r t) t := by
    intro r t
    have hfun : (fun u : ℝ => shellM (u • stdBasis 0) * radialB lawZ (r * u)) =
        fun u => m1 u * radialB lawZ (r * u) := funext fun u => by rw [shellM_smul_stdBasis]
    rw [hfun]
    have hB_comp : HasDerivAt (fun u : ℝ => radialB lawZ (r * u)) (radialB' lawZ (r * t) * r) t := by
      have h1 : HasDerivAt (fun u : ℝ => radialB lawZ (r * u)) (radialB' lawZ (r * t) * (r * 1)) t := by
        simpa only [Function.comp_def] using
          (hasDerivAt_radialB hlaw (r * t)).comp t ((hasDerivAt_id' t).const_mul r)
      convert h1 using 1; ring
    convert (hasDerivAt_m1 t).mul hB_comp using 1
    dsimp only [gD]; ring
  have hderiv_gD : ∀ r t : ℝ, HasDerivAt (gD r) (gD' r t) t := by
    intro r t
    have hB_comp : HasDerivAt (fun u : ℝ => radialB lawZ (r * u)) (radialB' lawZ (r * t) * r) t := by
      have h1 : HasDerivAt (fun u : ℝ => radialB lawZ (r * u)) (radialB' lawZ (r * t) * (r * 1)) t := by
        simpa only [Function.comp_def] using
          (hasDerivAt_radialB hlaw (r * t)).comp t ((hasDerivAt_id' t).const_mul r)
      convert h1 using 1; ring
    have hB'_comp : HasDerivAt (fun u : ℝ => radialB' lawZ (r * u)) (radialB'' lawZ (r * t) * r) t := by
      have h1 : HasDerivAt (fun u : ℝ => radialB' lawZ (r * u)) (radialB'' lawZ (r * t) * (r * 1)) t := by
        simpa only [Function.comp_def] using
          (hasDerivAt_radialB' hlaw (r * t)).comp t ((hasDerivAt_id' t).const_mul r)
      convert h1 using 1; ring
    have h1 := (hasDerivAt_m1' t).mul hB_comp
    have h2 := ((hasDerivAt_m1 t).const_mul r).mul hB'_comp
    convert h1.add h2 using 1
    dsimp only [gD']; ring
  -- Helper: B'(t) < 0 on (0, tB]
  have hB'_neg : ∀ t : ℝ, 0 < t → t ≤ tB → radialB' lawZ t < 0 := by
    intro t ht0 ht1
    have htay := (radialB_taylor hlaw t).2.1
    rw [abs_of_pos ht0] at htay
    have h1 := (abs_le.mp htay).2
    have hpi2 : (Real.pi * t) ^ 2 ≤ 1 / 64 := by
      have : Real.pi * t ≤ 1 / 8 := by
        have := mul_le_mul_of_nonneg_left ht1 Real.pi_pos.le
        have hsimp : Real.pi * tB = 1 / 8 := by dsimp only [tB]; field_simp [Real.pi_ne_zero]
        linarith
      nlinarith [mul_pos Real.pi_pos ht0]
    have hpi_t : (8 / 3 : ℝ) * Real.pi ^ 4 * t ^ 3 ≤ (1 / 24 : ℝ) * Real.pi ^ 2 * t := by
      have hmul := mul_le_mul_of_nonneg_left hpi2 (show (0 : ℝ) ≤ (8 / 3 : ℝ) * Real.pi ^ 2 * t by positivity)
      linarith [show (8 / 3 : ℝ) * Real.pi ^ 2 * t * (Real.pi * t) ^ 2 = (8 / 3 : ℝ) * Real.pi ^ 4 * t ^ 3 by ring,
        show (8 / 3 : ℝ) * Real.pi ^ 2 * t * (1 / 64 : ℝ) = (1 / 24 : ℝ) * Real.pi ^ 2 * t by ring]
    have hlead : (2 / 3 : ℝ) * Real.pi ^ 2 * t ≤ 4 * Real.pi ^ 2 * γ * t := by
      have : (2 / 3 : ℝ) ≤ 4 * γ := by linarith
      have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ Real.pi ^ 2 * t by positivity)
      linarith
    have hpos : 0 < Real.pi ^ 2 * t := by positivity
    linarith
  have hB_strictAnti : StrictAntiOn (radialB lawZ) (Set.Icc 0 tB) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 tB)
      (fun t _ => (hasDerivAt_radialB hlaw t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_radialB hlaw t).deriv]
    exact hB'_neg t ht.1 ht.2.le
  -- Choose a single small r₀ > 0 satisfying all needed finite inequalities!
  let δ : ℝ := 1 / 24
  have hδ_pos : 0 < δ := by norm_num
  -- Lower bound on m1'' on [1 - δ, 1 + δ]
  have hm1''_lo : ∀ t : ℝ, |t - 1| ≤ δ → Real.pi ^ 2 / 6 ≤ m1'' t := by
    intro t ht
    have hpi_eq : Real.pi * t = Real.pi * (t - 1) + Real.pi := by ring
    have harg : |Real.pi * (t - 1)| ≤ 1 / 6 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      dsimp only [δ] at ht
      nlinarith [Real.pi_lt_four, abs_nonneg (t - 1)]
    have hc_le : Real.cos (Real.pi * t) ≤ -(11 / 12 : ℝ) := by
      have hcos := cos_ge_one_sub_sq_div_two_s3 (Real.pi * (t - 1))
      have hsq : (Real.pi * (t - 1)) ^ 2 ≤ 1 / 36 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (Real.pi * (t - 1))]
      rw [hpi_eq, Real.cos_add_pi]; linarith
    have hc_ge : -1 ≤ Real.cos (Real.pi * t) := Real.neg_one_le_cos _
    have hs_sq : Real.sin (Real.pi * t) ^ 2 ≤ 1 / 36 := by
      rw [hpi_eq, Real.sin_add_pi, neg_sq]
      have h1 : |Real.sin (Real.pi * (t - 1))| ≤ 1 / 6 :=
        (Real.abs_sin_le_abs).trans harg
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin (Real.pi * (t - 1)))]
    have hquad : Real.cos (Real.pi * t) * (Real.cos (Real.pi * t) + 2) - Real.sin (Real.pi * t) ^ 2 ≤ -(1 / 2 : ℝ) := by
      nlinarith
    unfold m1''
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    nlinarith
  have hm1_neg_left : m1' (1 - δ) < 0 := by
    unfold m1'
    have hpi_eq : Real.pi * (1 - δ) = Real.pi - Real.pi * δ := by ring
    rw [hpi_eq, Real.sin_pi_sub, Real.cos_pi_sub]
    have hsin_pos : 0 < Real.sin (Real.pi * δ) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by dsimp only [δ]; nlinarith [Real.pi_pos])
    have hcos_lt : 0 < -Real.cos (Real.pi * δ) + 2 := by
      linarith [Real.cos_le_one (Real.pi * δ)]
    have hprod : 0 < (Real.pi / 3) * Real.sin (Real.pi * δ) := mul_pos (by positivity) hsin_pos
    nlinarith
  -- Choose an opaque r₀ > 0 satisfying all needed finite inequalities (so whnf never unfolds it!)
  obtain ⟨r₀, hr₀_pos, hr0_le_tB2, hr0_le_small, hr0_sq_eps, hr0_sq_eta, hr0_sq_pi, hr0_sq_left⟩ :
      ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ tB / 2 ∧ r₀ ≤ 1 / (100 * Real.pi ^ 2) ∧
        r₀ ^ 2 ≤ εB / (2 * Real.pi ^ 2) ∧ r₀ ^ 2 ≤ η₀ / Real.pi ^ 2 ∧
        r₀ ^ 2 ≤ (1 - 3 / Real.pi) / (2 * Real.pi ^ 2) ∧
        r₀ ^ 2 ≤ (-m1' (1 - δ)) / (16 * Real.pi ^ 2) := by
    let r₀' : ℝ := min (tB / 2) <|
      min (1 / (100 * Real.pi ^ 2)) <|
        min (Real.sqrt (min (min (εB / (2 * Real.pi ^ 2)) (η₀ / Real.pi ^ 2))
          ((1 - 3 / Real.pi) / (2 * Real.pi ^ 2))))
          (Real.sqrt ((-m1' (1 - δ)) / (16 * Real.pi ^ 2)))
    have hr₀'_pos : 0 < r₀' := by
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have h1m : 0 < 1 - 3 / Real.pi := by
        have : 3 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hpi3
        linarith
      have hneg_pos : 0 < -m1' (1 - δ) := neg_pos.mpr hm1_neg_left
      exact lt_min (by positivity) <| lt_min (by positivity) <|
        lt_min (Real.sqrt_pos.mpr (lt_min (lt_min (by positivity) (by positivity)) (by positivity)))
          (Real.sqrt_pos.mpr (by positivity))
    have hsq1 : r₀' ^ 2 ≤ min (min (εB / (2 * Real.pi ^ 2)) (η₀ / Real.pi ^ 2))
        ((1 - 3 / Real.pi) / (2 * Real.pi ^ 2)) := by
      have h1 : r₀' ≤ Real.sqrt (min (min (εB / (2 * Real.pi ^ 2)) (η₀ / Real.pi ^ 2))
          ((1 - 3 / Real.pi) / (2 * Real.pi ^ 2))) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := mul_le_mul h1 h1 hr₀'_pos.le (Real.sqrt_nonneg _)
      rw [← sq, Real.mul_self_sqrt (le_of_lt (lt_min (lt_min (by positivity) (by positivity)) (by
        have : 3 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr Real.pi_gt_three
        exact div_pos (by linarith) (by positivity))))] at h2
      exact h2
    have hsq2 : r₀' ^ 2 ≤ (-m1' (1 - δ)) / (16 * Real.pi ^ 2) := by
      have h1 : r₀' ≤ Real.sqrt ((-m1' (1 - δ)) / (16 * Real.pi ^ 2)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := mul_le_mul h1 h1 hr₀'_pos.le (Real.sqrt_nonneg _)
      rw [← sq, Real.mul_self_sqrt (by have := neg_pos.mpr hm1_neg_left; positivity)] at h2
      exact h2
    exact ⟨r₀', hr₀'_pos, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      hsq1.trans ((min_le_left _ _).trans (min_le_left _ _)),
      hsq1.trans ((min_le_left _ _).trans (min_le_right _ _)),
      hsq1.trans (min_le_right _ _), hsq2⟩
  -- Simple upper bound on 1 - B(t) for any t: 1 - B(t) ≤ (2 * π² * γ) t² ≤ (π²/2) t²
  have h1subB_le : ∀ t : ℝ, 1 - radialB lawZ t ≤ 2 * Real.pi ^ 2 * γ * t ^ 2 := by
    intro t
    have h1 : radialB lawZ t = ∫ z : E4, Real.cos (2 * Real.pi * t * z 0) ∂lawZ := rfl
    obtain ⟨hprob, _, hae⟩ := lawZ_props hlaw
    have hint_z2 : Integrable (fun z : E4 => (z 0) ^ 2) lawZ := by
      refine Integrable.of_bound ((continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)).pow 2).aestronglyMeasurable 1 ?_
      filter_upwards [hae] with z hz
      have h1' : |z 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0 : |z 0| ≤ ‖z‖).trans hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith [abs_nonneg (z 0)]
    have hlb : 1 - 2 * Real.pi ^ 2 * γ * t ^ 2 ≤ radialB lawZ t := by
      have hlin : 1 - 2 * Real.pi ^ 2 * γ * t ^ 2 =
          ∫ z : E4, (1 - (2 * Real.pi * t * z 0) ^ 2 / 2) ∂lawZ := by
        have heq : (fun z : E4 => 1 - (2 * Real.pi * t * z 0) ^ 2 / 2) =
            fun z => 1 - (2 * Real.pi ^ 2 * t ^ 2) * (z 0) ^ 2 := by ext z; ring
        rw [heq, integral_sub (integrable_const 1) (hint_z2.const_mul _), integral_const_mul]
        simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, γ, coordSecondMoment]; ring
      rw [hlin, radialB]
      refine integral_mono ?_ ?_ (fun z => cos_ge_one_sub_sq_div_two_s3 (2 * Real.pi * t * z 0))
      · have heq : (fun z : E4 => 1 - (2 * Real.pi * t * z 0) ^ 2 / 2) =
            fun z => 1 - (2 * Real.pi ^ 2 * t ^ 2) * (z 0) ^ 2 := by ext z; ring
        rw [heq]; exact (integrable_const 1).sub (hint_z2.const_mul _)
      · exact Integrable.of_bound (Real.continuous_cos.comp
          (continuous_const.mul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)))).aestronglyMeasurable 1
          (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    linarith
  -- Uniform lower bound gD' r t ≥ π²/24 on [1 - δ, 1 + δ] for 0 < r ≤ r₀
  have hgD'_pos : ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ t : ℝ, |t - 1| ≤ δ →
      Real.pi ^ 2 / 24 ≤ gD' r t := by
    intro r hr0 hr t ht
    have hrt_le : |r * t| ≤ tB := by
      have ht_bd : |t| ≤ 2 := by
        dsimp only [δ] at ht
        rw [abs_le]; constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
      rw [abs_mul, abs_of_pos hr0]
      nlinarith [hr.trans hr0_le_tB2]
    have hB_lo : 1 / 2 ≤ radialB lawZ (r * t) := by
      have h1 := h1subB_le (r * t)
      have hsq : (r * t) ^ 2 ≤ 1 / (64 * Real.pi ^ 2) := by
        rw [← sq_abs]
        have : tB ^ 2 = 1 / (64 * Real.pi ^ 2) := by dsimp only [tB]; ring
        nlinarith [abs_nonneg (r * t), htB_pos]
      have hmul : 2 * Real.pi ^ 2 * γ * (r * t) ^ 2 ≤ 1 / 2 := by
        have h1' : 2 * Real.pi ^ 2 * γ ≤ Real.pi ^ 2 / 2 := by nlinarith [sq_nonneg Real.pi]
        have h2' := mul_le_mul h1' hsq (sq_nonneg _) (show (0 : ℝ) ≤ Real.pi ^ 2 / 2 by positivity)
        have hsimp : Real.pi ^ 2 / 2 * (1 / (64 * Real.pi ^ 2)) = 1 / 128 := by
          field_simp [Real.pi_ne_zero]; ring
        linarith
      linarith
    have hm1'' := hm1''_lo t ht
    have hterm1 : Real.pi ^ 2 / 12 ≤ m1'' t * radialB lawZ (r * t) := by
      have hm1''_nn : 0 ≤ m1'' t := by linarith [sq_nonneg Real.pi]
      have := mul_le_mul hm1'' hB_lo (by norm_num) hm1''_nn
      linarith
    have hB'_bd : |radialB' lawZ (r * t)| ≤ 2 * Real.pi := by
      obtain ⟨hprob, _, hae⟩ := lawZ_props hlaw
      unfold radialB'
      calc |∫ z, -(2 * Real.pi * z 0) * Real.sin (2 * Real.pi * (r * t) * z 0) ∂lawZ|
          ≤ ∫ z, |-(2 * Real.pi * z 0) * Real.sin (2 * Real.pi * (r * t) * z 0)| ∂lawZ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _z, (2 * Real.pi) ∂lawZ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _) ?_
            filter_upwards [hae] with z hz
            have hz0 : |z 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0 : |z 0| ≤ ‖z‖).trans hz
            rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
            have hprod : |z 0| * |Real.sin (2 * Real.pi * (r * t) * z 0)| ≤ 1 := by
              nlinarith [abs_nonneg (z 0), Real.abs_sin_le_one (2 * Real.pi * (r * t) * z 0), abs_nonneg (Real.sin (2 * Real.pi * (r * t) * z 0))]
            nlinarith [Real.pi_pos]
        _ = 2 * Real.pi := by simp
    have hB''_bd : |radialB'' lawZ (r * t)| ≤ 4 * Real.pi ^ 2 := by
      obtain ⟨hprob, _, hae⟩ := lawZ_props hlaw
      unfold radialB''
      calc |∫ z, -(4 * Real.pi ^ 2 * (z 0) ^ 2) * Real.cos (2 * Real.pi * (r * t) * z 0) ∂lawZ|
          ≤ ∫ z, |-(4 * Real.pi ^ 2 * (z 0) ^ 2) * Real.cos (2 * Real.pi * (r * t) * z 0)| ∂lawZ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _z, (4 * Real.pi ^ 2) ∂lawZ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _) ?_
            filter_upwards [hae] with z hz
            have hz0 : (z 0) ^ 2 ≤ 1 := by
              have h1' : |z 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0 : |z 0| ≤ ‖z‖).trans hz
              rw [← sq_abs]; nlinarith [abs_nonneg (z 0)]
            rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ 2 * (z 0) ^ 2)]
            have hprod : (z 0) ^ 2 * |Real.cos (2 * Real.pi * (r * t) * z 0)| ≤ 1 := by
              nlinarith [sq_nonneg (z 0), Real.abs_cos_le_one (2 * Real.pi * (r * t) * z 0), abs_nonneg (Real.cos (2 * Real.pi * (r * t) * z 0))]
            nlinarith [sq_nonneg Real.pi]
        _ = 4 * Real.pi ^ 2 := by simp
    have hm1'_bd : |m1' t| ≤ Real.pi := by
      unfold m1'
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos Real.pi_pos (by norm_num))]
      have hs : |Real.sin (Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
      have hc : |Real.cos (Real.pi * t) + 2| ≤ 3 := by
        have h := abs_le.mp (Real.abs_cos_le_one (Real.pi * t))
        rw [abs_le]; constructor <;> linarith
      have h1 : Real.pi / 3 * |Real.sin (Real.pi * t)| ≤ Real.pi / 3 := by nlinarith [Real.pi_pos]
      have h2 := mul_le_mul h1 hc (abs_nonneg _) (by positivity)
      linarith
    have hm1_bd : |m1 t| ≤ 1 := by
      rw [← shellM_smul_stdBasis, ← fourierCos_uniformShell]
      have := uniformShell_isEvenProb.1
      exact fourierCos_abs_le_one _
    have hterm2_bd : |2 * r * m1' t * radialB' lawZ (r * t)| ≤ 4 * r * Real.pi ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hr0]
      have h1 := mul_le_mul hm1'_bd hB'_bd (abs_nonneg _) Real.pi_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * r by positivity)
      linarith [show 2 * r * (Real.pi * (2 * Real.pi)) = 4 * r * Real.pi ^ 2 by ring]
    have hterm3_bd : |r ^ 2 * m1 t * radialB'' lawZ (r * t)| ≤ 4 * r ^ 2 * Real.pi ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hr0)]
      have h1 := mul_le_mul hm1_bd hB''_bd (abs_nonneg _) zero_le_one
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg r)
      linarith
    have hr_small : r ≤ 1 / (100 * Real.pi ^ 2) := hr.trans hr0_le_small
    have hr_le1 : r ≤ 1 / 100 := by
      have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have h1 : 1 / (100 * Real.pi ^ 2) ≤ 1 / 100 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact hr_small.trans h1
    have herr : 4 * r * Real.pi ^ 2 + 4 * r ^ 2 * Real.pi ^ 2 ≤ Real.pi ^ 2 / 24 := by
      have hr2_small : r ^ 2 ≤ 1 / 10000 := by
        have := mul_le_mul hr_le1 hr_le1 hr0.le (by norm_num)
        linarith [show r * r = r ^ 2 by ring]
      have hsum_r : 4 * r + 4 * r ^ 2 ≤ 1 / 24 := by linarith
      have := mul_le_mul_of_nonneg_right hsum_r (sq_nonneg Real.pi)
      linarith [show (4 * r + 4 * r ^ 2) * Real.pi ^ 2 = 4 * r * Real.pi ^ 2 + 4 * r ^ 2 * Real.pi ^ 2 by ring]
    have h2 := (abs_le.mp hterm2_bd).1
    have h3 := (abs_le.mp hterm3_bd).1
    dsimp only [gD']; linarith
  -- Existence and uniqueness of root s(r) ∈ (1 - δ, 1) for 0 < r ≤ r₀
  have hex_root : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ s₀ ∈ Set.Ioo (1 - δ) 1, gD r s₀ = 0 := by
    intro r hr0 hr
    have hg_right : 0 < gD r 1 := by
      have hm1'1 : m1' 1 = 0 := by simp [m1', Real.sin_pi]
      have hm11 : m1 1 = -(1 / 3 : ℝ) := by simp [m1, Real.cos_pi]; ring
      have hB'_r : radialB' lawZ r < 0 := hB'_neg r hr0 (by linarith [hr.trans hr0_le_tB2])
      dsimp only [gD]; rw [hm1'1, hm11, mul_one, zero_mul, zero_add]
      nlinarith
    have hg_left : gD r (1 - δ) < 0 := by
      have h1mδ : 1 - δ = 23 / 24 := by dsimp only [δ]; norm_num
      have hB_lo : 1 / 2 ≤ radialB lawZ (r * (1 - δ)) := by
        have h1 := h1subB_le (r * (1 - δ))
        have hrt : r * (1 - δ) ≤ tB := by
          have hr_tB : r ≤ tB / 2 := hr.trans hr0_le_tB2
          rw [h1mδ]; linarith
        have hrt_nn : 0 ≤ r * (1 - δ) := by rw [h1mδ]; positivity
        have hsq : (r * (1 - δ)) ^ 2 ≤ 1 / (64 * Real.pi ^ 2) := by
          have hmul := mul_le_mul hrt hrt hrt_nn htB_pos.le
          have htB2 : tB ^ 2 = 1 / (64 * Real.pi ^ 2) := by dsimp only [tB]; ring
          rw [← sq, ← sq, htB2] at hmul; exact hmul
        have hmul : 2 * Real.pi ^ 2 * γ * (r * (1 - δ)) ^ 2 ≤ 1 / 2 := by
          have h1' : 2 * Real.pi ^ 2 * γ ≤ Real.pi ^ 2 / 2 := by nlinarith [sq_nonneg Real.pi]
          have h2' := mul_le_mul h1' hsq (sq_nonneg _) (show (0 : ℝ) ≤ Real.pi ^ 2 / 2 by positivity)
          have hsimp : Real.pi ^ 2 / 2 * (1 / (64 * Real.pi ^ 2)) = 1 / 128 := by
            field_simp [Real.pi_ne_zero]; ring
          linarith
        have h1' : 1 - radialB lawZ (r * (1 - δ)) ≤ 1 / 2 := h1.trans hmul
        have hhalf : (1 / 2 : ℝ) = 1 - 1 / 2 := by norm_num
        rw [hhalf]
        exact sub_le_comm.mp h1'
      have hB'_bd : |radialB' lawZ (r * (1 - δ))| ≤ 2 * Real.pi ^ 2 * r := by
        have htay := (radialB_taylor hlaw (r * (1 - δ))).2.1
        have hrt_pos : 0 < r * (1 - δ) := by rw [h1mδ]; positivity
        rw [abs_of_pos hrt_pos] at htay
        change |radialB' lawZ (r * (1 - δ)) - -(4 * Real.pi ^ 2 * γ * (r * (1 - δ)))| ≤
          (8 / 3 : ℝ) * Real.pi ^ 4 * (r * (1 - δ)) ^ 3 at htay
        have htri : |radialB' lawZ (r * (1 - δ))| ≤
            4 * Real.pi ^ 2 * γ * (r * (1 - δ)) + (8 / 3 : ℝ) * Real.pi ^ 4 * (r * (1 - δ)) ^ 3 := by
          have h1 := abs_sub_abs_le_abs_sub (radialB' lawZ (r * (1 - δ))) (-(4 * Real.pi ^ 2 * γ * (r * (1 - δ))))
          have hpos4 : 0 < 4 * Real.pi ^ 2 * γ * (r * (1 - δ)) :=
            mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hγ_pos) hrt_pos
          rw [abs_neg, abs_of_pos hpos4] at h1
          exact (sub_le_iff_le_add'.mp (h1.trans htay))
        have hrt : r * (1 - δ) ≤ tB := by
          have hr_tB : r ≤ tB / 2 := hr.trans hr0_le_tB2
          rw [h1mδ]; linarith
        have hr_le : (r * (1 - δ)) ^ 2 ≤ 1 / (64 * Real.pi ^ 2) := by
          have hmul := mul_le_mul hrt hrt hrt_pos.le htB_pos.le
          have htB2 : tB ^ 2 = 1 / (64 * Real.pi ^ 2) := by dsimp only [tB]; ring
          rw [← sq, ← sq, htB2] at hmul; exact hmul
        have h2' : (8 / 3 : ℝ) * Real.pi ^ 4 * (r * (1 - δ)) ^ 3 ≤ (1 / 24 : ℝ) * Real.pi ^ 2 * r := by
          have hpi2 : Real.pi ^ 2 * (r * (1 - δ)) ^ 2 ≤ 1 / 64 := by
            have := mul_le_mul_of_nonneg_left hr_le (sq_nonneg Real.pi)
            have hsimp : Real.pi ^ 2 * (1 / (64 * Real.pi ^ 2)) = 1 / 64 := by
              field_simp [Real.pi_ne_zero]
            linarith
          have hmul := mul_le_mul_of_nonneg_left hpi2 (show (0 : ℝ) ≤ (8 / 3 : ℝ) * Real.pi ^ 2 * (r * (1 - δ)) by positivity)
          have hle_r : r * (1 - δ) ≤ r := by rw [h1mδ]; linarith
          have hmul2 := mul_le_mul_of_nonneg_left hle_r (show (0 : ℝ) ≤ (1 / 24 : ℝ) * Real.pi ^ 2 by positivity)
          linarith [show (8 / 3 : ℝ) * Real.pi ^ 2 * (r * (1 - δ)) * (Real.pi ^ 2 * (r * (1 - δ)) ^ 2) =
            (8 / 3 : ℝ) * Real.pi ^ 4 * (r * (1 - δ)) ^ 3 by ring,
            show (8 / 3 : ℝ) * Real.pi ^ 2 * (r * (1 - δ)) * (1 / 64 : ℝ) = (1 / 24 : ℝ) * Real.pi ^ 2 * (r * (1 - δ)) by ring]
        have h1' : 4 * Real.pi ^ 2 * γ * (r * (1 - δ)) ≤ Real.pi ^ 2 * r := by
          have hcoeff : 4 * γ * (1 - δ) ≤ 1 := by rw [h1mδ]; linarith
          have hmul := mul_le_mul_of_nonneg_right hcoeff (show (0 : ℝ) ≤ Real.pi ^ 2 * r by positivity)
          linarith [show 4 * γ * (1 - δ) * (Real.pi ^ 2 * r) = 4 * Real.pi ^ 2 * γ * (r * (1 - δ)) by ring]
        have hpi2r : 0 ≤ Real.pi ^ 2 * r := by positivity
        exact htri.trans ((add_le_add h1' h2').trans (by linarith only [hpi2r]))
      have hm1_bd : |m1 (1 - δ)| ≤ 1 := by
        rw [← shellM_smul_stdBasis, ← fourierCos_uniformShell]
        have := uniformShell_isEvenProb.1
        exact fourierCos_abs_le_one _
      have hterm2 : r * m1 (1 - δ) * radialB' lawZ (r * (1 - δ)) ≤ 2 * Real.pi ^ 2 * r ^ 2 := by
        calc r * m1 (1 - δ) * radialB' lawZ (r * (1 - δ))
            ≤ |r * m1 (1 - δ) * radialB' lawZ (r * (1 - δ))| := le_abs_self _
          _ = r * |m1 (1 - δ)| * |radialB' lawZ (r * (1 - δ))| := by rw [abs_mul, abs_mul, abs_of_pos hr0]
          _ ≤ r * 1 * (2 * Real.pi ^ 2 * r) := by
              have h1 := mul_le_mul hm1_bd hB'_bd (abs_nonneg _) zero_le_one
              have h2 := mul_le_mul_of_nonneg_left h1 hr0.le
              linarith
          _ = 2 * Real.pi ^ 2 * r ^ 2 := by ring
      have hterm1 : m1' (1 - δ) * radialB lawZ (r * (1 - δ)) ≤ (1 / 2 : ℝ) * m1' (1 - δ) := by
        have := mul_le_mul_of_nonpos_left hB_lo hm1_neg_left.le
        linarith only [this]
      have hr2_le : 2 * Real.pi ^ 2 * r ^ 2 ≤ (1 / 8 : ℝ) * (-m1' (1 - δ)) := by
        have hr2 : r ^ 2 ≤ r₀ ^ 2 := by
          have := mul_le_mul hr hr hr0.le hr₀_pos.le
          rw [← sq, ← sq] at this; exact this
        have := mul_le_mul_of_nonneg_left (hr2.trans hr0_sq_left) (show (0 : ℝ) ≤ 2 * Real.pi ^ 2 by positivity)
        have hsimp : 2 * Real.pi ^ 2 * ((-m1' (1 - δ)) / (16 * Real.pi ^ 2)) = (1 / 8 : ℝ) * (-m1' (1 - δ)) := by
          field_simp [Real.pi_ne_zero]; ring
        linarith only [this, hsimp]
      dsimp only [gD]
      calc m1' (1 - δ) * radialB lawZ (r * (1 - δ)) + r * m1 (1 - δ) * radialB' lawZ (r * (1 - δ))
          ≤ (1 / 2 : ℝ) * m1' (1 - δ) + (1 / 8 : ℝ) * (-m1' (1 - δ)) := add_le_add hterm1 (hterm2.trans hr2_le)
        _ = (3 / 8 : ℝ) * m1' (1 - δ) := by ring
        _ < 0 := mul_neg_of_pos_of_neg (by norm_num) hm1_neg_left
    have hg_cont : ContinuousOn (gD r) (Set.Icc (1 - δ) 1) :=
      fun t _ => (hderiv_gD r t).continuousAt.continuousWithinAt
    have hmem : (0 : ℝ) ∈ Set.Ioo (gD r (1 - δ)) (gD r 1) := ⟨hg_left, hg_right⟩
    have hle1 : 1 - δ ≤ 1 := by dsimp only [δ]; norm_num
    obtain ⟨s₀, hs₀, hgs₀⟩ := intermediate_value_Ioo hle1 hg_cont hmem
    exact ⟨s₀, hs₀, hgs₀⟩
  -- Define s(r) using Classical.choose
  let s : ℝ → ℝ := fun r =>
    if h : 0 < r ∧ r ≤ r₀ then Classical.choose (hex_root r h.1 h.2) else 1
  have hs_spec : ∀ r : ℝ, 0 < r → r ≤ r₀ → s r ∈ Set.Ioo (1 - δ) 1 ∧ gD r (s r) = 0 := by
    intro r hr0 hr
    have hs_eq : s r = Classical.choose (hex_root r hr0 hr) := by
      simp [s, hr0, hr]
    rw [hs_eq]
    exact Classical.choose_spec (hex_root r hr0 hr)
  -- Strict monotonicity of gD r on [1 - δ, 1 + δ]
  have hgD_strictMono : ∀ r : ℝ, 0 < r → r ≤ r₀ → StrictMonoOn (gD r) (Set.Icc (1 - δ) (1 + δ)) := by
    intro r hr0 hr
    refine strictMonoOn_of_deriv_pos (convex_Icc (1 - δ) (1 + δ))
      (fun t _ => (hderiv_gD r t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv_gD r t).deriv]
    have ht_abs : |t - 1| ≤ δ := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    exact lt_of_lt_of_le (by positivity) (hgD'_pos r hr0 hr t ht_abs)
  -- Strict global minimizer of F_r(x) = shellM x * B(r ‖x‖) on s(r) • U
  have hglobal_min : ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ x : E4,
      shellM (s r • stdBasis 0) * radialB lawZ (r * s r) ≤ shellM x * radialB lawZ (r * ‖x‖) ∧
      (shellM x * radialB lawZ (r * ‖x‖) = shellM (s r • stdBasis 0) * radialB lawZ (r * s r) ↔
        x ∈ (fun u : E4 => s r • u) '' (shellU : Set E4)) := by
    intro r hr0 hr x
    have ⟨hs_Ioo, hs_zero⟩ := hs_spec r hr0 hr
    have hs_pos : 0 < s r := by
      have h1 : 1 - δ < s r := hs_Ioo.1
      dsimp only [δ] at h1; linarith
    have hs_mem_Icc : s r ∈ Set.Icc (1 - δ) (1 + δ) := ⟨hs_Ioo.1.le, by linarith [hs_Ioo.2, hδ_pos]⟩
    -- 1D strict minimum of φ_r on [1 - δ, 1 + δ] at s r
    have h1d_min : ∀ t ∈ Set.Icc (1 - δ) (1 + δ),
        shellM (s r • stdBasis 0) * radialB lawZ (r * s r) ≤
          shellM (t • stdBasis 0) * radialB lawZ (r * t) ∧
        (t ≠ s r → shellM (s r • stdBasis 0) * radialB lawZ (r * s r) <
          shellM (t • stdBasis 0) * radialB lawZ (r * t)) := by
      intro t ht
      by_cases hteq : t = s r
      · subst hteq; exact ⟨le_rfl, fun h => absurd rfl h⟩
      · have hlt : shellM (s r • stdBasis 0) * radialB lawZ (r * s r) <
            shellM (t • stdBasis 0) * radialB lawZ (r * t) := by
          rcases lt_or_gt_of_ne hteq with hts | hst
          · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
              (fun u => shellM (u • stdBasis 0) * radialB lawZ (r * u)) (gD r) hts
              (fun u _ => (hderiv_φ r u).continuousAt.continuousWithinAt)
              (fun u _ => hderiv_φ r u)
            have hξ_mem : ξ ∈ Set.Icc (1 - δ) (1 + δ) := ⟨le_trans ht.1 hξ.1.le, le_trans hξ.2.le hs_mem_Icc.2⟩
            have hneg : gD r ξ < 0 := by
              rw [← hs_zero]; exact hgD_strictMono r hr0 hr hξ_mem hs_mem_Icc hξ.2
            have hdiff := (eq_div_iff (sub_pos.mpr hts).ne').mp hslope
            nlinarith [sub_pos.mpr hts]
          · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
              (fun u => shellM (u • stdBasis 0) * radialB lawZ (r * u)) (gD r) hst
              (fun u _ => (hderiv_φ r u).continuousAt.continuousWithinAt)
              (fun u _ => hderiv_φ r u)
            have hξ_mem : ξ ∈ Set.Icc (1 - δ) (1 + δ) := ⟨le_trans hs_mem_Icc.1 hξ.1.le, le_trans hξ.2.le ht.2⟩
            have hpos : 0 < gD r ξ := by
              rw [← hs_zero]; exact hgD_strictMono r hr0 hr hs_mem_Icc hξ_mem hξ.1
            have hdiff := (eq_div_iff (sub_pos.mpr hst).ne').mp hslope
            nlinarith [sub_pos.mpr hst]
        exact ⟨hlt.le, fun _ => hlt⟩
    -- Notice F_r(s(r) • e₀) ≤ F_r(e₀) = -(1/3) B(r)
    have hmin_le_e0 : shellM (s r • stdBasis 0) * radialB lawZ (r * s r) ≤ -(1 / 3 : ℝ) * radialB lawZ r := by
      have h1 := (h1d_min 1 ⟨by norm_num [δ], by norm_num [δ]⟩).1
      have hm1 : shellM ((1 : ℝ) • stdBasis 0) = -(1 / 3 : ℝ) := by rw [shellM_smul_stdBasis]; simp [m1, Real.cos_pi]; ring
      rw [hm1, mul_one] at h1; exact h1
    -- Also B(r) is close to 1
    have h1subBr : 1 - radialB lawZ r ≤ (Real.pi ^ 2 / 2) * r ^ 2 := by
      have h1 := h1subB_le r
      have hmul := mul_le_mul_of_nonneg_right (show 2 * Real.pi ^ 2 * γ ≤ Real.pi ^ 2 / 2 by nlinarith [sq_nonneg Real.pi]) (sq_nonneg r)
      linarith
    have hBr_pos : 0 < radialB lawZ r := by
      have h1 : (Real.pi ^ 2 / 2) * r ^ 2 < 1 := by
        have hr_le : r ≤ 1 / (100 * Real.pi ^ 2) := hr.trans hr0_le_small
        have hr_le1 : r ≤ 1 := by
          have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
          exact hr_le.trans (by rw [div_le_one (by positivity)]; linarith)
        have hr2_le : r ^ 2 ≤ 1 / (100 * Real.pi ^ 2) := by
          have := mul_le_mul hr_le hr_le1 hr0.le (by positivity)
          linarith [show r ^ 2 = r * r by ring]
        have hmul := mul_le_mul_of_nonneg_left hr2_le (show (0 : ℝ) ≤ Real.pi ^ 2 / 2 by positivity)
        have hsimp : Real.pi ^ 2 / 2 * (1 / (100 * Real.pi ^ 2)) = 1 / 200 := by
          field_simp [Real.pi_ne_zero]; ring
        linarith
      linarith
    -- Check if x is near some u ∈ shellU or far from all u ∈ shellU
    by_cases hnear : ∃ u ∈ shellU, dist x u < δ
    · obtain ⟨u, hu, hdist⟩ := hnear
      obtain ⟨g, hgsym, hgu⟩ := shellU_transitive hu
      let y : E4 := g.symm x
      have hy_dist : dist y (stdBasis 0) < 1 / 24 := by
        have h1 : dist y (stdBasis 0) = dist (g y) (g (stdBasis 0)) := (g.dist_map _ _).symm
        rw [h1, g.apply_symm_apply, hgu]; exact hdist
      have hy_norm_mem : ‖y‖ ∈ Set.Icc (1 - δ) (1 + δ) := by
        have h1 : |‖y‖ - 1| ≤ dist y (stdBasis 0) := by
          simpa [dist_eq_norm, norm_stdBasis] using abs_norm_sub_norm_le y (stdBasis 0)
        have h2 := abs_le.mp (h1.trans hy_dist.le)
        dsimp only [δ]; exact ⟨by linarith, by linarith⟩
      have hBy_pos : 0 < radialB lawZ (r * ‖y‖) := by
        have h1 := h1subB_le (r * ‖y‖)
        have hrt : r * ‖y‖ ≤ tB := by
          have hy_le2 : ‖y‖ ≤ 2 := by
            have := hy_norm_mem.2; dsimp only [δ] at this; linarith
          have hr_tB : r ≤ tB / 2 := hr.trans hr0_le_tB2
          have := mul_le_mul hr_tB hy_le2 (norm_nonneg y) (by positivity)
          linarith
        have hsq : (r * ‖y‖) ^ 2 ≤ 1 / (64 * Real.pi ^ 2) := by
          have hmul := mul_le_mul hrt hrt (mul_nonneg hr0.le (norm_nonneg y)) htB_pos.le
          have htB2 : tB ^ 2 = 1 / (64 * Real.pi ^ 2) := by dsimp only [tB]; ring
          rw [← sq, ← sq, htB2] at hmul; exact hmul
        have h2 : 2 * Real.pi ^ 2 * γ * (r * ‖y‖) ^ 2 ≤ 1 / 2 := by
          have h1' : 2 * Real.pi ^ 2 * γ ≤ Real.pi ^ 2 / 2 := by nlinarith [sq_nonneg Real.pi]
          have h2' := mul_le_mul h1' hsq (sq_nonneg _) (show (0 : ℝ) ≤ Real.pi ^ 2 / 2 by positivity)
          have hsimp : Real.pi ^ 2 / 2 * (1 / (64 * Real.pi ^ 2)) = 1 / 128 := by
            field_simp [Real.pi_ne_zero]; ring
          linarith
        linarith
      have hMx_eq : shellM x * radialB lawZ (r * ‖x‖) = shellM y * radialB lawZ (r * ‖y‖) := by
        have hgx : g y = x := g.apply_symm_apply x
        rw [← hgx, shellM_comp_sym hgsym, g.norm_map]
      have hpol := shellM_ge_radial_near_stdBasis hy_dist
      have hperp_nn : 0 ≤ ‖y‖ ^ 2 - (y 0) ^ 2 := by
        have h1 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
        rw [← sq_abs (y 0)]; nlinarith [abs_nonneg (y 0), norm_nonneg y]
      have hstepA : shellM (‖y‖ • stdBasis 0) * radialB lawZ (r * ‖y‖) ≤ shellM y * radialB lawZ (r * ‖y‖) := by
        have hle : shellM (‖y‖ • stdBasis 0) ≤ shellM y := by nlinarith [sq_nonneg Real.pi]
        exact mul_le_mul_of_nonneg_right hle hBy_pos.le
      have hstepB := h1d_min ‖y‖ hy_norm_mem
      rw [hMx_eq]
      refine ⟨hstepB.1.trans hstepA, ⟨?_, ?_⟩⟩
      · intro heq
        have hnorm_eq : ‖y‖ = s r := by
          by_contra hne
          linarith [hstepB.2 hne, hstepA]
        have hM_eq : shellM y = shellM (‖y‖ • stdBasis 0) := by
          have := mul_right_cancel₀ hBy_pos.ne' (show shellM y * radialB lawZ (r * ‖y‖) =
            shellM (‖y‖ • stdBasis 0) * radialB lawZ (r * ‖y‖) by rw [heq, hnorm_eq])
          exact this
        have hperp0 : ‖y‖ ^ 2 - (y 0) ^ 2 = 0 := by
          have hle : (Real.pi ^ 2 / 36) * (‖y‖ ^ 2 - (y 0) ^ 2) ≤ 0 := by linarith only [hpol, hM_eq]
          exact le_antisymm (nonpos_of_mul_nonpos_right hle (by positivity)) hperp_nn
        have hy_rest : y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 := by
          rw [norm_sq_E4, Fin.sum_univ_four] at hperp0
          have h1 : (y 1) ^ 2 = 0 := by linarith only [hperp0, sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
          have h2 : (y 2) ^ 2 = 0 := by linarith only [hperp0, sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
          have h3 : (y 3) ^ 2 = 0 := by linarith only [hperp0, sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
          exact ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2, sq_eq_zero_iff.mp h3⟩
        have hy0_pos : 0 < y 0 := by
          have h1 : |y 0 - 1| ≤ ‖y - stdBasis 0‖ := by
            simpa [Real.norm_eq_abs, stdBasis] using PiLp.norm_apply_le (y - stdBasis 0) 0
          have h2 : |y 0 - 1| < 1 / 24 := lt_of_le_of_lt h1 (by simpa [dist_eq_norm] using hy_dist)
          linarith only [(abs_lt.mp h2).1]
        have hy0_eq : y 0 = s r := by
          have hsq : (y 0) ^ 2 = (s r) ^ 2 := by rw [← hnorm_eq]; linarith only [hperp0]
          exact (sq_eq_sq₀ hy0_pos.le hs_pos.le).mp hsq
        have hy_eq : y = s r • stdBasis 0 := by
          ext i; fin_cases i
          · simp [stdBasis, hy0_eq]
          · simp [stdBasis, hy_rest.1]
          · simp [stdBasis, hy_rest.2.1]
          · simp [stdBasis, hy_rest.2.2]
        refine ⟨u, hu, ?_⟩
        calc s r • u = g (s r • stdBasis 0) := by rw [map_smul, hgu]
          _ = g y := by rw [hy_eq]
          _ = x := g.apply_symm_apply x
      · rintro ⟨v, hv, hxv⟩
        rw [← hMx_eq, ← hxv]
        dsimp only
        obtain ⟨g', hg'sym, hg'v⟩ := shellU_transitive hv
        have hgx : g' (s r • stdBasis 0) = s r • v := by rw [map_smul, hg'v]
        rw [← hgx, shellM_comp_sym hg'sym, g'.norm_map, norm_smul, norm_stdBasis, mul_one,
          Real.norm_of_nonneg hs_pos.le]
    · push Not at hnear
      have hstrict : shellM (s r • stdBasis 0) * radialB lawZ (r * s r) <
          shellM x * radialB lawZ (r * ‖x‖) := by
        by_cases hBx_le : radialB lawZ (r * ‖x‖) ≤ 0
        · -- Case A: B(r ‖x‖) ≤ 0 -> F_r(x) ≥ -1/π > -(1/3) B(r)
          have hM_le1 : shellM x ≤ 1 := by
            rw [← fourierCos_uniformShell]
            haveI := uniformShell_isEvenProb.1
            exact (abs_le.mp (fourierCos_abs_le_one x)).2
          have hF_ge : -(1 / Real.pi) ≤ shellM x * radialB lawZ (r * ‖x‖) := by
            have h1 := hB_ge_neg_pi (r * ‖x‖)
            have h2 := mul_le_mul_of_nonpos_right hM_le1 hBx_le
            linarith only [h1, h2]
          have hBr_gt : 3 / Real.pi < radialB lawZ r := by
            have hr2 : r ^ 2 ≤ (1 - 3 / Real.pi) / (2 * Real.pi ^ 2) :=
              (by nlinarith only [hr, hr0] : r ^ 2 ≤ r₀ ^ 2).trans hr0_sq_pi
            have h1 := mul_le_mul_of_nonneg_left hr2 (show (0 : ℝ) ≤ Real.pi ^ 2 / 2 by positivity)
            have hsimp : Real.pi ^ 2 / 2 * ((1 - 3 / Real.pi) / (2 * Real.pi ^ 2)) = (1 - 3 / Real.pi) / 4 := by
              field_simp [Real.pi_ne_zero]; ring
            have hpi3 : 0 < 1 - 3 / Real.pi := by
              have : 3 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr Real.pi_gt_three; linarith
            linarith only [h1subBr, h1, hsimp, hpi3]
          have hlt_pi : -(1 / 3 : ℝ) * radialB lawZ r < -(1 / Real.pi) := by
            have := mul_lt_mul_of_neg_left hBr_gt (by norm_num : -(1 / 3 : ℝ) < 0)
            linarith only [this, show -(1 / 3 : ℝ) * (3 / Real.pi) = -(1 / Real.pi) by ring]
          exact lt_of_le_of_lt hmin_le_e0 (lt_of_lt_of_le hlt_pi hF_ge)
        · push Not at hBx_le
          by_cases hnorm1 : 1 < ‖x‖
          · -- Case B: ‖x‖ > 1 and B(r ‖x‖) > 0 -> B(r ‖x‖) < B(r)
            have hBx_lt_Br : radialB lawZ (r * ‖x‖) < radialB lawZ r := by
              by_cases hle_tB : r * ‖x‖ ≤ tB
              · have hr_lt : r < r * ‖x‖ := by nlinarith only [hr0, hnorm1]
                have hr_le_tB : r ≤ tB := hr_lt.le.trans hle_tB
                exact hB_strictAnti ⟨hr0.le, hr_le_tB⟩ ⟨by positivity, hle_tB⟩ hr_lt
              · push Not at hle_tB
                have htail := hB_tail (r * ‖x‖) hle_tB.le
                have hBr_gt : 1 - εB < radialB lawZ r := by
                  have hr2 : r ^ 2 ≤ εB / (2 * Real.pi ^ 2) := (by nlinarith only [hr, hr0] : r ^ 2 ≤ r₀ ^ 2).trans hr0_sq_eps
                  have h1 := mul_le_mul_of_nonneg_left hr2 (show (0 : ℝ) ≤ Real.pi ^ 2 / 2 by positivity)
                  have hsimp : Real.pi ^ 2 / 2 * (εB / (2 * Real.pi ^ 2)) = εB / 4 := by
                    field_simp [Real.pi_ne_zero]; ring
                  linarith only [h1subBr, h1, hsimp, hεB_pos]
                linarith only [htail, hBr_gt]
            have hM_ge : -(1 / 3 : ℝ) ≤ shellM x := shellM_ge_neg_one_third x
            have h1 : -(1 / 3 : ℝ) * radialB lawZ (r * ‖x‖) ≤ shellM x * radialB lawZ (r * ‖x‖) :=
              mul_le_mul_of_nonneg_right hM_ge hBx_le.le
            linarith only [hmin_le_e0, hBx_lt_Br, h1]
          · push Not at hnorm1
            -- Case C: ‖x‖ ≤ 1 and far from U -> shellM x ≥ -1/3 + η₀
            have hM_ge := hM_gap x hnorm1 hnear
            have hBx_le1' : radialB lawZ (r * ‖x‖) ≤ 1 := by
              obtain ⟨hprob, _, _⟩ := lawZ_props hlaw
              have hint_cos : Integrable (fun z : E4 => Real.cos (2 * Real.pi * (r * ‖x‖) * z 0)) lawZ :=
                Integrable.of_bound (Real.continuous_cos.comp
                  (continuous_const.mul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)))).aestronglyMeasurable 1
                  (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
              calc radialB lawZ (r * ‖x‖) ≤ ∫ _z : E4, (1 : ℝ) ∂lawZ :=
                    integral_mono hint_cos (integrable_const 1) (fun _ => Real.cos_le_one _)
                _ = 1 := by simp
            have hF_ge : -(1 / 3 : ℝ) * radialB lawZ r < shellM x * radialB lawZ (r * ‖x‖) := by
              have hr2 : r ^ 2 ≤ η₀ / Real.pi ^ 2 := (by nlinarith only [hr, hr0] : r ^ 2 ≤ r₀ ^ 2).trans hr0_sq_eta
              have h1sub : (1 / 3 : ℝ) * (1 - radialB lawZ r) ≤ η₀ / 6 := by
                have h1 := mul_le_mul_of_nonneg_left hr2 (show (0 : ℝ) ≤ Real.pi ^ 2 / 6 by positivity)
                have hsimp : Real.pi ^ 2 / 6 * (η₀ / Real.pi ^ 2) = η₀ / 6 := by
                  field_simp [Real.pi_ne_zero]
                linarith only [h1subBr, h1, hsimp]
              by_cases hneg : -(1 / 3 : ℝ) + η₀ ≤ 0
              · have hmul1 : (-(1 / 3 : ℝ) + η₀) * radialB lawZ (r * ‖x‖) ≤ shellM x * radialB lawZ (r * ‖x‖) :=
                  mul_le_mul_of_nonneg_right hM_ge hBx_le.le
                have hmul2 : -(1 / 3 : ℝ) + η₀ ≤ (-(1 / 3 : ℝ) + η₀) * radialB lawZ (r * ‖x‖) := by
                  nlinarith only [hneg, hBx_le1']
                linarith only [hmul1, hmul2, h1sub, hη₀_pos]
              · push Not at hneg
                have hpos : 0 < shellM x * radialB lawZ (r * ‖x‖) := mul_pos (lt_of_lt_of_le hneg hM_ge) hBx_le
                linarith only [hpos, hBr_pos]
            linarith only [hmin_le_e0, hF_ge]
      refine ⟨hstrict.le, ⟨fun heq => absurd heq hstrict.ne', ?_⟩⟩
      rintro ⟨u, hu, rfl⟩
      have hdist_u : dist (s r • u) u < δ := by
        rw [dist_eq_norm, show s r • u - u = (s r - 1) • u by rw [sub_smul, one_smul],
          norm_smul, norm_eq_one_of_mem_shellU hu, mul_one, Real.norm_eq_abs]
        rw [abs_lt]; constructor <;> linarith [hs_Ioo.1, hs_Ioo.2]
      exact absurd hdist_u (not_lt.mpr (hnear u hu))
  -- Shared helper: Integrability of x ↦ shellM x * radialB lawZ (r * ‖x‖) under any prob measure
  have hint_F_any : ∀ (r : ℝ) (lam : Measure E4) [IsProbabilityMeasure lam],
      Integrable (fun x : E4 => shellM x * radialB lawZ (r * ‖x‖)) lam := by
    intro r lam _
    have := uniformShell_isEvenProb.1
    have hM : Continuous shellM := by
      rw [show shellM = fourierCos uniformShell from funext fun x => (fourierCos_uniformShell x).symm]
      exact fourierCos_continuous
    have hB : Continuous (radialB lawZ) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radialB hlaw t).continuousAt
    refine Integrable.of_bound (hM.mul (hB.comp (continuous_const.mul continuous_norm))).aestronglyMeasurable 1
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |shellM x| ≤ 1 := by rw [← fourierCos_uniformShell]; exact fourierCos_abs_le_one x
    have h2 : |radialB lawZ (r * ‖x‖)| ≤ 1 := by
      obtain ⟨hprobZ, _, _⟩ := lawZ_props hlaw
      calc |∫ z, Real.cos (2 * Real.pi * (r * ‖x‖) * z 0) ∂lawZ|
          ≤ ∫ z, |Real.cos (2 * Real.pi * (r * ‖x‖) * z 0)| ∂lawZ := abs_integral_le_integral_abs
        _ ≤ ∫ _z, (1 : ℝ) ∂lawZ := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (integrable_const 1) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
        _ = 1 := by simp
    nlinarith only [h1, h2, abs_nonneg (shellM x), abs_nonneg (radialB lawZ (r * ‖x‖))]
  have hcost_formula : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      costI (thickenedShell lawZ r) =
        1 / 4 + (3 / 4 : ℝ) * shellM (s r • stdBasis 0) * radialB lawZ (r * s r) := by
    intro r hr0 hr
    have := isProbabilityMeasure_thickenedShell hlaw r
    apply le_antisymm
    · have hadm : Admissible (weightOf (uniformDilatedShell (s r))) := by
        have heq : weightOf (uniformDilatedShell (s r)) = fun ξ => shellH (s r • ξ) := by
          ext ξ; rw [weightOf, fourierCos_uniformDilatedShell, shellH]
        rw [heq]; exact admissible_rescale shellH_admissible (s r)
      have hle := costI_le_of_admissible (thickenedShell lawZ r) hadm
      have := (uniformDilatedShell_isEvenProb (s r)).1
      rw [integral_weightOf_thickenedShell hlaw r (uniformDilatedShell (s r))] at hle
      have hae_unif : ∀ᵐ x ∂uniformDilatedShell (s r),
          shellM x * radialB lawZ (r * ‖x‖) = shellM (s r • stdBasis 0) * radialB lawZ (r * s r) := by
        filter_upwards [ae_iff.mpr (uniformDilatedShell_compl_eq_zero (s r))] with x hx
        exact (hglobal_min r hr0 hr x).2.mpr hx
      rw [integral_congr_ae hae_unif, integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
      linarith only [hle]
    · have hne : {v : ℝ | ∃ h : E4 → ℝ, Admissible h ∧ v = ∫ ξ, h ξ ∂thickenedShell lawZ r}.Nonempty :=
        ⟨∫ ξ, shellH ξ ∂thickenedShell lawZ r, shellH, shellH_admissible, rfl⟩
      apply le_csInf hne
      rintro v ⟨h, ⟨_, lam, ⟨hprob_lam, _⟩, hlam⟩, rfl⟩
      have hrew : (∫ ξ, h ξ ∂thickenedShell lawZ r) = ∫ ξ, weightOf lam ξ ∂thickenedShell lawZ r :=
        integral_congr_ae (ae_of_all _ hlam)
      rw [hrew, integral_weightOf_thickenedShell hlaw r lam]
      have hmono : shellM (s r • stdBasis 0) * radialB lawZ (r * s r) ≤
          ∫ x : E4, shellM x * radialB lawZ (r * ‖x‖) ∂lam := by
        calc shellM (s r • stdBasis 0) * radialB lawZ (r * s r)
            = ∫ _x : E4, (shellM (s r • stdBasis 0) * radialB lawZ (r * s r)) ∂lam := by simp
          _ ≤ ∫ x : E4, shellM x * radialB lawZ (r * ‖x‖) ∂lam :=
              integral_mono (integrable_const _) (hint_F_any r lam) (fun x => (hglobal_min r hr0 hr x).1)
      linarith only [hmono]
  have hs_rough : ∀ r : ℝ, 0 < r → r ≤ r₀ → 1 - s r ≤ 48 * r ^ 2 := by
    intro r hr0 hr
    have ⟨hs_Ioo, hs_zero⟩ := hs_spec r hr0 hr
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (gD r) (gD' r) hs_Ioo.2
      (fun u _ => (hderiv_gD r u).continuousAt.continuousWithinAt) (fun u _ => hderiv_gD r u)
    have hξ_abs : |ξ - 1| ≤ δ := by
      rw [abs_le]; constructor <;> linarith only [hs_Ioo.1, hs_Ioo.2, hξ.1, hξ.2, hδ_pos]
    have hlb := hgD'_pos r hr0 hr ξ hξ_abs
    have hg1 : gD r 1 ≤ 2 * Real.pi ^ 2 * r ^ 2 := by
      have hm1'1 : m1' 1 = 0 := by simp [m1', Real.sin_pi]
      have hm11 : m1 1 = -(1 / 3 : ℝ) := by simp [m1, Real.cos_pi]; ring
      have htay := (radialB_taylor hlaw r).2.1
      rw [abs_of_pos hr0] at htay
      change |radialB' lawZ r - -(4 * Real.pi ^ 2 * γ * r)| ≤ (8 / 3 : ℝ) * Real.pi ^ 4 * r ^ 3 at htay
      have hB'_lb : -(6 * Real.pi ^ 2 * r) ≤ radialB' lawZ r := by
        have h1 := (abs_le.mp htay).1
        have hpir : Real.pi * r ≤ 1 := by
          have hle := mul_le_mul_of_nonneg_left (hr.trans hr0_le_tB2) Real.pi_pos.le
          have hsimp : Real.pi * (tB / 2) = 1 / 16 := by dsimp only [tB]; field_simp [Real.pi_ne_zero]; ring
          linarith only [hle, hsimp]
        have hr2 : Real.pi ^ 2 * r ^ 2 ≤ 1 := by
          have := mul_le_mul hpir hpir (mul_pos Real.pi_pos hr0).le zero_le_one
          linarith only [this, show Real.pi * r * (Real.pi * r) = Real.pi ^ 2 * r ^ 2 by ring]
        have h3 : (8 / 3 : ℝ) * Real.pi ^ 4 * r ^ 3 ≤ (8 / 3 : ℝ) * Real.pi ^ 2 * r := by
          have := mul_le_mul_of_nonneg_left hr2 (show (0 : ℝ) ≤ (8 / 3 : ℝ) * Real.pi ^ 2 * r by positivity)
          linarith only [this, show (8 / 3 : ℝ) * Real.pi ^ 2 * r * (Real.pi ^ 2 * r ^ 2) = (8 / 3 : ℝ) * Real.pi ^ 4 * r ^ 3 by ring]
        have hlead : 4 * Real.pi ^ 2 * γ * r ≤ Real.pi ^ 2 * r := by
          have hmul := mul_le_mul_of_nonneg_right (show 4 * γ ≤ 1 by linarith only [hγ_bounds.2])
            (show (0 : ℝ) ≤ Real.pi ^ 2 * r by positivity)
          linarith only [hmul, show 4 * γ * (Real.pi ^ 2 * r) = 4 * Real.pi ^ 2 * γ * r by ring]
        have hpi2r : 0 ≤ Real.pi ^ 2 * r := by positivity
        linarith only [h1, h3, hlead, hpi2r]
      dsimp only [gD]; rw [hm1'1, hm11, mul_one, zero_mul, zero_add]
      have hmul := mul_le_mul_of_nonneg_left hB'_lb hr0.le
      linarith only [hmul, show r * (-(6 * Real.pi ^ 2 * r)) = -(6 * Real.pi ^ 2 * r ^ 2) by ring]
    have heq := (eq_div_iff (sub_pos.mpr hs_Ioo.2).ne').mp hslope
    rw [hs_zero, sub_zero] at heq
    have hmul : (Real.pi ^ 2 / 24) * (1 - s r) ≤ 2 * Real.pi ^ 2 * r ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hlb (sub_pos.mpr hs_Ioo.2).le
      linarith only [h1, heq, hg1]
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    nlinarith only [hmul, hpi2]
  -- Assemble all parts of Theorem 2 for this lawZ
  refine ⟨s, r₀, δ, hr₀_pos, hδ_pos, ?_, ?_, ?_⟩
  · intro r hr0 hr
    have ⟨hs_Ioo, hs_zero⟩ := hs_spec r hr0 hr
    have hcost_eq := hcost_formula r hr0 hr
    have := isProbabilityMeasure_thickenedShell hlaw r
    refine ⟨?_, ?_, ?_, hcost_eq, ?_, ?_⟩
    · rw [abs_lt]; constructor <;> linarith only [hs_Ioo.1, hs_Ioo.2, hδ_pos]
    · rw [(hderiv_φ r (s r)).deriv]; exact hs_zero
    · intro t ht hdt
      rw [(hderiv_φ r t).deriv] at hdt
      have ht_mem : t ∈ Set.Icc (1 - δ) (1 + δ) := ⟨by linarith only [(abs_lt.mp ht).1], by linarith only [(abs_lt.mp ht).2]⟩
      have hs_mem : s r ∈ Set.Icc (1 - δ) (1 + δ) := ⟨hs_Ioo.1.le, by linarith only [hs_Ioo.2, hδ_pos]⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd (hs_zero ▸ hdt) (ne_of_lt (hgD_strictMono r hr0 hr ht_mem hs_mem hlt))
      · exact absurd (hs_zero ▸ hdt) (ne_of_gt (hgD_strictMono r hr0 hr hs_mem ht_mem hgt))
    · refine ⟨uniformDilatedShell_isEvenProb (s r), ?_, ?_⟩
      · have heq : weightOf (uniformDilatedShell (s r)) = fun ξ => shellH (s r • ξ) := by
          ext ξ; rw [weightOf, fourierCos_uniformDilatedShell, shellH]
        rw [heq]; exact admissible_rescale shellH_admissible (s r)
      · have := (uniformDilatedShell_isEvenProb (s r)).1
        rw [integral_weightOf_thickenedShell hlaw r (uniformDilatedShell (s r)), hcost_eq]
        have hae_unif : ∀ᵐ x ∂uniformDilatedShell (s r),
            shellM x * radialB lawZ (r * ‖x‖) = shellM (s r • stdBasis 0) * radialB lawZ (r * s r) := by
          filter_upwards [ae_iff.mpr (uniformDilatedShell_compl_eq_zero (s r))] with x hx
          exact (hglobal_min r hr0 hr x).2.mpr hx
        rw [integral_congr_ae hae_unif, integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
    · rintro lam ⟨⟨hprob_lam, _⟩, _, hopt⟩
      rw [integral_weightOf_thickenedShell hlaw r lam, hcost_eq] at hopt
      have hint_eq : ∫ x : E4, (shellM x * radialB lawZ (r * ‖x‖) -
          shellM (s r • stdBasis 0) * radialB lawZ (r * s r)) ∂lam = 0 := by
        rw [integral_sub (hint_F_any r lam) (integrable_const _)]
        simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
        linarith only [hopt]
      have hae_zero : ∀ᵐ x ∂lam, shellM x * radialB lawZ (r * ‖x‖) -
          shellM (s r • stdBasis 0) * radialB lawZ (r * s r) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sub_nonneg.mpr (hglobal_min r hr0 hr x).1)
          ((hint_F_any r lam).sub (integrable_const _))).mp hint_eq
      exact ae_iff.mp (hae_zero.mono fun x hx => (hglobal_min r hr0 hr x).2.mp (sub_eq_zero.mp hx))
  · -- Asymptotic for costI (thickenedShell lawZ r) = (π² γ / 2) r² + O(r⁴)
    rw [Asymptotics.isBigO_iff]
    refine ⟨100 * Real.pi ^ 4, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r hr
    have hr0 : 0 < r := hr.1
    have hr1 : r ≤ r₀ := hr.2.le
    have ⟨hs_Ioo, _⟩ := hs_spec r hr0 hr1
    have hs_pos : 0 < s r := by
      have h1 := hs_Ioo.1; dsimp only [δ] at h1; linarith only [h1]
    have hs_diff : 1 - s r ≤ 48 * r ^ 2 := hs_rough r hr0 hr1
    have hcost_eq := hcost_formula r hr0 hr1
    -- Upper bound: costI ≤ (1 - B(r)) / 4 ≤ (π² γ / 2) r²
    have hupper : costI (thickenedShell lawZ r) ≤ (Real.pi ^ 2 * γ / 2) * r ^ 2 := by
      have h1 : costI (thickenedShell lawZ r) ≤ (1 - radialB lawZ r) / 4 := by
        have hmin := (hglobal_min r hr0 hr1 (stdBasis 0)).1
        have hm1 : shellM (stdBasis 0) = -(1 / 3 : ℝ) := by
          have := shellM_smul_stdBasis 1; rw [one_smul] at this; rw [this]; simp [m1, Real.cos_pi]; ring
        rw [hm1, norm_stdBasis, mul_one] at hmin
        linarith only [hcost_eq, hmin]
      linarith only [h1, h1subB_le r]
    -- Lower bound: M(s(r) e₀) ≥ -1/3 and B(r s(r)) ≤ 1 - 2π² γ r² (s r)² + (2/3) π⁴ r⁴ (s r)⁴
    have hlower : (Real.pi ^ 2 * γ / 2) * r ^ 2 - 100 * Real.pi ^ 4 * r ^ 4 ≤
        costI (thickenedShell lawZ r) := by
      have hM_ge : -(1 / 3 : ℝ) ≤ shellM (s r • stdBasis 0) := shellM_ge_neg_one_third _
      have hB_pos : 0 < radialB lawZ (r * s r) := by
        have h1 := h1subB_le (r * s r)
        have hrt : r * s r ≤ tB := by
          have hle := hr1.trans hr0_le_tB2
          have := mul_le_mul hle hs_Ioo.2.le hs_pos.le (by positivity)
          linarith only [this, htB_pos]
        have hsq : (r * s r) ^ 2 ≤ 1 / (64 * Real.pi ^ 2) := by
          have hmul := mul_le_mul hrt hrt (mul_pos hr0 hs_pos).le htB_pos.le
          have htB2 : tB ^ 2 = 1 / (64 * Real.pi ^ 2) := by dsimp only [tB]; ring
          rw [← sq, ← sq, htB2] at hmul; exact hmul
        have h2 : 2 * Real.pi ^ 2 * γ * (r * s r) ^ 2 ≤ 1 / 2 := by
          have h1' : 2 * Real.pi ^ 2 * γ ≤ Real.pi ^ 2 / 2 := by nlinarith only [hγ_bounds.2, sq_nonneg Real.pi]
          have h2' := mul_le_mul h1' hsq (sq_nonneg _) (show (0 : ℝ) ≤ Real.pi ^ 2 / 2 by positivity)
          have hsimp : Real.pi ^ 2 / 2 * (1 / (64 * Real.pi ^ 2)) = 1 / 128 := by
            field_simp [Real.pi_ne_zero]; ring
          linarith only [h2', hsimp]
        linarith only [h1, h2]
      have hcost_ge : (1 - radialB lawZ (r * s r)) / 4 ≤ costI (thickenedShell lawZ r) := by
        have := mul_le_mul_of_nonneg_right hM_ge hB_pos.le
        linarith only [hcost_eq, this]
      have hB_ub := (abs_le.mp (radialB_taylor hlaw (r * s r)).1).2
      change radialB lawZ (r * s r) - (1 - 2 * Real.pi ^ 2 * γ * (r * s r) ^ 2) ≤
        (2 / 3 : ℝ) * Real.pi ^ 4 * (r * s r) ^ 4 at hB_ub
      have hsr4 : (r * s r) ^ 4 ≤ r ^ 4 := by
        have h1 : r * s r ≤ r := mul_le_of_le_one_right hr0.le hs_Ioo.2.le
        have h2 : (r * s r) ^ 2 ≤ r ^ 2 := by
          have := mul_le_mul h1 h1 (mul_pos hr0 hs_pos).le hr0.le; rwa [← sq, ← sq] at this
        have h4 := mul_le_mul h2 h2 (sq_nonneg _) (sq_nonneg _)
        linarith only [h4, show (r * s r) ^ 2 * (r * s r) ^ 2 = (r * s r) ^ 4 by ring,
          show r ^ 2 * r ^ 2 = r ^ 4 by ring]
      have hsr2 : 1 - (s r) ^ 2 ≤ 96 * r ^ 2 := by
        have : 1 - (s r) ^ 2 = (1 - s r) * (1 + s r) := by ring
        nlinarith only [this, hs_diff, hs_Ioo.2, hs_pos]
      have hpi4 : Real.pi ^ 2 ≤ Real.pi ^ 4 := by
        have h1 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
        have := mul_le_mul_of_nonneg_left h1 (sq_nonneg Real.pi)
        linarith only [this, show Real.pi ^ 2 * Real.pi ^ 2 = Real.pi ^ 4 by ring]
      have hr4_nn : 0 ≤ r ^ 4 := by positivity
      have hdiff_s2 : 2 * Real.pi ^ 2 * γ * r ^ 2 - 2 * Real.pi ^ 2 * γ * (r * s r) ^ 2 ≤
          48 * Real.pi ^ 2 * r ^ 4 := by
        have hid : 2 * Real.pi ^ 2 * γ * r ^ 2 - 2 * Real.pi ^ 2 * γ * (r * s r) ^ 2 =
            2 * Real.pi ^ 2 * γ * r ^ 2 * (1 - (s r) ^ 2) := by ring
        rw [hid]
        have h1 : 2 * Real.pi ^ 2 * γ * r ^ 2 ≤ (Real.pi ^ 2 / 2) * r ^ 2 := by
          have := mul_le_mul_of_nonneg_right (show 2 * Real.pi ^ 2 * γ ≤ Real.pi ^ 2 / 2 by nlinarith only [hγ_bounds.2, sq_nonneg Real.pi]) (sq_nonneg r)
          linarith only [this]
        have h2 := mul_le_mul h1 hsr2 (by nlinarith only [hs_pos, hs_Ioo.2]) (show (0 : ℝ) ≤ Real.pi ^ 2 / 2 * r ^ 2 by positivity)
        linarith only [h2, show Real.pi ^ 2 / 2 * r ^ 2 * (96 * r ^ 2) = 48 * Real.pi ^ 2 * r ^ 4 by ring]
      have hterm_4 : (2 / 3 : ℝ) * Real.pi ^ 4 * (r * s r) ^ 4 ≤ (2 / 3 : ℝ) * Real.pi ^ 4 * r ^ 4 :=
        mul_le_mul_of_nonneg_left hsr4 (by positivity)
      have hpi_r4 : 48 * Real.pi ^ 2 * r ^ 4 ≤ 48 * Real.pi ^ 4 * r ^ 4 := by
        have := mul_le_mul_of_nonneg_right hpi4 hr4_nn
        linarith only [this]
      have hpi4r4_nn : 0 ≤ Real.pi ^ 4 * r ^ 4 := by positivity
      linarith only [hcost_ge, hB_ub, hdiff_s2, hterm_4, hpi_r4, hpi4r4_nn]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 4), abs_le]
    have hpi4r4_nn : 0 ≤ Real.pi ^ 4 * r ^ 4 := by positivity
    constructor <;> linarith only [hupper, hlower, hpi4r4_nn]
  · -- Asymptotic for s r - (1 - 4 γ r²) =O[𝓝[>] 0] r⁴
    rw [Asymptotics.isBigO_iff]
    refine ⟨1000 * Real.pi ^ 2, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r hr
    have hr0 : 0 < r := hr.1
    have hr1 : r ≤ r₀ := hr.2.le
    have ⟨hs_Ioo, hs_zero⟩ := hs_spec r hr0 hr1
    have hs_pos : 0 < s r := by
      have h1 := hs_Ioo.1; dsimp only [δ] at h1; linarith only [h1]
    have h1ms : 1 - s r ≤ 48 * r ^ 2 := hs_rough r hr0 hr1
    set u := 1 - s r
    have hu_pos : 0 < u := sub_pos.mpr hs_Ioo.2
    have hu_le : u ≤ 48 * r ^ 2 := h1ms
    have hu_lt1 : u < 1 / 24 := by
      have h1 := hs_Ioo.1; dsimp only [δ] at h1; linarith only [h1]
    have hm1'_est : |m1' (s r) - (-(Real.pi ^ 2 / 3) * u)| ≤ 2 * Real.pi ^ 4 * u ^ 3 := by
      have hpi_eq : Real.pi * s r = Real.pi - Real.pi * u := by ring
      have hm1'_eq : m1' (s r) = -(Real.pi / 3) * Real.sin (Real.pi * u) * (2 - Real.cos (Real.pi * u)) := by
        unfold m1'; rw [hpi_eq, Real.sin_pi_sub, Real.cos_pi_sub]; ring
      rw [hm1'_eq]
      have hsplit : -(Real.pi / 3) * Real.sin (Real.pi * u) * (2 - Real.cos (Real.pi * u)) -
          (-(Real.pi ^ 2 / 3) * u) =
          -(Real.pi / 3) * (Real.sin (Real.pi * u) - Real.pi * u) * (2 - Real.cos (Real.pi * u)) -
          (Real.pi ^ 2 / 3) * u * (1 - Real.cos (Real.pi * u)) := by ring
      rw [hsplit]
      have hsin_err := abs_sin_sub_self_le (Real.pi * u)
      rw [abs_of_pos (mul_pos Real.pi_pos hu_pos)] at hsin_err
      have hcos_err : |1 - Real.cos (Real.pi * u)| ≤ (Real.pi * u) ^ 2 / 2 := by
        have hl := cos_ge_one_sub_sq_div_two_s3 (Real.pi * u)
        have hu' := Real.cos_le_one (Real.pi * u)
        rw [abs_of_nonneg (by linarith only [hu'])]; linarith only [hl]
      have h2c : |2 - Real.cos (Real.pi * u)| ≤ 3 := by
        have h := abs_le.mp (Real.abs_cos_le_one (Real.pi * u))
        rw [abs_le]; constructor <;> linarith only [h.1, h.2]
      have hb1 : |-(Real.pi / 3) * (Real.sin (Real.pi * u) - Real.pi * u) * (2 - Real.cos (Real.pi * u))| ≤
          Real.pi ^ 4 * u ^ 3 / 6 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos Real.pi_pos (by norm_num))]
        have h1 := mul_le_mul_of_nonneg_left hsin_err (by positivity : 0 ≤ Real.pi / 3)
        have h2 := mul_le_mul h1 h2c (abs_nonneg _) (by positivity)
        linarith only [h2, show Real.pi / 3 * ((Real.pi * u) ^ 3 / 6) * 3 = Real.pi ^ 4 * u ^ 3 / 6 by ring]
      have hb2 : |(Real.pi ^ 2 / 3) * u * (1 - Real.cos (Real.pi * u))| ≤ Real.pi ^ 4 * u ^ 3 / 6 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.pi ^ 2 / 3), abs_of_pos hu_pos]
        have h1 := mul_le_mul_of_nonneg_left hcos_err (by positivity : 0 ≤ Real.pi ^ 2 / 3 * u)
        linarith only [h1, show Real.pi ^ 2 / 3 * u * ((Real.pi * u) ^ 2 / 2) = Real.pi ^ 4 * u ^ 3 / 6 by ring]
      have htri := abs_sub (-(Real.pi / 3) * (Real.sin (Real.pi * u) - Real.pi * u) * (2 - Real.cos (Real.pi * u)))
        ((Real.pi ^ 2 / 3) * u * (1 - Real.cos (Real.pi * u)))
      have hpi4 : 0 ≤ Real.pi ^ 4 * u ^ 3 := by positivity
      linarith only [htri, hb1, hb2, hpi4]
    have hm1_est : |m1 (s r) - (-(1 / 3 : ℝ))| ≤ Real.pi ^ 2 * u ^ 2 := by
      have hpi_eq : Real.pi * s r = Real.pi - Real.pi * u := by ring
      have hid : m1 (s r) - (-(1 / 3 : ℝ)) =
          (1 - Real.cos (Real.pi * u)) * (3 - Real.cos (Real.pi * u)) / 6 := by
        unfold m1; rw [hpi_eq, Real.cos_pi_sub]; ring
      rw [hid]
      have hcos_err : 0 ≤ 1 - Real.cos (Real.pi * u) ∧ 1 - Real.cos (Real.pi * u) ≤ (Real.pi * u) ^ 2 / 2 :=
        ⟨sub_nonneg.mpr (Real.cos_le_one _), by linarith only [cos_ge_one_sub_sq_div_two_s3 (Real.pi * u)]⟩
      have h3c : 0 ≤ 3 - Real.cos (Real.pi * u) ∧ 3 - Real.cos (Real.pi * u) ≤ 4 :=
        ⟨by linarith only [Real.cos_le_one (Real.pi * u)], by linarith only [Real.neg_one_le_cos (Real.pi * u)]⟩
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hcos_err.1 h3c.1) (by norm_num))]
      have h1 := mul_le_mul hcos_err.2 h3c.2 h3c.1 (by positivity)
      linarith only [h1, show (Real.pi * u) ^ 2 / 2 * 4 / 6 = Real.pi ^ 2 * u ^ 2 / 3 by ring,
        show (0 : ℝ) ≤ Real.pi ^ 2 * u ^ 2 by positivity]
    have hB_est : |radialB lawZ (r * s r) - 1| ≤ Real.pi ^ 2 * r ^ 2 := by
      have h1 := h1subB_le (r * s r)
      have h2 : radialB lawZ (r * s r) ≤ 1 := by
        obtain ⟨hprobZ, _, _⟩ := lawZ_props hlaw
        have hint_cos : Integrable (fun z : E4 => Real.cos (2 * Real.pi * (r * s r) * z 0)) lawZ :=
          Integrable.of_bound (Real.continuous_cos.comp
            (continuous_const.mul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)))).aestronglyMeasurable 1
            (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
        calc radialB lawZ (r * s r) ≤ ∫ _z : E4, (1 : ℝ) ∂lawZ :=
              integral_mono hint_cos (integrable_const 1) (fun _ => Real.cos_le_one _)
          _ = 1 := by simp
      rw [abs_of_nonpos (by linarith only [h2])]
      have hsr2 : (r * s r) ^ 2 ≤ r ^ 2 := by
        have h1 : r * s r ≤ r := mul_le_of_le_one_right hr0.le hs_Ioo.2.le
        have := mul_le_mul h1 h1 (mul_pos hr0 hs_pos).le hr0.le; rwa [← sq, ← sq] at this
      have h3 : 2 * Real.pi ^ 2 * γ * (r * s r) ^ 2 ≤ Real.pi ^ 2 * r ^ 2 := by
        have hga : 2 * Real.pi ^ 2 * γ ≤ Real.pi ^ 2 := by nlinarith only [hγ_bounds.2, sq_nonneg Real.pi]
        exact mul_le_mul hga hsr2 (sq_nonneg _) (sq_nonneg Real.pi)
      linarith only [h1, h3]
    have hB'_est : |radialB' lawZ (r * s r) - (-(4 * Real.pi ^ 2 * γ * r))| ≤
        60 * Real.pi ^ 4 * r ^ 3 := by
      have htay := (radialB_taylor hlaw (r * s r)).2.1
      rw [abs_of_pos (mul_pos hr0 hs_pos)] at htay
      change |radialB' lawZ (r * s r) - -(4 * Real.pi ^ 2 * γ * (r * s r))| ≤
        (8 / 3 : ℝ) * Real.pi ^ 4 * (r * s r) ^ 3 at htay
      have hsr3 : (r * s r) ^ 3 ≤ r ^ 3 := by
        have h1 : r * s r ≤ r := mul_le_of_le_one_right hr0.le hs_Ioo.2.le
        have h2 : (r * s r) ^ 2 ≤ r ^ 2 := by
          have := mul_le_mul h1 h1 (mul_pos hr0 hs_pos).le hr0.le; rwa [← sq, ← sq] at this
        have := mul_le_mul h2 h1 (mul_pos hr0 hs_pos).le (sq_nonneg r)
        linarith only [this, show (r * s r) ^ 2 * (r * s r) = (r * s r) ^ 3 by ring, show r ^ 2 * r = r ^ 3 by ring]
      have hdiff_sr : |-(4 * Real.pi ^ 2 * γ * (r * s r)) - (-(4 * Real.pi ^ 2 * γ * r))| ≤
          48 * Real.pi ^ 2 * r ^ 3 := by
        have : -(4 * Real.pi ^ 2 * γ * (r * s r)) - (-(4 * Real.pi ^ 2 * γ * r)) =
            4 * Real.pi ^ 2 * γ * r * u := by ring
        rw [this, abs_of_pos (by positivity)]
        have h1 : 4 * Real.pi ^ 2 * γ * r ≤ Real.pi ^ 2 * r := by
          have := mul_le_mul_of_nonneg_right (show 4 * γ ≤ 1 by linarith only [hγ_bounds.2])
            (show (0 : ℝ) ≤ Real.pi ^ 2 * r by positivity)
          linarith only [this, show 4 * γ * (Real.pi ^ 2 * r) = 4 * Real.pi ^ 2 * γ * r by ring]
        have h2 := mul_le_mul h1 hu_le hu_pos.le (by positivity)
        linarith only [h2, show Real.pi ^ 2 * r * (48 * r ^ 2) = 48 * Real.pi ^ 2 * r ^ 3 by ring]
      have hpi4 : Real.pi ^ 2 ≤ Real.pi ^ 4 := by
        have h1 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
        have := mul_le_mul_of_nonneg_left h1 (sq_nonneg Real.pi)
        linarith only [this, show Real.pi ^ 2 * Real.pi ^ 2 = Real.pi ^ 4 by ring]
      have hterm1 : (8 / 3 : ℝ) * Real.pi ^ 4 * (r * s r) ^ 3 ≤ (8 / 3 : ℝ) * Real.pi ^ 4 * r ^ 3 :=
        mul_le_mul_of_nonneg_left hsr3 (by positivity)
      have hterm2 : 48 * Real.pi ^ 2 * r ^ 3 ≤ 48 * Real.pi ^ 4 * r ^ 3 := by
        have := mul_le_mul_of_nonneg_right hpi4 (pow_nonneg hr0.le 3)
        linarith only [this]
      have hpi4r3_nn : 0 ≤ Real.pi ^ 4 * r ^ 3 := by positivity
      calc |radialB' lawZ (r * s r) - (-(4 * Real.pi ^ 2 * γ * r))|
          ≤ |radialB' lawZ (r * s r) - (-(4 * Real.pi ^ 2 * γ * (r * s r)))| +
            |-(4 * Real.pi ^ 2 * γ * (r * s r)) - (-(4 * Real.pi ^ 2 * γ * r))| := abs_sub_le _ _ _
        _ ≤ 60 * Real.pi ^ 4 * r ^ 3 := by linarith only [htay, hdiff_sr, hterm1, hterm2, hpi4r3_nn]
    -- Combine into (π²/3) * (u - 4 γ r²) = -[errors]!
    have halg : (Real.pi ^ 2 / 3) * (u - 4 * γ * r ^ 2) =
        -(gD r (s r)) +
        (m1' (s r) - (-(Real.pi ^ 2 / 3) * u)) * radialB lawZ (r * s r) +
        (-(Real.pi ^ 2 / 3) * u) * (radialB lawZ (r * s r) - 1) +
        r * (m1 (s r) - (-(1 / 3 : ℝ))) * radialB' lawZ (r * s r) +
        r * (-(1 / 3 : ℝ)) * (radialB' lawZ (r * s r) - (-(4 * Real.pi ^ 2 * γ * r))) := by
      dsimp only [gD]; ring
    rw [hs_zero, neg_zero, zero_add] at halg
    have hB_abs : |radialB lawZ (r * s r)| ≤ 1 := by
      obtain ⟨hprobZ, _, _⟩ := lawZ_props hlaw
      calc |∫ z, Real.cos (2 * Real.pi * (r * s r) * z 0) ∂lawZ|
          ≤ ∫ z, |Real.cos (2 * Real.pi * (r * s r) * z 0)| ∂lawZ := abs_integral_le_integral_abs
        _ ≤ ∫ _z, (1 : ℝ) ∂lawZ := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (integrable_const 1) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
        _ = 1 := by simp
    have hB'_abs : |radialB' lawZ (r * s r)| ≤ 2 * Real.pi := by
      obtain ⟨hprobZ, _, haeZ⟩ := lawZ_props hlaw
      unfold radialB'
      calc |∫ z, -(2 * Real.pi * z 0) * Real.sin (2 * Real.pi * (r * s r) * z 0) ∂lawZ|
          ≤ ∫ z, |-(2 * Real.pi * z 0) * Real.sin (2 * Real.pi * (r * s r) * z 0)| ∂lawZ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _z, (2 * Real.pi) ∂lawZ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _) ?_
            filter_upwards [haeZ] with z hz
            have hz0 : |z 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0 : |z 0| ≤ ‖z‖).trans hz
            rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
            have hprod : |z 0| * |Real.sin (2 * Real.pi * (r * s r) * z 0)| ≤ 1 := by
              nlinarith only [hz0, abs_nonneg (z 0), Real.abs_sin_le_one (2 * Real.pi * (r * s r) * z 0),
                abs_nonneg (Real.sin (2 * Real.pi * (r * s r) * z 0))]
            nlinarith only [Real.pi_pos, hprod]
        _ = 2 * Real.pi := by simp
    have hr_le100 : r ≤ 1 / 100 := by
      have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
      exact (hr1.trans hr0_le_small).trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [hpi2]))
    have hu_sq_r4 : u ^ 2 ≤ 2304 * r ^ 4 := by
      have := mul_le_mul hu_le hu_le hu_pos.le (by positivity)
      linarith only [this, show 48 * r ^ 2 * (48 * r ^ 2) = 2304 * r ^ 4 by ring, show u * u = u ^ 2 by ring]
    have hu_cube' : u ^ 3 ≤ 12 * r ^ 4 := by
      have hr2_le : r ^ 2 ≤ 1 / 10000 := by
        have := mul_le_mul hr_le100 hr_le100 hr0.le (by norm_num)
        linarith only [this, show r * r = r ^ 2 by ring]
      have h3 : u ≤ 1 / 200 := by linarith only [hu_le, hr2_le]
      have hmul := mul_le_mul h3 hu_sq_r4 (sq_nonneg u) (by norm_num)
      have hr4_nn : 0 ≤ r ^ 4 := by positivity
      linarith only [hmul, hr4_nn, show u * u ^ 2 = u ^ 3 by ring]
    have ht1 : |(m1' (s r) - (-(Real.pi ^ 2 / 3) * u)) * radialB lawZ (r * s r)| ≤ 24 * Real.pi ^ 4 * r ^ 4 := by
      rw [abs_mul]
      have h1 := mul_le_mul hm1'_est hB_abs (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hu_cube' (show (0 : ℝ) ≤ 2 * Real.pi ^ 4 by positivity)
      linarith only [h1, h2]
    have ht2 : |(-(Real.pi ^ 2 / 3) * u) * (radialB lawZ (r * s r) - 1)| ≤ 16 * Real.pi ^ 4 * r ^ 4 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < Real.pi ^ 2 / 3), abs_of_pos hu_pos]
      have h1 : Real.pi ^ 2 / 3 * u ≤ 16 * Real.pi ^ 2 * r ^ 2 := by
        have := mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ Real.pi ^ 2 / 3)
        linarith only [this]
      have h2 := mul_le_mul h1 hB_est (abs_nonneg _) (by positivity)
      linarith only [h2, show 16 * Real.pi ^ 2 * r ^ 2 * (Real.pi ^ 2 * r ^ 2) = 16 * Real.pi ^ 4 * r ^ 4 by ring]
    have ht3 : |r * (m1 (s r) - (-(1 / 3 : ℝ))) * radialB' lawZ (r * s r)| ≤ 100 * Real.pi ^ 4 * r ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos hr0]
      have hmul1 : r * |m1 (s r) - (-(1 / 3 : ℝ))| ≤ 24 * Real.pi ^ 2 * r ^ 4 := by
        have ha : r * (Real.pi ^ 2 * u ^ 2) ≤ (1 / 100 : ℝ) * (Real.pi ^ 2 * (2304 * r ^ 4)) :=
          mul_le_mul hr_le100 (mul_le_mul_of_nonneg_left hu_sq_r4 (sq_nonneg Real.pi)) (by positivity) (by norm_num)
        have hc := mul_le_mul_of_nonneg_left hm1_est hr0.le
        have hpi2r4 : 0 ≤ Real.pi ^ 2 * r ^ 4 := by positivity
        linarith only [ha, hc, hpi2r4]
      have hmul2 := mul_le_mul hmul1 hB'_abs (abs_nonneg _) (by positivity)
      have hpi_le : Real.pi ^ 3 ≤ Real.pi ^ 4 := by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.pi by linarith only [Real.pi_gt_three])
          (pow_nonneg Real.pi_pos.le 3)
        linarith only [this, show Real.pi ^ 3 * Real.pi = Real.pi ^ 4 by ring]
      have hpi34 := mul_le_mul_of_nonneg_right hpi_le (pow_nonneg hr0.le 4)
      have hpi4r4 : 0 ≤ Real.pi ^ 4 * r ^ 4 := by positivity
      linarith only [hmul2, hpi34, hpi4r4, show 24 * Real.pi ^ 2 * r ^ 4 * (2 * Real.pi) = 48 * Real.pi ^ 3 * r ^ 4 by ring]
    have ht4 : |r * (-(1 / 3 : ℝ)) * (radialB' lawZ (r * s r) - (-(4 * Real.pi ^ 2 * γ * r)))| ≤
        20 * Real.pi ^ 4 * r ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos hr0, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      have h1 := mul_le_mul_of_nonneg_left hB'_est (show (0 : ℝ) ≤ r * (1 / 3) by positivity)
      linarith only [h1, show r * (1 / 3) * (60 * Real.pi ^ 4 * r ^ 3) = 20 * Real.pi ^ 4 * r ^ 4 by ring]
    have htot : |(Real.pi ^ 2 / 3) * (u - 4 * γ * r ^ 2)| ≤ 160 * Real.pi ^ 4 * r ^ 4 := by
      rw [halg]
      have h1 := abs_add_le ((m1' (s r) - (-(Real.pi ^ 2 / 3) * u)) * radialB lawZ (r * s r) +
        (-(Real.pi ^ 2 / 3) * u) * (radialB lawZ (r * s r) - 1) +
        r * (m1 (s r) - (-(1 / 3 : ℝ))) * radialB' lawZ (r * s r))
        (r * (-(1 / 3 : ℝ)) * (radialB' lawZ (r * s r) - (-(4 * Real.pi ^ 2 * γ * r))))
      have h2 := abs_add_le ((m1' (s r) - (-(Real.pi ^ 2 / 3) * u)) * radialB lawZ (r * s r) +
        (-(Real.pi ^ 2 / 3) * u) * (radialB lawZ (r * s r) - 1))
        (r * (m1 (s r) - (-(1 / 3 : ℝ))) * radialB' lawZ (r * s r))
      have h3 := abs_add_le ((m1' (s r) - (-(Real.pi ^ 2 / 3) * u)) * radialB lawZ (r * s r))
        ((-(Real.pi ^ 2 / 3) * u) * (radialB lawZ (r * s r) - 1))
      linarith only [h1, h2, h3, ht1, ht2, ht3, ht4]
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi ^ 2 / 3)] at htot
    have hfin : |s r - (1 - 4 * γ * r ^ 2)| ≤ 480 * Real.pi ^ 2 * r ^ 4 := by
      have heq : s r - (1 - 4 * γ * r ^ 2) = -(u - 4 * γ * r ^ 2) := by ring
      rw [heq, abs_neg]
      have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      nlinarith only [htot, hpi2]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 4)]
    have hpi2r4 : 0 ≤ Real.pi ^ 2 * r ^ 4 := by positivity
    linarith only [hfin, hpi2r4]

private lemma thickenedShell_sphere_supp {r : ℝ} (hr : 0 < r) :
    thickenedShell unitSphereProb r (shellNeighborhood r)ᶜ = 0 := by
  have := isProbabilityMeasure_unitSphereProb
  have := uniformShell_isEvenProb.1
  let ν : Measure E4 := unitSphereProb.map (fun z : E4 => r • z)
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply (measurable_const_smul r) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmeas_nbhd : MeasurableSet (shellNeighborhood r) := by
    have hclosed : IsClosed (shellNeighborhood r) := by
      have heq : shellNeighborhood r = ⋃ u ∈ shellU, Metric.closedBall u r := by
        ext ξ; simp [shellNeighborhood, Metric.mem_closedBall]
      rw [heq]
      exact (Finset.finite_toSet shellU).isClosed_biUnion fun _ _ => Metric.isClosed_closedBall
    exact hclosed.measurableSet
  rw [thickenedShell, Measure.conv, Measure.map_apply continuous_add.measurable hmeas_nbhd.compl]
  have hprod_ae : ∀ᵐ p : E4 × E4 ∂(uniformShell.prod ν), p.1 + p.2 ∈ shellNeighborhood r := by
    have h1 : ∀ᵐ u ∂uniformShell, u ∈ (shellU : Set E4) := by
      rw [ae_iff]
      change uniformShell (shellU : Set E4)ᶜ = 0
      rw [uniformShell_eq_dilated_one]
      have heq : (shellU : Set E4)ᶜ = ((fun u : E4 => (1 : ℝ) • u) '' (shellU : Set E4))ᶜ := by simp
      rw [heq]
      exact uniformDilatedShell_compl_eq_zero 1
    have h2 : ∀ᵐ y ∂ν, ‖y‖ = r := by
      have hmeas_eq : MeasurableSet {y : E4 | ‖y‖ = r} :=
        (isClosed_eq continuous_norm continuous_const).measurableSet
      rw [ae_iff]
      change ν {y : E4 | ‖y‖ = r}ᶜ = 0
      rw [Measure.map_apply (measurable_const_smul r) hmeas_eq.compl]
      refine measure_mono_null ?_ (ae_iff.mp ae_norm_eq_one_sphere)
      intro z hz
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_setOf_eq] at hz ⊢
      intro h1; apply hz
      rw [norm_smul, Real.norm_of_nonneg hr.le, h1, mul_one]
    have hf1 : ∀ᵐ p : E4 × E4 ∂(uniformShell.prod ν), p.1 ∈ (shellU : Set E4) :=
      Measure.quasiMeasurePreserving_fst.ae h1
    have hf2 : ∀ᵐ p : E4 × E4 ∂(uniformShell.prod ν), ‖p.2‖ = r :=
      Measure.quasiMeasurePreserving_snd.ae h2
    filter_upwards [hf1, hf2] with p hp1 hp2
    exact ⟨p.1, hp1, by simpa [dist_eq_norm] using hp2.le⟩
  exact ae_iff.mp hprod_ae

private lemma shellH_le_quad_plus_quartic {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4)
    {ξ : E4} (hξ : ξ ∈ shellNeighborhood r) :
    shellH ξ ≤ (Real.pi ^ 2 / 8) * r ^ 2 + Real.pi ^ 4 * r ^ 4 := by
  rcases hξ with ⟨u, hu, hdist⟩
  obtain ⟨g, hgsym, hgu⟩ := shellU_transitive hu
  let z : E4 := g.symm (ξ - u)
  have hz_norm : ‖z‖ ≤ r := by
    rw [show ‖z‖ = ‖ξ - u‖ from g.symm.norm_map (ξ - u)]
    simpa [dist_eq_norm] using hdist
  have hξ_eq : ξ = g (stdBasis 0 + z) := by
    rw [map_add, hgu, g.apply_symm_apply]; abel
  rw [hξ_eq, shellH_comp_sym hgsym, shellH, shellM_product_formula, Fin.sum_univ_four, Fin.prod_univ_four]
  have h0 : (stdBasis 0 + z) 0 = 1 + z 0 := by simp [stdBasis]
  have h1 : (stdBasis 0 + z) 1 = z 1 := by simp [stdBasis]
  have h2 : (stdBasis 0 + z) 2 = z 2 := by simp [stdBasis]
  have h3 : (stdBasis 0 + z) 3 = z 3 := by simp [stdBasis]
  rw [h0, h1, h2, h3]
  have hpi : Real.pi * (1 + z 0) = Real.pi * z 0 + Real.pi := by ring
  rw [hpi, Real.cos_add_pi, neg_sq]
  -- Simplify to (∑ c_i² - 4 ∏ c_i) / 8 where c_i = cos(π z_i)
  set c0 := Real.cos (Real.pi * z 0)
  set c1 := Real.cos (Real.pi * z 1)
  set c2 := Real.cos (Real.pi * z 2)
  set c3 := Real.cos (Real.pi * z 3)
  set t0 := (Real.pi * z 0) ^ 2
  set t1 := (Real.pi * z 1) ^ 2
  set t2 := (Real.pi * z 2) ^ 2
  set t3 := (Real.pi * z 3) ^ 2
  have hc_ge : ∀ i : Fin 4, 1 - (Real.pi * z i) ^ 2 / 2 ≤ Real.cos (Real.pi * z i) :=
    fun i => cos_ge_one_sub_sq_div_two_s3 _
  have hc_pos : ∀ i : Fin 4, 0 ≤ Real.cos (Real.pi * z i) := by
    intro i
    have hzi : |z i| ≤ 1 / 4 := by
      have h1 : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
      exact (h1.trans hz_norm).trans hr
    have harg : |Real.pi * z i| ≤ 1 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_lt_four, abs_nonneg (z i)]
    have hsq : (Real.pi * z i) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (Real.pi * z i)]
    linarith [hc_ge i]
  have hc_le : ∀ i : Fin 4, Real.cos (Real.pi * z i) ^ 2 ≤ 1 - (Real.pi * z i) ^ 2 + (Real.pi * z i) ^ 4 / 3 := by
    intro i
    have h1 := cos_le_one_sub_sq_add_four_s3 (2 * (Real.pi * z i))
    have h2 : Real.cos (Real.pi * z i) ^ 2 = (1 + Real.cos (2 * (Real.pi * z i))) / 2 := by
      rw [Real.cos_two_mul]; ring
    rw [h2]; linarith [show (2 * (Real.pi * z i)) ^ 4 / 24 / 2 = (Real.pi * z i) ^ 4 / 3 by ring]
  have hprod_ge : 1 - (t0 + t1 + t2 + t3) / 2 ≤ c0 * c1 * c2 * c3 := by
    have h1 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 1 - (1 - a) - (1 - b) ≤ a * b := by
      intro a b _ ha _ hb; nlinarith
    have h01 : 1 - (1 - c0) - (1 - c1) ≤ c0 * c1 := h1 c0 c1 (hc_pos 0) (Real.cos_le_one _) (hc_pos 1) (Real.cos_le_one _)
    have h23 : 1 - (1 - c2) - (1 - c3) ≤ c2 * c3 := h1 c2 c3 (hc_pos 2) (Real.cos_le_one _) (hc_pos 3) (Real.cos_le_one _)
    have h01_nn : 0 ≤ c0 * c1 := mul_nonneg (hc_pos 0) (hc_pos 1)
    have h23_nn : 0 ≤ c2 * c3 := mul_nonneg (hc_pos 2) (hc_pos 3)
    have h01_le : c0 * c1 ≤ 1 := by nlinarith [hc_pos 0, hc_pos 1, Real.cos_le_one (Real.pi * z 0), Real.cos_le_one (Real.pi * z 1)]
    have h23_le : c2 * c3 ≤ 1 := by nlinarith [hc_pos 2, hc_pos 3, Real.cos_le_one (Real.pi * z 2), Real.cos_le_one (Real.pi * z 3)]
    have h0123 := h1 (c0 * c1) (c2 * c3) h01_nn h01_le h23_nn h23_le
    have hlin : 1 - (1 - c0) - (1 - c1) - (1 - c2) - (1 - c3) ≤ c0 * c1 * c2 * c3 := by linarith
    linarith [hc_ge 0, hc_ge 1, hc_ge 2, hc_ge 3]
  have hsum_t : t0 + t1 + t2 + t3 = Real.pi ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_sq_E4, Fin.sum_univ_four]; simp only [t0, t1, t2, t3]; ring
  have hsum_t2 : t0 ^ 2 + t1 ^ 2 + t2 ^ 2 + t3 ^ 2 ≤ (t0 + t1 + t2 + t3) ^ 2 := by
    nlinarith [sq_nonneg (Real.pi * z 0), sq_nonneg (Real.pi * z 1), sq_nonneg (Real.pi * z 2), sq_nonneg (Real.pi * z 3)]
  have hnorm2 : ‖z‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg z]
  have hnorm4 : ‖z‖ ^ 4 ≤ r ^ 4 := by nlinarith [sq_nonneg ‖z‖]
  have hpi4 : (t0 + t1 + t2 + t3) ^ 2 ≤ Real.pi ^ 4 * r ^ 4 := by
    rw [hsum_t]
    have : (Real.pi ^ 2 * ‖z‖ ^ 2) ^ 2 = Real.pi ^ 4 * ‖z‖ ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hnorm4 (by positivity)
  have hsum_c : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 ≤
      4 - (t0 + t1 + t2 + t3) + (t0 ^ 2 + t1 ^ 2 + t2 ^ 2 + t3 ^ 2) / 3 := by
    have h0' := hc_le 0; have h1' := hc_le 1; have h2' := hc_le 2; have h3' := hc_le 3
    have hp0 : (Real.pi * z 0) ^ 4 = t0 ^ 2 := by dsimp only [t0]; ring
    have hp1 : (Real.pi * z 1) ^ 4 = t1 ^ 2 := by dsimp only [t1]; ring
    have hp2 : (Real.pi * z 2) ^ 4 = t2 ^ 2 := by dsimp only [t2]; ring
    have hp3 : (Real.pi * z 3) ^ 4 = t3 ^ 2 := by dsimp only [t3]; ring
    linarith
  have hH_eq : (1 + 3 * ((c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 - 2 + 4 * (-c0 * c1 * c2 * c3)) / 6)) / 4 =
      (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 - 4 * (c0 * c1 * c2 * c3)) / 8 := by ring
  rw [hH_eq]
  have hpi2_nn : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
  have hpi4_nn : 0 ≤ Real.pi ^ 4 * r ^ 4 := by positivity
  nlinarith

/-- **Theorem 2** (Section 3) proof. -/
theorem theorem2_proof :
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
      (fun r : ℝ => r ^ 4)) := by
  refine ⟨coordSecondMoment_unitBallProb, coordSecondMoment_unitSphereProb,
    fun lawZ hlaw => theorem2_for_lawZ hlaw, ?_⟩
  obtain ⟨_, _, _, _, _, _, hcost_sph, _⟩ := theorem2_for_lawZ (Or.inr rfl)
  rw [coordSecondMoment_unitSphereProb] at hcost_sph
  have hconst : Real.pi ^ 2 * (1 / 4 : ℝ) / 2 = Real.pi ^ 2 / 8 := by ring
  rw [hconst] at hcost_sph
  rw [Asymptotics.isBigO_iff] at hcost_sph ⊢
  obtain ⟨C, hC⟩ := hcost_sph
  refine ⟨max C (Real.pi ^ 4), ?_⟩
  filter_upwards [hC, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with r hCr hr
  haveI := isProbabilityMeasure_thickenedShell (Or.inr rfl) r
  have hlb : costI (thickenedShell unitSphereProb r) ≤ worstCost r :=
    costI_le_worstCost (thickenedShell unitSphereProb r) r (thickenedShell_sphere_supp hr.1)
  have hub : worstCost r ≤ (Real.pi ^ 2 / 8) * r ^ 2 + Real.pi ^ 4 * r ^ 4 := by
    have h1 := worstCost_le_of_admissible r shellH_admissible
    have hne : (shellH '' shellNeighborhood r).Nonempty := by
      refine ⟨shellH (stdBasis 0), stdBasis 0, ⟨stdBasis 0, ?_, by simp [hr.1.le]⟩, rfl⟩
      rw [shellU_eq_union, Finset.mem_union]; left
      rw [shellAxes, Finset.mem_image]
      exact ⟨(0, true), Finset.mem_univ _, by simp [signedAxisVec, boolSign]⟩
    have h2 : sSup (shellH '' shellNeighborhood r) ≤ (Real.pi ^ 2 / 8) * r ^ 2 + Real.pi ^ 4 * r ^ 4 :=
      csSup_le hne (by rintro _ ⟨ξ, hξ, rfl⟩; exact shellH_le_quad_plus_quartic hr.1.le hr.2.le hξ)
    exact h1.trans h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hr.1 4)] at hCr ⊢
  have hCr_lb := (abs_le.mp hCr).1
  rw [abs_le]
  have hr4_nn : 0 ≤ r ^ 4 := by positivity
  constructor
  · have : C * r ^ 4 ≤ max C (Real.pi ^ 4) * r ^ 4 := mul_le_mul_of_nonneg_right (le_max_left _ _) hr4_nn
    linarith
  · have : Real.pi ^ 4 * r ^ 4 ≤ max C (Real.pi ^ 4) * r ^ 4 := mul_le_mul_of_nonneg_right (le_max_right _ _) hr4_nn
    linarith

/-- Bridge lemma connecting Theorem 2 optimizers on `s(r) • U` to normalized optimizers on `U`:
if `s > 0`, `uniformDilatedShell s` is an optimizer of `thickenedShell lawZ r`, and every
optimizer is supported on `s • U`, then `lam` is an optimizer of `thickenedShell lawZ r`
iff `lam.map (fun x => s⁻¹ • x)` satisfies `IsNormalizedShellOpt`. -/
theorem optimizer_iff_rescaled_normalized (lawZ : Measure E4)
    (hlaw : lawZ = unitBallProb ∨ lawZ = unitSphereProb)
    {r s : ℝ} (hs : 0 < s)
    (hopt_unif : IsOptimizer (thickenedShell lawZ r) (uniformDilatedShell s))
    (hsupp_all : ∀ lam : Measure E4, IsOptimizer (thickenedShell lawZ r) lam →
      lam ((fun u : E4 => s • u) '' (shellU : Set E4))ᶜ = 0)
    (lam : Measure E4) :
    IsOptimizer (thickenedShell lawZ r) lam ↔
      lam ((fun u : E4 => s • u) '' (shellU : Set E4))ᶜ = 0 ∧
      IsNormalizedShellOpt (lam.map (fun x : E4 => s⁻¹ • x)) := by
  have hm_inv : Measurable (fun x : E4 => s⁻¹ • x) := measurable_const_smul s⁻¹
  have hm_fwd : Measurable (fun x : E4 => s • x) := measurable_const_smul s
  have hcomp_id1 : (fun x : E4 => s • x) ∘ (fun x : E4 => s⁻¹ • x) = id := by
    ext x; simp [smul_smul, mul_inv_cancel₀ hs.ne']
  have hcomp_id2 : (fun x : E4 => s⁻¹ • x) ∘ (fun x : E4 => s • x) = id := by
    ext x; simp [smul_smul, inv_mul_cancel₀ hs.ne']
  have hpre_U : (fun x : E4 => s⁻¹ • x) ⁻¹' (shellU : Set E4)ᶜ =
      ((fun u : E4 => s • u) '' (shellU : Set E4))ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image, not_iff_not]
    constructor
    · intro hx; exact ⟨s⁻¹ • x, hx, by simp [smul_smul, mul_inv_cancel₀ hs.ne']⟩
    · rintro ⟨u, hu, rfl⟩; simpa [smul_smul, inv_mul_cancel₀ hs.ne'] using hu
  have hfc_map : ∀ (μ : Measure E4) [IsFiniteMeasure μ] (ξ : E4),
      fourierCos (μ.map (fun x : E4 => s⁻¹ • x)) ξ = fourierCos μ (s⁻¹ • ξ) := by
    intro μ _ ξ
    rw [fourierCos, fourierCos, integral_map hm_inv.aemeasurable
      (f := fun y : E4 => Real.cos (2 * Real.pi * ⟪ξ, y⟫_ℝ))
      (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; rw [real_inner_smul_right, real_inner_smul_left]
  have hF_const : ∀ u ∈ shellU,
      shellM (s • u) * radialB lawZ (r * ‖s • u‖) =
        shellM (s • stdBasis 0) * radialB lawZ (r * s) := by
    intro u hu
    obtain ⟨g, hgsym, hgu⟩ := shellU_transitive hu
    have hgu' : g (s • stdBasis 0) = s • u := by rw [map_smul, hgu]
    rw [← hgu', shellM_comp_sym hgsym, g.norm_map, norm_smul, norm_stdBasis, mul_one,
      Real.norm_of_nonneg hs.le]
  have hcost_val : costI (thickenedShell lawZ r) =
      1 / 4 + (3 / 4 : ℝ) * (shellM (s • stdBasis 0) * radialB lawZ (r * s)) := by
    rw [← hopt_unif.2.2]
    have := (uniformDilatedShell_isEvenProb s).1
    rw [integral_weightOf_thickenedShell hlaw r (uniformDilatedShell s)]
    have hcompl := uniformDilatedShell_compl_eq_zero s
    have hae : ∀ᵐ x ∂uniformDilatedShell s,
        shellM x * radialB lawZ (r * ‖x‖) = shellM (s • stdBasis 0) * radialB lawZ (r * s) := by
      filter_upwards [ae_iff.mpr hcompl] with x hx
      rcases hx with ⟨u, hu, rfl⟩
      exact hF_const u hu
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  constructor
  · intro hopt
    have hsupp := hsupp_all lam hopt
    obtain ⟨⟨hprob, heven⟩, hadm, _⟩ := hopt
    refine ⟨hsupp, ⟨?_, ?_⟩, ?_, ?_⟩
    · constructor
      rw [Measure.map_apply hm_inv MeasurableSet.univ, Set.preimage_univ, measure_univ]
    · rw [Measure.map_map measurable_neg hm_inv]
      have hcomm : (fun x : E4 => -x) ∘ (fun x : E4 => s⁻¹ • x) =
          (fun x : E4 => s⁻¹ • x) ∘ (fun x : E4 => -x) := by ext x; simp
      rw [hcomm, ← Measure.map_map hm_inv measurable_neg, heven]
    · rw [Measure.map_apply hm_inv (Finset.finite_toSet shellU).isClosed.measurableSet.compl, hpre_U]
      exact hsupp
    · have hwt : weightOf (lam.map (fun x : E4 => s⁻¹ • x)) = fun ξ => weightOf lam (s⁻¹ • ξ) := by
        ext ξ; rw [weightOf, weightOf, hfc_map lam ξ]
      rw [hwt]
      exact admissible_rescale hadm s⁻¹
  · rintro ⟨hsupp, ⟨hprob_m, heven_m⟩, _, hadm_m⟩
    have hlam_eq : lam = (lam.map (fun x : E4 => s⁻¹ • x)).map (fun x : E4 => s • x) := by
      rw [Measure.map_map hm_fwd hm_inv, hcomp_id1, Measure.map_id]
    have hprob : IsProbabilityMeasure lam := by
      rw [hlam_eq]
      exact ⟨by rw [Measure.map_apply hm_fwd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have heven : lam.map (fun x => -x) = lam := by
      nth_rw 1 [hlam_eq]
      rw [Measure.map_map measurable_neg hm_fwd]
      have hcomm : (fun x : E4 => -x) ∘ (fun x : E4 => s • x) =
          (fun x : E4 => s • x) ∘ (fun x : E4 => -x) := by ext x; simp
      rw [hcomm, ← Measure.map_map hm_fwd measurable_neg, heven_m, ← hlam_eq]
    have hadm : Admissible (weightOf lam) := by
      have hwt : weightOf lam = fun ξ => weightOf (lam.map (fun x : E4 => s⁻¹ • x)) (s • ξ) := by
        ext ξ; rw [weightOf, weightOf, hfc_map lam (s • ξ), smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      rw [hwt]
      exact admissible_rescale hadm_m s
    refine ⟨⟨hprob, heven⟩, hadm, ?_⟩
    rw [integral_weightOf_thickenedShell hlaw r lam, hcost_val]
    have hae : ∀ᵐ x ∂lam,
        shellM x * radialB lawZ (r * ‖x‖) = shellM (s • stdBasis 0) * radialB lawZ (r * s) := by
      filter_upwards [ae_iff.mpr hsupp] with x hx
      rcases hx with ⟨u, hu, rfl⟩
      exact hF_const u hu
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]

end CheckerboardWeights
