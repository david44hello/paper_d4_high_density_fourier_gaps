-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement

/-!
# Integrating against measures with local mass bounds

Average over centers of unit balls. For a point in the support of the integrand,
every center within distance one contributes to the average. Tonelli's theorem
then converts a local mass bound into an integral bound against volume.
-/

@[expose] public section
noncomputable section
namespace Annular

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

variable {σ : Measure V} {C : ℝ}

/-- Even a point-dependent finite bound on unit balls gives local finiteness. -/
theorem isLocallyFiniteMeasure_of_unitBall_le {b : V → ℝ}
    (hσ : ∀ y, σ (ball y 1) ≤ ENNReal.ofReal (b y)) : IsLocallyFiniteMeasure σ :=
  ⟨fun x => ⟨ball x 1, ball_mem_nhds x zero_lt_one,
    (hσ x).trans_lt ENNReal.ofReal_lt_top⟩⟩

theorem PhysicalBound.isLocallyFiniteMeasure (hσ : PhysicalBound σ) :
    IsLocallyFiniteMeasure σ := by
  obtain ⟨C, hC⟩ := hσ
  exact isLocallyFiniteMeasure_of_unitBall_le (b := fun _ => C) hC

/-- A local majorant gives a global integral bound after averaging over unit balls. -/
theorem lintegral_mul_volume_unitBall_le [SFinite σ] {f g : V → ℝ≥0∞}
    (hf : Measurable f) (hfg : ∀ x y, dist x y < 1 → f x ≤ g y) :
    (∫⁻ x, f x ∂σ) * volume (ball (0 : V) 1) ≤ ∫⁻ y, g y * σ (ball y 1) := by
  let F : V → V → ℝ≥0∞ := fun x => (ball x 1).indicator (fun _ => f x)
  have hF : Measurable (Function.uncurry F) := by
    have hs : MeasurableSet {p : V × V | dist p.2 p.1 < 1} :=
      measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
    exact (hf.comp measurable_fst).indicator hs
  calc
    _ = ∫⁻ x, ∫⁻ y, F x y ∂volume ∂σ := by
      simp only [F, lintegral_indicator_const measurableSet_ball,
        volume.addHaar_ball_center, lintegral_mul_const _ hf]
    _ = ∫⁻ y, ∫⁻ x, F x y ∂σ ∂volume := lintegral_lintegral_swap hF.aemeasurable
    _ ≤ _ := by
      refine lintegral_mono fun y => ?_
      rw [← lintegral_indicator_const measurableSet_ball (g y)]
      refine lintegral_mono fun x => ?_
      by_cases h : dist x y < 1
      · simpa [F, mem_ball, dist_comm y x, h] using hfg x y h
      · simp [F, mem_ball, dist_comm y x, h]

/-- The local mass bound controls all closed balls, uniformly in their center. -/
theorem measure_closedBall_le_of_unitBall (hσ : ∀ y, σ (ball y 1) ≤ ENNReal.ofReal C)
    (z : V) {R : ℝ} (hR : 0 ≤ R) :
    σ (closedBall z R) ≤ ENNReal.ofReal C * ENNReal.ofReal ((R + 1) ^ 4) := by
  let := (show PhysicalBound σ from ⟨C, hσ⟩).isLocallyFiniteMeasure
  have havg := lintegral_mul_volume_unitBall_le (σ := σ)
    (f := (closedBall z R).indicator (fun _ => 1))
    (g := (ball z (R + 1)).indicator (fun _ => 1))
    (measurable_const.indicator measurableSet_closedBall) (by
      intro x y hxy
      by_cases hx : x ∈ closedBall z R
      · have hy : y ∈ ball z (R + 1) := by
          rw [mem_closedBall] at hx
          rw [mem_ball]
          linarith [dist_triangle y x z, dist_comm x y]
        simp [hx, hy]
      · simp [hx])
  rw [lintegral_indicator_const measurableSet_closedBall, one_mul] at havg
  apply (ENNReal.mul_le_mul_iff_left
    (measure_ball_pos volume (0 : V) zero_lt_one).ne' measure_ball_ne_top).mp
  refine havg.trans ?_
  calc
    _ ≤ ∫⁻ y, (ball z (R + 1)).indicator (fun _ => ENNReal.ofReal C) y := by
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ ball z (R + 1)
      · simpa [hy] using hσ y
      · simp [hy]
    _ = _ := by
      rw [lintegral_indicator_const measurableSet_ball, volume.addHaar_ball z (by linarith),
        ← mul_assoc, finrank_euclideanSpace_fin]

theorem measure_ball_le_of_unitBall (hσ : ∀ y, σ (ball y 1) ≤ ENNReal.ofReal C)
    (z : V) {R : ℝ} (hR : 0 ≤ R) :
    σ (ball z R) ≤ ENNReal.ofReal C * ENNReal.ofReal ((R + 1) ^ 4) :=
  (measure_mono ball_subset_closedBall).trans (measure_closedBall_le_of_unitBall hσ z hR)

private theorem inv_pow_le_near (n : ℕ) (x y : V) (h : dist x y < 1) :
    ((1 + ‖x‖) ^ n)⁻¹ ≤ 2 ^ n * ((1 + ‖y‖) ^ n)⁻¹ := by
  have hd := dist_triangle y x 0
  rw [dist_zero_right, dist_zero_right, dist_comm y x] at hd
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg x]) n

/-- Uniform integrability of a power weight. A degree `k` allowance in the local
mass bound costs `k` extra powers of decay. This also covers the polynomial count
bounds obtained before passing to a limit in the detection argument. -/
theorem uniform_integral_inv_pow_of_polynomial (C : ℝ) (k p : ℕ) (hp : 4 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ : Measure V,
      (∀ y, σ (ball y 1) ≤ ENNReal.ofReal (C * (1 + ‖y‖) ^ k)) →
      Integrable (fun x => ((1 + ‖x‖) ^ (p + k))⁻¹) σ ∧
      (∫ x, ((1 + ‖x‖) ^ (p + k))⁻¹ ∂σ) ≤ B := by
  let w (n : ℕ) (x : V) : ℝ := ((1 + ‖x‖) ^ n)⁻¹
  have hw : Integrable (w p) volume := by
    have hd : (Module.finrank ℝ V : ℝ) < (p : ℝ) := by
      rw [finrank_euclideanSpace_fin]
      exact_mod_cast hp
    convert integrable_one_add_norm (μ := volume) hd using 1
    funext x
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  let g (y : V) := ENNReal.ofReal (2 ^ (p + k) * w p y)
  let v := volume (ball (0 : V) 1)
  have hv : v ≠ 0 := (measure_ball_pos volume (0 : V) zero_lt_one).ne'
  let A := ((∫⁻ y, g y) * ENNReal.ofReal C) / v
  have hA : A ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top
      (hw.const_mul (2 ^ (p + k))).lintegral_lt_top.ne ENNReal.ofReal_ne_top) hv
  refine ⟨A.toReal, ENNReal.toReal_nonneg, fun σ hσ => ?_⟩
  let := isLocallyFiniteMeasure_of_unitBall_le (b := fun y => C * (1 + ‖y‖) ^ k) hσ
  have hm : Measurable (w (p + k)) := by unfold w; fun_prop
  have hnonneg : 0 ≤ᵐ[σ] w (p + k) := Eventually.of_forall fun x => by
    change 0 ≤ ((1 + ‖x‖) ^ (p + k))⁻¹
    positivity
  have hb : (∫⁻ x, ENNReal.ofReal (w (p + k) x) ∂σ) ≤ A := by
    apply (ENNReal.le_div_iff_mul_le (.inl hv) (.inl measure_ball_ne_top)).mpr
    refine (lintegral_mul_volume_unitBall_le
      (g := fun y => ENNReal.ofReal (2 ^ (p + k) * w (p + k) y))
      hm.ennreal_ofReal (fun x y h => ENNReal.ofReal_le_ofReal (inv_pow_le_near _ x y h))).trans ?_
    rw [← lintegral_mul_const' _ g ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    refine (mul_le_mul_right (hσ y) _).trans ?_
    have hc : w (p + k) y * (1 + ‖y‖) ^ k = w p y := by
      unfold w
      rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    rw [mul_comm C, ENNReal.ofReal_mul (q := C) (by positivity), ← mul_assoc,
      ← ENNReal.ofReal_mul (by unfold w; positivity), mul_assoc (2 ^ (p + k) : ℝ), hc]
  exact ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hnonneg).mp
      (ne_top_of_le_ne_top hA hb),
    (integral_eq_lintegral_of_nonneg_ae hnonneg hm.aestronglyMeasurable).trans_le
      (ENNReal.toReal_mono hA hb)⟩

/-- A single constant works for every measure with this unit-ball bound. -/
theorem uniform_integral_inv_pow (C : ℝ) (p : ℕ) (hp : 4 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ : Measure V,
      (∀ y, σ (ball y 1) ≤ ENNReal.ofReal C) →
      Integrable (fun x => ((1 + ‖x‖) ^ p)⁻¹) σ ∧
      (∫ x, ((1 + ‖x‖) ^ p)⁻¹ ∂σ) ≤ B := by
  simpa using uniform_integral_inv_pow_of_polynomial C 0 p hp

/-- This instance can be installed locally to use mathlib's Schwartz integral API. -/
theorem PhysicalBound.hasTemperateGrowth (hσ : PhysicalBound σ) : σ.HasTemperateGrowth := by
  obtain ⟨C, hC⟩ := hσ
  obtain ⟨_, _, h⟩ := uniform_integral_inv_pow C 5 (by norm_num)
  refine ⟨5, ?_⟩
  convert (h σ hC).1 using 1
  funext x
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

end Annular
