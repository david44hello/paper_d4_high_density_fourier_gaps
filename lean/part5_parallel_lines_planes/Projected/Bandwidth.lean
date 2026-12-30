-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.PeriodTest

/-!
# Bandwidth separation for a single period of length at most four
Version 1.00. Part VI, §2. A chord estimate for the squared gap gives strict
separation even at the upper endpoint of the normalized density interval.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps

set_option autoImplicit false

variable {Q h m q k u s ξ : ℝ}

/-- On `1 ≤ Q² ≤ 2`, the chord `(5 + Q²) / 8` lies below the lower bound
for `h²` and strictly above `(Q - 1/2)²`. -/
theorem bandwidth_separation (hQ : 1 ≤ Q) (hQ' : Q ≤ Real.sqrt 2)
    (hh : 0 ≤ h) (hsq : 1 - 1 / (4 * Q ^ 2) ≤ h ^ 2) :
    Q - h < 1 / 2 := by
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hlo : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
  have hhi : Q ^ 2 ≤ 2 := by
    simpa only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
      pow_le_pow_left₀ hQ0.le hQ' 2
  have hchord : (5 + Q ^ 2) / 8 ≤ 1 - 1 / (4 * Q ^ 2) := by
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  have hrat : Q < 10 / 7 :=
    (sq_lt_sq₀ hQ0.le (by norm_num : (0 : ℝ) ≤ 10 / 7)).mp (by linarith only [hhi])
  have hlt : (Q - 1 / 2) ^ 2 < h ^ 2 := by
    linarith only [hchord, hsq, hrat, mul_lt_mul_of_pos_right hrat hQ0]
  rw [sub_lt_comm]
  exact (sq_lt_sq₀ (by linarith only [hQ]) hh).mp hlt

/-- Both bandwidth restrictions and the strict half-period gap. -/
theorem bandwidth_inequalities (hQ : 1 ≤ Q) (hh : h ≤ 1) (hsep : Q - h < 1 / 2) :
    2 * (Q - h) < 1 ∧ 2 * (Q - 1) < 1 ∧ Q / 2 < h := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [hQ, hh, hsep]

/-- Bounds in the original units and for `Q = k / √m`, `h = s / √m`. -/
structure PeriodBandwidth (m k u s : ℝ) : Prop where
  m_lower : 1 / 2 ≤ m
  m_upper : m ≤ 2 / 3
  k_sq : m ≤ k ^ 2 ∧ k ^ 2 ≤ 2 * m
  u_sq : u ^ 2 ≤ 1 / 8
  Q_lower : 1 ≤ k / Real.sqrt m
  Q_upper : k / Real.sqrt m ≤ Real.sqrt 2
  h_nonneg : 0 ≤ s / Real.sqrt m
  h_upper : s / Real.sqrt m ≤ 1
  h_sq : 1 - 1 / (4 * (k / Real.sqrt m) ^ 2) ≤ (s / Real.sqrt m) ^ 2

/-- The period bound gives `k ≤ 2q`. The density bound controls both the
horizontal frequency and the loss in the squared vertical gap. -/
theorem period_bandwidth (hm : 1 / 2 ≤ m) (hm' : m ≤ 2 / 3)
    (hq : 0 < q) (hq' : q ^ 2 ≤ m / 2) (he : 2 * k * u = q)
    (hk : Real.sqrt m ≤ k) (hu : 1 / 4 ≤ u) (hs : s = Real.sqrt (m - u ^ 2)) :
    PeriodBandwidth m k u s := by
  have hm0 : 0 < m := by linarith only [hm]
  have hd : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hk0 := hd.trans_le hk
  have hkl : m ≤ k ^ 2 := by
    simpa only [Real.sq_sqrt hm0.le] using pow_le_pow_left₀ hd.le hk 2
  have hku : k ≤ 2 * q := by
    linarith only [he, mul_le_mul_of_nonneg_left hu hk0.le]
  have hkh : k ^ 2 ≤ 2 * m := by
    linarith only [hq', pow_le_pow_left₀ hk0.le hku 2]
  have hprod : 4 * k ^ 2 * u ^ 2 = q ^ 2 := by rw [← he]; ring
  have hu2 : u ^ 2 ≤ 1 / 8 := by
    apply le_of_mul_le_mul_left _ (pow_pos hk0 2)
    linarith only [hprod, hq', hkl]
  have hs2 : s ^ 2 = m - u ^ 2 := by
    rw [hs, Real.sq_sqrt (by linarith only [hu2, hm])]
  refine ⟨hm, hm', ⟨hkl, hkh⟩, hu2, (one_le_div hd).mpr hk, ?_, ?_, ?_, ?_⟩
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow, Real.sq_sqrt hm0.le, div_le_iff₀ hm0]
    exact hkh
  · rw [hs]
    positivity
  · rw [div_le_one hd, hs]
    exact Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg u))
  · have hqm : q ≤ m := by
      apply le_of_sq_le_sq _ hm0.le
      linarith only [hq', mul_le_mul_of_nonneg_left hm hm0.le]
    have hqm2 := pow_le_pow_left₀ hq.le hqm 2
    rw [sub_le_comm, le_div_iff₀ (by positivity), div_pow, div_pow, Real.sq_sqrt hm0.le, hs2]
    field_simp
    linarith only [hprod, hqm2]

theorem PeriodBandwidth.u_upper (b : PeriodBandwidth m k u s) :
    u ≤ 1 / (2 * Real.sqrt 2) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [b.u_sq]

theorem PeriodBandwidth.h_lower (b : PeriodBandwidth m k u s) :
    Real.sqrt (1 - 1 / (4 * (k / Real.sqrt m) ^ 2)) ≤ s / Real.sqrt m :=
  (Real.sqrt_le_left b.h_nonneg).mpr b.h_sq

theorem PeriodBandwidth.separation (b : PeriodBandwidth m k u s) :
    k / Real.sqrt m - s / Real.sqrt m < 1 / 2 :=
  bandwidth_separation b.Q_lower b.Q_upper b.h_nonneg b.h_sq

theorem PeriodBandwidth.half_lt (b : PeriodBandwidth m k u s) : k / 2 < s := by
  have hd : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith only [b.m_lower])
  have ht := (bandwidth_inequalities b.Q_lower b.h_upper b.separation).2.2
  rw [div_right_comm] at ht
  exact (div_lt_div_iff_of_pos_right hd).mp ht

/-- The frequency delivered by the distinct-shift branch of the period test
gives a doubled normal of squared length strictly below `7/6`. -/
theorem PeriodBandwidth.doubled_normal_sq (b : PeriodBandwidth m k u s)
    (hξ : |ξ| ≤ k - s) : 4 * (u ^ 2 + ξ ^ 2) < 7 / 6 := by
  have hm0 : 0 < m := by linarith only [b.m_lower]
  have hsep := b.separation
  rw [← sub_div, div_lt_iff₀ (Real.sqrt_pos.mpr hm0)] at hsep
  have hξ2 := pow_lt_pow_left₀ (hξ.trans_lt hsep) (abs_nonneg ξ) (two_ne_zero : (2 : ℕ) ≠ 0)
  rw [sq_abs, mul_pow, Real.sq_sqrt hm0.le] at hξ2
  linarith only [hξ2, b.u_sq, b.m_upper]

theorem PeriodBandwidth.doubled_normal_length (b : PeriodBandwidth m k u s)
    (hξ : |ξ| ≤ k - s) : Real.sqrt (4 * (u ^ 2 + ξ ^ 2)) < 7 / 6 :=
  (Real.sqrt_lt (by positivity) (by norm_num)).mpr (by linarith only [b.doubled_normal_sq hξ])

variable {I : Type} {p : I → ℝ} {w : I → ℂ}

/-- Apply the one-weight theorem to a height list already scaled by `√m`. -/
theorem PeriodBandwidth.period_test_scaled (b : PeriodBandwidth m k u s)
    (ht : LineTB p) (hw : ∀ i, ‖w i‖ = 1)
    (hg : heightGap p (fun _ => 1) (2 * (k / Real.sqrt m)) 1)
    (hg' : heightGap p w 0 (s / Real.sqrt m)) :
    PeriodTest (k / Real.sqrt m) (s / Real.sqrt m) p w :=
  period_test b.Q_lower b.h_upper b.separation ht hw hg hg'

-- For d ≥ 1/2 the preimage of a unit ball is covered by two unit balls.
private theorem period_scale_tb {d : ℝ} (hd : 1 / 2 ≤ d) (ht : LineTB p) :
    LineTB (fun i => d * p i) := by
  classical
  have hd0 : 0 < d := by linarith only [hd]
  obtain ⟨N, hN⟩ := ht
  refine ⟨N + N, fun x => ?_⟩
  obtain ⟨A, hA, ha⟩ := hN (x / d - 1)
  obtain ⟨B, hB, hb⟩ := hN (x / d + 1)
  refine ⟨A ∪ B, (Finset.card_union_le _ _).trans (add_le_add hA hB), fun i hi => ?_⟩
  have hi' : |p i - x / d| ≤ 2 := by
    apply le_of_mul_le_mul_left _ hd0
    calc
      d * |p i - x / d| = |d * (p i - x / d)| := by rw [abs_mul, abs_of_pos hd0]
      _ = |d * p i - x| := by rw [mul_sub, mul_div_cancel₀ _ hd0.ne']
      _ ≤ 1 := hi
      _ ≤ d * 2 := by linarith only [hd]
  rw [abs_le] at hi'
  rw [Finset.mem_union]
  rcases le_total (p i) (x / d) with h | h
  · exact Or.inl (ha i (abs_le.mpr (by constructor <;> linarith only [hi'.1, h])))
  · exact Or.inr (hb i (abs_le.mpr (by constructor <;> linarith only [hi'.2, h])))

open MeasureTheory FourierTransform
open scoped SchwartzMap

/-- Scaling heights divides both the density and the gap radius by the
scale factor. The occurrence weights are unchanged. -/
theorem period_scale_gap {d ρ r : ℝ} (hd : 0 < d) (hg : heightGap p w ρ r) :
    heightGap (fun i => d * p i) w (ρ / d) (r / d) := by
  intro φ _ hφ
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 d⁻¹ (inv_ne_zero hd.ne'))
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ
  have hf (x : ℝ) : f x = φ (x / d) := by
    change φ (d⁻¹ * x) = _
    rw [mul_comm, ← div_eq_mul_inv]
  have hpre : tsupport f ⊆ (fun x => x / d) ⁻¹' tsupport φ := by
    refine closure_minimal ?_ ((isClosed_tsupport φ).preimage (continuous_id.div_const d))
    intro x hx
    change f x ≠ 0 at hx
    rw [hf] at hx
    exact subset_tsupport φ hx
  have hs : tsupport f ⊆ Set.Ioo (-r) r := by
    intro x hx
    have hx' : -(r / d) < x / d ∧ x / d < r / d := hφ (hpre hx)
    rw [← neg_div] at hx'
    exact ⟨(div_lt_div_iff_of_pos_right hd).mp hx'.1, (div_lt_div_iff_of_pos_right hd).mp hx'.2⟩
  have hc : HasCompactSupport f :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport f)
      (hs.trans Set.Ioo_subset_Icc_self)
  have hF (y : ℝ) : (𝓕 f) y = (d : ℂ) * (𝓕 φ) (d * y) := by
    have hscale (g : ℝ → ℂ) : (∫ x : ℝ, g (x / d)) = (d : ℂ) * ∫ z : ℝ, g z := by
      simpa only [abs_of_pos hd, Complex.real_smul] using Measure.integral_comp_div g d
    rw [SchwartzMap.fourier_coe f, SchwartzMap.fourier_coe φ,
      Real.fourier_eq', Real.fourier_eq', ← hscale]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hf, Real.inner_apply, show x / d * (d * y) = x * y by field_simp]
  have hsum := (hg f hc hs).mul_left (d : ℂ)⁻¹
  rw [hf, zero_div] at hsum
  rw [Complex.ofReal_div, div_eq_mul_inv, mul_comm (ρ : ℂ), mul_assoc]
  refine hsum.congr_fun fun i => ?_
  rw [hF, mul_left_comm (w i), inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hd.ne')]

/-- The period test in the original height units, including the endpoint
`1 / u = 4`. The resulting frequency bound is `|ξ| ≤ k - s`. -/
theorem period_test_of_bounds (hm : 1 / 2 ≤ m) (hm' : m ≤ 2 / 3)
    (hq : 0 < q) (hq' : q ^ 2 ≤ m / 2) (he : 2 * k * u = q)
    (hk : Real.sqrt m ≤ k) (hu : 1 / 4 ≤ u) (hs : s = Real.sqrt (m - u ^ 2))
    (ht : LineTB p) (hw : ∀ i, ‖w i‖ = 1)
    (hg : heightGap p (fun _ => 1) (2 * k) (Real.sqrt m)) (hg' : heightGap p w 0 s) :
    PeriodTest k s p w := by
  have b := period_bandwidth hm hm' hq hq' he hk hu hs
  have hd : 1 / 2 ≤ Real.sqrt m := Real.le_sqrt_of_sq_le (by linarith only [hm])
  have hd0 : 0 < Real.sqrt m := by linarith only [hd]
  apply PeriodTest.unscale hd0
  apply b.period_test_scaled (period_scale_tb hd ht) hw
  · simpa only [mul_div_assoc, div_self hd0.ne'] using period_scale_gap hd0 hg
  · simpa only [zero_div] using period_scale_gap hd0 hg'

end Projected
