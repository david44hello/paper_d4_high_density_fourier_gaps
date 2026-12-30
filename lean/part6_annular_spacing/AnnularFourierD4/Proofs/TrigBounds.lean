-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Elementary Numerical and Trigonometric Inequalities for Sections 4 and 5
Version 1.00. Self-contained algebraic and alternating Taylor polynomial bounds for `sin`, `cos`,
`tan`, `π`, and cube/square roots used in the geometric estimates of Sections 4 and 5.
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4.TrigBounds

open Real

/-! ### 1. `π` bounds -/

theorem pi_gt_314159 : (3.14159 : ℝ) < π := by
  have := Real.pi_gt_d6
  linarith

theorem pi_lt_314160 : π < (3.14160 : ℝ) := by
  have := Real.pi_lt_d6
  linarith

/-! ### 2. Alternating Taylor bounds for `sin` and `cos` on `[0, ∞)`

By repeated integration from `cos t ≤ 1` on `[0, x]` (via `MonotoneOn` / `HasDerivAt`):
* `cos x ≤ 1`
* `sin x ≤ x`
* `1 - x^2 / 2 ≤ cos x`
* `x - x^3 / 6 ≤ sin x`
* `cos x ≤ 1 - x^2 / 2 + x^4 / 24`
* `sin x ≤ x - x^3 / 6 + x^5 / 120`
* `1 - x^2 / 2 + x^4 / 24 - x^6 / 720 ≤ cos x`
* `x - x^3 / 6 + x^5 / 120 - x^7 / 5040 ≤ sin x`
* `cos x ≤ 1 - x^2 / 2 + x^4 / 24 - x^6 / 720 + x^8 / 40320`
* `sin x ≤ x - x^3 / 6 + x^5 / 120 - x^7 / 5040 + x^9 / 362880`
* `1 - x^2 / 2 + x^4 / 24 - x^6 / 720 + x^8 / 40320 - x^10 / 3628800 ≤ cos x`
* `x - x^3 / 6 + x^5 / 120 - x^7 / 5040 + x^9 / 362880 - x^11 / 39916800 ≤ sin x`
* `cos x ≤ 1 - x^2 / 2 + x^4 / 24 - x^6 / 720 + x^8 / 40320 - x^10 / 3628800 + x^12 / 479001600`
-/

private theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0)
    (hderiv : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hf y).continuousAt.continuousWithinAt)
      (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hf y).deriv]; exact hderiv y (le_of_lt (by simpa using hy)))
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

theorem sin_le_self {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x := by
  have h := nonneg_of_deriv_nonneg (f := fun t => t - sin t) (f' := fun t => 1 - cos t)
    (fun t => (hasDerivAt_id t).sub (hasDerivAt_sin t)) (by simp)
    (fun t _ => sub_nonneg.mpr (cos_le_one t)) hx
  linarith

theorem cos_ge_deg2 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => cos t - (1 - t ^ 2 / 2)) (f' := fun t => t - sin t)
    (fun t => by
      have h1 := hasDerivAt_cos t
      have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2) using 1
        ring
      convert h1.sub h2 using 1; ring)
    (by norm_num) (fun t ht => sub_nonneg.mpr (sin_le_self ht)) hx
  linarith

theorem sin_ge_deg3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => sin t - (t - t ^ 3 / 6)) (f' := fun t => cos t - (1 - t ^ 2 / 2))
    (fun t => by
      have h1 := hasDerivAt_sin t
      have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t := by
        exact ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by ring)
      exact h1.sub h2)
    (by norm_num) (fun t ht => sub_nonneg.mpr (cos_ge_deg2 ht)) hx
  linarith

theorem cos_le_deg4 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t)
    (f' := fun t => sin t - (t - t ^ 3 / 6))
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-t + t ^ 3 / 6) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24) using 1
        ring
      convert h1.sub (hasDerivAt_cos t) using 1; ring)
    (by norm_num) (fun t ht => sub_nonneg.mpr (sin_ge_deg3 ht)) hx
  linarith

theorem sin_le_deg5 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t)
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120)
          (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
        exact (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv (by ring)
      exact h1.sub (hasDerivAt_sin t))
    (by norm_num) (fun t ht => sub_nonneg.mpr (cos_le_deg4 ht)) hx
  linarith

theorem cos_ge_deg6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t)
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
          (-t + t ^ 3 / 6 - t ^ 5 / 120) t := by
        convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720) using 1
        ring
      convert (hasDerivAt_cos t).sub h1 using 1; ring)
    (by norm_num) (fun t ht => sub_nonneg.mpr (sin_le_deg5 ht)) hx
  linarith

theorem sin_ge_deg7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t => by
      have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t := by
        exact ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).congr_deriv
          (by ring)
      exact (hasDerivAt_sin t).sub h1)
    (by norm_num) (fun t ht => sub_nonneg.mpr (cos_ge_deg6 ht)) hx
  linarith

theorem cos_le_deg8 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - cos t)
    (f' := fun t => sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (fun t => by
      have h1 : HasDerivAt
          (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320)
          (-t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040) t := by
        convert ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320) using 1
        ring
      convert h1.sub (hasDerivAt_cos t) using 1; ring)
    (by norm_num) (fun t ht => sub_nonneg.mpr (sin_ge_deg7 ht)) hx
  linarith

theorem sin_le_deg9 {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - cos t)
    (fun t => by
      have h1 : HasDerivAt
          (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) t := by
        exact (((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).congr_deriv (by ring)
      exact h1.sub (hasDerivAt_sin t))
    (by norm_num) (fun t ht => sub_nonneg.mpr (cos_le_deg8 ht)) hx
  linarith

/-! ### 3. Section 4 concrete trigonometric and numerical bounds -/

theorem sin_086_lt : sin (0.86 : ℝ) < (Real.sqrt 3 / 2) / 1.14 := by
  have h1 := sin_le_deg9 (x := (0.86 : ℝ)) (by norm_num)
  have h2 : (0.75785 : ℝ) < Real.sqrt 3 / 2 / 1.14 := by
    rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]
    have : ((0.75785 : ℝ) * 1.14 * 2) ^ 2 < 3 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_nonneg 3]
  linarith

theorem sin_1069_lt : sin (1.069 : ℝ) < 1 / 1.14 := by
  have h1 := sin_le_deg9 (x := (1.069 : ℝ)) (by norm_num)
  linarith

theorem tan_1004_lt : tan (1.004 : ℝ) < 1.6 := by
  rw [tan_eq_sin_div_cos]
  have hs := sin_le_deg9 (x := (1.004 : ℝ)) (by norm_num)
  have hc := cos_ge_deg6 (x := (1.004 : ℝ)) (by norm_num)
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem tan_1213_lt : tan (1.213 : ℝ) < 2.7 := by
  rw [tan_eq_sin_div_cos]
  have hs := sin_le_deg9 (x := (1.213 : ℝ)) (by norm_num)
  have hc := cos_ge_deg6 (x := (1.213 : ℝ)) (by norm_num)
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem length_bound_107 : (1.14 : ℝ) * sin (1.213 : ℝ) < 1.07 := by
  have hs := sin_le_deg9 (x := (1.213 : ℝ)) (by norm_num)
  linarith

theorem vol_coeff_lt_six : (7 * π) / (12 * (4 / 13 : ℝ)) < 6 := by
  have := pi_lt_314160
  rw [div_lt_iff₀ (by norm_num)]
  linarith

theorem cos_083_gt : (0.674 : ℝ) < cos (0.83 : ℝ) := by
  have := cos_ge_deg6 (x := (0.83 : ℝ)) (by norm_num)
  linarith

/-- For `u, v ∈ [1, 1.07]` and `cos θ ≥ cos(0.83)`, `u² + v² - 2uv cos θ < 3/4`. -/
theorem dist_sq_lt_three_quarters {u v c : ℝ}
    (hu1 : 1 ≤ u) (hu2 : u ≤ 1.07) (hv1 : 1 ≤ v) (hv2 : v ≤ 1.07)
    (hc : cos (0.83 : ℝ) ≤ c) :
    u ^ 2 + v ^ 2 - 2 * u * v * c < 3 / 4 := by
  have hc' : (0.674 : ℝ) < c := cos_083_gt.trans_le hc
  have huv : 0 < u * v := by positivity
  have hstep : u ^ 2 + v ^ 2 - 2 * u * v * c ≤ u ^ 2 + v ^ 2 - 2 * u * v * 0.674 := by
    nlinarith
  have hquad : u ^ 2 + v ^ 2 - 2 * u * v * 0.674 < 3 / 4 := by
    have hu_t : (u - 1) * (u - 1.07) ≤ 0 := by nlinarith
    have hv_t : (v - 1) * (v - 1.07) ≤ 0 := by nlinarith
    nlinarith
  linarith

theorem s3_cap_fraction_gt : (0.415 - sin (0.83 : ℝ) / 2) / π > 1 / 70 := by
  have hs := sin_le_deg9 (x := (0.83 : ℝ)) (by norm_num)
  have hp := pi_lt_314160
  rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) Real.pi_pos]
  linarith

theorem s2_chord_bound : (3 / 4 - (0.17 : ℝ) ^ 2 - (0.155 : ℝ) ^ 2) / (0.905 : ℝ) ^ 2 > (0.90 : ℝ) ^ 2 := by
  norm_num

theorem s2_cap_fraction_gt : (1 - Real.sqrt (1 - (0.45 : ℝ) ^ 2)) / 2 > 1 / 19 := by
  rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) (by norm_num)]
  have hsq : Real.sqrt (1 - (0.45 : ℝ) ^ 2) < 17 / 19 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

theorem retained_volume_gt_half :
    (π ^ 2 / 2) * (0.57 : ℝ) ^ 4 - 630 * 6 * (0.01721 : ℝ) ^ 3 > 1 / 2 := by
  have hp := pi_gt_314159
  nlinarith

/-- Angle bounds for Section 4 axial/perpendicular components. -/
theorem cos_086_lt : cos (0.86 : ℝ) < 0.6525 := by
  have := cos_le_deg8 (x := (0.86 : ℝ)) (by norm_num)
  linarith

theorem cos_1004_gt : (0.536 : ℝ) < cos (1.004 : ℝ) := by
  have := cos_ge_deg6 (x := (1.004 : ℝ)) (by norm_num)
  linarith

theorem sin_086_gt : (0.757 : ℝ) < sin (0.86 : ℝ) := by
  have := sin_ge_deg7 (x := (0.86 : ℝ)) (by norm_num)
  linarith

theorem sin_1004_lt : sin (1.004 : ℝ) < 0.844 := by
  have := sin_le_deg9 (x := (1.004 : ℝ)) (by norm_num)
  linarith

/-! ### 4. Section 5 concrete algebraic bounds -/

/-- For `j = 1`, `x ∈ [1, 1.30]`, `D₃² = (3 / (π √x))^(2/3) = (9 / (π² x))^(1/3) < 0.971`. -/
theorem j1_D3_sq_lt {x : ℝ} (hx : 1 ≤ x) :
    (3 / (π * Real.sqrt x)) ^ (2 / 3 : ℝ) < 0.971 := by
  have hp := pi_gt_314159
  have hsq : 1 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hbase : 3 / (π * Real.sqrt x) < 0.955 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hpos : 0 ≤ 3 / (π * Real.sqrt x) := by positivity
  have hpow : (3 / (π * Real.sqrt x)) ^ (2 / 3 : ℝ) ≤ (0.955 : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hpos hbase.le (by norm_num)
  have hnum : (0.955 : ℝ) ^ (2 / 3 : ℝ) < 0.971 := by
    have h3 : ((0.955 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℝ) < (0.971 : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 0.955)]
      norm_num
    by_contra h
    push Not at h
    have := Real.rpow_le_rpow (by norm_num) h (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  linarith

theorem j1_cond1_lt {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 1.30) :
    (3 / (π * Real.sqrt x)) ^ (2 / 3 : ℝ) + 9 * x / 16 < 16 / 9 := by
  have h := j1_D3_sq_lt hx1
  linarith

theorem j1_cond2_lt {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 1.30) :
    (9 / 4 : ℝ) * (3 / (π * Real.sqrt x)) ^ (2 / 3 : ℝ) + x / 2 < 2.75 := by
  have hp := pi_gt_314159
  by_cases h1 : x ≤ 1.12
  · have hD := j1_D3_sq_lt hx1
    linarith
  · push Not at h1
    by_cases h2 : x ≤ 1.22
    · have hsq : (1.058 : ℝ) < Real.sqrt x := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith
      have hbase : 3 / (π * Real.sqrt x) < 0.903 := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hpow : (3 / (π * Real.sqrt x)) ^ (2 / 3 : ℝ) < 0.935 := by
        have ha : (3 / (π * Real.sqrt x)) ^ (2 / 3 : ℝ) ≤ (0.903 : ℝ) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbase.le (by norm_num)
        have hb : (0.903 : ℝ) ^ (2 / 3 : ℝ) < 0.935 := by
          have h3 : ((0.903 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℝ) < (0.935 : ℝ) ^ (3 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 0.903)]; norm_num
          by_contra hc; push Not at hc
          linarith [Real.rpow_le_rpow (by norm_num) hc (by norm_num : (0 : ℝ) ≤ 3)]
        linarith
      linarith
    · push Not at h2
      have hsq : (1.104 : ℝ) < Real.sqrt x := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith
      have hbase : 3 / (π * Real.sqrt x) < 0.866 := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hpow : (3 / (π * Real.sqrt x)) ^ (2 / 3 : ℝ) < 0.909 := by
        have ha : (3 / (π * Real.sqrt x)) ^ (2 / 3 : ℝ) ≤ (0.866 : ℝ) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbase.le (by norm_num)
        have hb : (0.866 : ℝ) ^ (2 / 3 : ℝ) < 0.909 := by
          have h3 : ((0.866 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℝ) < (0.909 : ℝ) ^ (3 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 0.866)]; norm_num
          by_contra hc; push Not at hc
          linarith [Real.rpow_le_rpow (by norm_num) hc (by norm_num : (0 : ℝ) ≤ 3)]
        linarith
      linarith

/-- For `j = 2`: `δ = √(xy) < 1.075` when `x < 1.30` and `y ≤ (3/(π √x))^(2/3)`. -/
theorem j2_delta_lt {x y : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 1.30) (_hy0 : 0 ≤ y)
    (hy : y ≤ (3 / (π * Real.sqrt x)) ^ (2 / 3 : ℝ)) :
    Real.sqrt (x * y) < 1.075 := by
  have hp := pi_gt_314159
  have hxy : x * y ≤ (3 * x / π) ^ (2 / 3 : ℝ) := by
    have h1 : x * (3 / (π * Real.sqrt x)) ^ (2 / 3 : ℝ) = (3 * x / π) ^ (2 / 3 : ℝ) := by
      have hxpos : 0 < x := by linarith
      have h3 : (x * (3 / (π * Real.sqrt x)) ^ (2 / 3 : ℝ)) ^ (3 : ℝ) =
          ((3 * x / π) ^ (2 / 3 : ℝ)) ^ (3 : ℝ) := by
        rw [Real.mul_rpow hxpos.le (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
        norm_num
        have hpi : π ≠ 0 := Real.pi_pos.ne'
        have hsqx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
        field_simp
        rw [Real.sq_sqrt hxpos.le]
      have hleft : 0 ≤ x * (3 / (π * Real.sqrt x)) ^ (2 / 3 : ℝ) := by positivity
      have hright : 0 ≤ (3 * x / π) ^ (2 / 3 : ℝ) := by positivity
      exact Real.rpow_left_injOn (by norm_num : (3 : ℝ) ≠ 0) hleft hright h3
    calc
      x * y ≤ x * (3 / (π * Real.sqrt x)) ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hy (by linarith)
      _ = (3 * x / π) ^ (2 / 3 : ℝ) := h1
  have hbound : (3 * x / π) ^ (2 / 3 : ℝ) < (1.075 : ℝ) ^ 2 := by
    have hbase : 3 * x / π < 1.242 := by
      rw [div_lt_iff₀ Real.pi_pos]
      nlinarith
    have h1 : (3 * x / π) ^ (2 / 3 : ℝ) ≤ (1.242 : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hbase.le (by norm_num)
    have h2 : (1.242 : ℝ) ^ (2 / 3 : ℝ) < (1.075 : ℝ) ^ 2 := by
      have h3 : ((1.242 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℝ) < ((1.075 : ℝ) ^ 2) ^ (3 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1.242)]
        norm_num
      by_contra hc; push Not at hc
      linarith [Real.rpow_le_rpow (by norm_num) hc (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  rw [Real.sqrt_lt' (by norm_num)]
  linarith

/-- Section 5, `j = 2`, condition (1): `2/(π δ) + (9/4)(δ/2 - 0.021) < 16/9` on `[√3/2, 1.075]`. -/
theorem j2_cond1_lt {δ : ℝ} (h1 : Real.sqrt 3 / 2 ≤ δ) (h2 : δ ≤ 1.075) :
    2 / (π * δ) + (9 / 4 : ℝ) * (δ / 2 - 0.021) < 16 / 9 := by
  have hp := pi_gt_314159
  have hs3 : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hδpos : 0 < δ := by linarith
  have hδ1 : (0.866 : ℝ) ≤ δ := by linarith
  have hquad : (δ - 0.866) * (δ - 1.075) ≤ 0 := by nlinarith
  have hlin : 2 / (3.14159 * δ) + (9 / 4 : ℝ) * (δ / 2 - 0.021) < 16 / 9 := by
    have hne : (3.14159 : ℝ) * δ ≠ 0 := by positivity
    rw [div_add' _ _ _ hne, div_lt_iff₀ (by positivity)]
    nlinarith
  have hmono : 2 / (π * δ) ≤ 2 / (3.14159 * δ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  linarith

/-- Section 5, `j = 2`, condition (2) for `δ ∈ [0.93, 1.075]`. -/
theorem j2_cond2_high {δ : ℝ} (h1 : 0.93 ≤ δ) (h2 : δ ≤ 1.075) :
    9 / (2 * π * δ) + (3 * Real.sqrt 3 / 4) * δ < 2.75 := by
  have hp := pi_gt_314159
  have hs3 : Real.sqrt 3 < (1.7321 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hquad : (δ - 0.93) * (δ - 1.075) ≤ 0 := by nlinarith
  have h1' : 9 / (2 * π * δ) ≤ 9 / (2 * 3.14159 * δ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  have h2' : (3 * Real.sqrt 3 / 4) * δ ≤ (3 * 1.7321 / 4) * δ := by
    nlinarith
  have h3 : 9 / (2 * 3.14159 * δ) + (3 * 1.7321 / 4) * δ < 2.75 := by
    have hne : 2 * (3.14159 : ℝ) * δ ≠ 0 := by positivity
    rw [div_add' _ _ _ hne, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Section 5, `j = 2`, condition (2) for `δ ∈ [√3/2, 0.93]`. -/
theorem j2_cond2_low {δ : ℝ} (h1 : Real.sqrt 3 / 2 ≤ δ) (h2 : δ ≤ 0.93) :
    9 / (2 * π * δ) + 3 * (0.506 * δ - 0.095) < 2.75 := by
  have hp := pi_gt_314159
  have hs3 : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hδ1 : (0.866 : ℝ) ≤ δ := by linarith
  have hquad : (δ - 0.866) * (δ - 0.93) ≤ 0 := by nlinarith
  have h1' : 9 / (2 * π * δ) ≤ 9 / (2 * 3.14159 * δ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  have h3 : 9 / (2 * 3.14159 * δ) + 3 * (0.506 * δ - 0.095) < 2.75 := by
    have hne : 2 * (3.14159 : ℝ) * δ ≠ 0 := by positivity
    rw [div_add' _ _ _ hne, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Final covolume bound `√(2δ/π) < 1` for `δ < 1.075`. -/
theorem j2_final_covol_lt_one {δ : ℝ} (hδ : δ ≤ 1.075) :
    Real.sqrt (2 * δ / π) < 1 := by
  have hp := pi_gt_314159
  rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]
  linarith

end AnnularFourierD4.TrigBounds
