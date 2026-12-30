-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Triangle

/-!
# Length bounds for fibers supported on parallel rows
Version 1.00. Part IV, §§8–9. The row gap includes the equality case
needed for the limiting grid in Part VI, §1.
-/

@[expose] public section
namespace Projected

set_option autoImplicit false

variable {m q k u : ℝ}

/-- Clearing the denominator separates the three possible sources of strictness. -/
private theorem grid_gap_scaled (hk : 0 < k ^ 2) :
    (m - k ^ 2 / 4 - q ^ 2 / (4 * k ^ 2)) * (4 * k ^ 2) =
      (m - 1 / 2) * (4 * k ^ 2 - 1 / 2) + (m / 2 - q ^ 2) +
        (1 + Real.sqrt 3 / 2 - k ^ 2) * (k ^ 2 - 1 + Real.sqrt 3 / 2) := by
  rw [sub_mul, div_mul_cancel₀ _ (show 4 * k ^ 2 ≠ 0 by positivity)]
  linarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Part IV, §8. The closed comparison for the squared gap of a single row. -/
theorem grid_gap_nonneg (hm : 1 / 2 ≤ m) (hq : q ^ 2 ≤ m / 2)
    (hk : m ≤ k ^ 2) (hk' : k ^ 2 ≤ 1 + Real.sqrt 3 / 2) :
    0 ≤ m - k ^ 2 / 4 - q ^ 2 / (4 * k ^ 2) := by
  have hk₀ : 0 < k ^ 2 := by linarith only [hm, hk]
  apply le_of_mul_le_mul_right _ (show 0 < 4 * k ^ 2 by positivity)
  rw [zero_mul, grid_gap_scaled hk₀]
  have hs : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact add_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hm) (by linarith only [hm, hk])) (sub_nonneg.mpr hq))
    (mul_nonneg (sub_nonneg.mpr hk') (by linarith only [hm, hk, hs]))

/-- Part VI, §1. The squared gap vanishes precisely at the simultaneous endpoint. -/
theorem grid_gap_eq_iff (hm : 1 / 2 ≤ m) (hq₀ : 0 < q) (hq : q ^ 2 ≤ m / 2)
    (hk : m ≤ k ^ 2) (hk' : k ^ 2 ≤ 1 + Real.sqrt 3 / 2) :
    m - k ^ 2 / 4 - q ^ 2 / (4 * k ^ 2) = 0 ↔
      m = 1 / 2 ∧ q = 1 / 2 ∧ k ^ 2 = 1 + Real.sqrt 3 / 2 := by
  have hk₀ : 0 < k ^ 2 := by linarith only [hm, hk]
  have hs : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ha : 0 < 4 * k ^ 2 - 1 / 2 := by linarith only [hm, hk]
  have hb : 0 < k ^ 2 - 1 + Real.sqrt 3 / 2 := by linarith only [hm, hk, hs]
  rw [← mul_left_inj' (show 4 * k ^ 2 ≠ 0 by positivity), zero_mul, grid_gap_scaled hk₀,
    add_eq_zero_iff_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hm) ha.le)
      (sub_nonneg.mpr hq)) (mul_nonneg (sub_nonneg.mpr hk') hb.le),
    add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr hm) ha.le) (sub_nonneg.mpr hq),
    mul_eq_zero, or_iff_left ha.ne', mul_eq_zero, or_iff_left hb.ne',
    sub_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨⟨hm', hq'⟩, he⟩
    exact ⟨hm', (sq_eq_sq₀ hq₀.le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      (by linarith only [hm', hq']), he.symm⟩
  · rintro ⟨rfl, rfl, he⟩
    exact ⟨⟨rfl, by norm_num⟩, he.symm⟩

/-- The strict comparison used before passing to the limiting grid. -/
theorem grid_gap_pos (hm : 1 / 2 ≤ m) (hq₀ : 0 < q) (hq : q ^ 2 ≤ m / 2)
    (hk : m ≤ k ^ 2) (hk' : k ^ 2 < 1 + Real.sqrt 3 / 2) :
    0 < m - k ^ 2 / 4 - q ^ 2 / (4 * k ^ 2) := by
  refine (grid_gap_nonneg hm hq hk hk'.le).lt_of_ne fun he => ?_
  exact hk'.ne ((grid_gap_eq_iff hm hq₀ hq hk hk'.le).mp he.symm).2.2

/-- Part IV, §9, (6). The lower bound on the first nonzero horizontal
frequency places the squared grid density below the smaller quadratic root. -/
theorem grid_length_bounds (hm : 1 / 2 ≤ m) (hm' : m ≤ 2 / 3) (hq : q ^ 2 ≤ m / 2)
    (hk : m ≤ k ^ 2) (hk' : k ^ 2 ≤ 4 * m) (he : u * k = q)
    (hu : m - k ^ 2 / 16 ≤ u ^ 2) :
    k ^ 2 ≤ 4 - 2 * Real.sqrt 3 ∧ 4 - 2 * Real.sqrt 3 < 0.536 ∧
      0.466 < u ^ 2 ∧ u ^ 2 ≤ 1 / 2 := by
  have hm₀ : 0 < m := by linarith only [hm]
  have hprod : u ^ 2 * k ^ 2 ≤ m / 2 := by rwa [← mul_pow, he]
  have hquad : k ^ 2 - (k ^ 2) ^ 2 / 8 ≤ 1 / 2 := by
    apply le_of_mul_le_mul_right _ hm₀
    linarith only [hprod, mul_le_mul_of_nonneg_right hu (sq_nonneg k),
      mul_le_mul_of_nonneg_right hm (sq_nonneg (k ^ 2))]
  have hroot : Real.sqrt 3 ≤ (4 - k ^ 2) / 2 := by
    rw [Real.sqrt_le_left (by linarith only [hk', hm'])]
    linarith only [hquad]
  have hs : 433 / 250 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨by linarith only [hroot], ?_, ?_, ?_⟩
  · norm_num
    linarith only [hs]
  · norm_num
    linarith only [hm, hu, hroot, hs]
  · apply le_of_mul_le_mul_right _ (hm₀.trans_le hk)
    linarith only [hprod, hk]

variable {U W Q p : ℝ}

/-- The shear lowers the squared circumradius by at least `5p(1-p)/12`.
Here `p(1-p)U ≤ Q/3` bounds the quadratic correction to the loss. -/
private theorem grid_circum_le (hU : 1 ≤ U) (hQ : 3 / 4 * U ≤ Q)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hW : W = Q + p ^ 2 * U) :
    W * (Q + (1 - p) ^ 2 * U) / (4 * Q) ≤ (U + Q) / 4 - 5 * (p * (1 - p)) / 12 := by
  have hU₀ := zero_lt_one.trans_le hU
  have hQ₀ : 0 < Q := by linarith only [hU, hQ]
  have hh : 0 ≤ p * (1 - p) := mul_nonneg hp (by linarith only [hp'])
  have hh' : p * (1 - p) ≤ 1 / 4 := by linarith only [sq_nonneg (p - 1 / 2)]
  have hcorr : p * (1 - p) * U ≤ Q / 3 := by
    linarith only [hQ, mul_le_mul_of_nonneg_right hh' hU₀.le]
  rw [div_le_iff₀ (by positivity), hW]
  linarith only [mul_le_mul_of_nonneg_left hcorr (mul_nonneg hh hU₀.le),
    mul_le_mul_of_nonneg_left hU (mul_nonneg hh hQ₀.le)]

/-- Part IV, §9. Apply this with `m ≤ k² < 0.536` from (5)–(6).
The transverse basis is ordered and reduced, with squared area `U * Q`. -/
theorem grid_transverse_bounds (hm : m < 0.536) (hU : 1 ≤ U) (hUW : U ≤ W)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hW : W = Q + p ^ 2 * U) (hD : U * Q ≤ 1)
    (hr : 1 - m ≤ W * (Q + (1 - p) ^ 2 * U) / (4 * Q)) :
    p < 0.12 ∧ W < 1.02 := by
  have hU₀ := zero_lt_one.trans_le hU
  have hQ : 3 / 4 * U ≤ Q := by
    linarith only [hW, hUW, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hp' 2) hU₀.le]
  have hU' : U ≤ 7 / 6 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [hD, mul_le_mul_of_nonneg_left hQ hU₀.le]
  -- The two factors bound U + 1/U by 7/6 + 6/7.
  have hsum : (U + Q) / 4 ≤ 253 / 500 := by
    apply le_of_mul_le_mul_left _ hU₀
    have hl : 0 ≤ U - 6 / 7 := by linarith only [hU]
    linarith only [hD, hU, mul_nonneg hl (sub_nonneg.mpr hU')]
  have hshear : p < 3 / 25 := by
    by_contra! h
    have hd : 0 ≤ 1 - p - 3 / 25 := by linarith only [hp']
    norm_num at hm
    linarith only [hm, hsum, hr.trans (grid_circum_le hU hQ hp hp' hW),
      mul_nonneg (sub_nonneg.mpr h) hd]
  have hQ' : Q ≤ 1 :=
    (le_mul_of_one_le_left (by linarith only [hU, hQ] : 0 ≤ Q) hU).trans hD
  constructor
  · norm_num
    exact hshear
  · norm_num
    linarith only [hW, hQ', hU',
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hshear.le 2) hU₀.le]

open D4GaussianOptimality
open scoped InnerProductSpace

/-- The transverse length bound in Gram coordinates, with the sign of
the second basis vector chosen to make the inner product nonnegative. -/
theorem grid_transverse_length_lt {a b : E4} (hm : m < 0.536)
    (hU : 1 ≤ ‖a‖ ^ 2) (hUW : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2)
    (hL : 0 ≤ ⟪a, b⟫_ℝ) (hred : ⟪a, b⟫_ℝ ≤ ‖a‖ ^ 2 / 2)
    (hdet : ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 ≤ 1)
    (hr : 1 - m ≤ triangleRadiusSq a b) :
    ‖b‖ ^ 2 < 1.02 := by
  have hU₀ := zero_lt_one.trans_le hU
  let p := ⟪a, b⟫_ℝ / ‖a‖ ^ 2
  let Q := ‖b‖ ^ 2 - p ^ 2 * ‖a‖ ^ 2
  have hp : 0 ≤ p := div_nonneg hL hU₀.le
  have hp' : p ≤ 1 / 2 := (div_le_iff₀ hU₀).mpr (by linarith only [hred])
  have hLp : ⟪a, b⟫_ℝ = p * ‖a‖ ^ 2 := (div_mul_cancel₀ _ hU₀.ne').symm
  have hW : ‖b‖ ^ 2 = Q + p ^ 2 * ‖a‖ ^ 2 := (sub_add_cancel _ _).symm
  have hD : ‖a‖ ^ 2 * Q ≤ 1 := by
    rw [hLp, hW] at hdet
    linarith only [hdet]
  rw [triangleRadiusSq_eq hU₀ hLp hW] at hr
  exact (grid_transverse_bounds hm hU hUW hp hp' hW hD hr).2

end Projected
