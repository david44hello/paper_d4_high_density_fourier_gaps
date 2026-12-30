-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Squared circumradius of a reduced triangle
Version 1.00. Scalar bounds for Part II §2 and Part V §3, with D the squared area
of the fundamental parallelogram and U the squared length of the shortest vector.
-/

@[expose] public section
namespace Projected

variable {U V Q p D W : ℝ}

private theorem circum_q_lower (hU : 0 < U) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hW : W = Q + p ^ 2 * U) (hUW : U ≤ W) : 3 / 4 * U ≤ Q := by
  linarith only [hW, hUW, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hp' 2) hU.le]

/-- At fixed U and D the largest squared circumradius occurs at W = U.
The shear pU is then exactly the square root of U² − D. -/
theorem circum_le_strong (hU : 0 < U) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hD : D = U * Q) (hDU : D ≤ U ^ 2) (hW : W = Q + p ^ 2 * U) (hUW : U ≤ W) :
    W * (Q + (1 - p) ^ 2 * U) / (4 * Q) ≤
      U ^ 2 / (2 * (U + Real.sqrt (U ^ 2 - D))) := by
  have hQ : 0 < Q := lt_of_lt_of_le (by positivity) (circum_q_lower hU hp hp' hW hUW)
  let r := Real.sqrt (U ^ 2 - D)
  have hr : r ^ 2 = U ^ 2 - D := Real.sq_sqrt (sub_nonneg.mpr hDU)
  have hpU : p * U ≤ U / 2 := by linarith only [mul_le_mul_of_nonneg_right hp' hU.le]
  have hrp : r ≤ p * U := by
    apply (Real.sqrt_le_left (mul_nonneg hp hU.le)).2
    rw [hW] at hUW
    linarith only [hD, mul_le_mul_of_nonneg_left hUW hU.le]
  -- The numerator is D + (W - pU)². The difference (U - r) - (W - pU),
  -- multiplied by U, factors as (pU - r)(U - pU - r).
  have ht : W - p * U ≤ U - r := by
    apply le_of_mul_le_mul_right _ hU
    rw [hW]
    have hrem : 0 ≤ U - p * U - r := by linarith only [hrp, hpU]
    linarith only [hr, hD, mul_nonneg (sub_nonneg.mpr hrp) hrem]
  have hnum : W * (Q + (1 - p) ^ 2 * U) ≤ 2 * U * (U - r) := by
    have ht₀ : 0 ≤ W - p * U := by linarith only [hU, hUW, hpU]
    rw [show W * (Q + (1 - p) ^ 2 * U) = D + (W - p * U) ^ 2 by
      rw [hW, hD]
      ring]
    linarith only [hr, pow_le_pow_left₀ ht₀ ht 2]
  have hprod : (U - r) * (U + r) = U * Q := by linarith only [hr, hD]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  linarith only [mul_le_mul_of_nonneg_right hnum (show 0 ≤ U + r by positivity),
    congrArg (fun x : ℝ => U * x) hprod]

/-- At fixed D the bound is nonincreasing in the squared length U on the reduced interval. -/
theorem circum_bound_antitone (hV : 0 < V) (hVU : V ≤ U) (hD : D ≤ V ^ 2)
    (hl : 3 / 4 * U ^ 2 ≤ D) :
    U ^ 2 / (2 * (U + Real.sqrt (U ^ 2 - D))) ≤
      V ^ 2 / (2 * (V + Real.sqrt (V ^ 2 - D))) := by
  have hU := hV.trans_le hVU
  have hsq := pow_le_pow_left₀ hV.le hVU 2
  let r := Real.sqrt (U ^ 2 - D)
  let s := Real.sqrt (V ^ 2 - D)
  have hr : r ≤ U / 2 := (Real.sqrt_le_left (by positivity)).2 (by linarith only [hl])
  have hs : s ≤ V / 2 := (Real.sqrt_le_left (by positivity)).2 (by linarith only [hl, hsq])
  have hsr : s ≤ r := Real.sqrt_le_sqrt (sub_le_sub_right hsq D)
  -- Use (r - s)(r + s) = (U - V)(U + V) without dividing by r + s.
  have hdiff : 2 * (U - V) ≤ r - s := by
    apply le_of_mul_le_mul_right _ (show 0 < U + V by positivity)
    have hsum : 2 * (r + s) ≤ U + V := by linarith only [hr, hs]
    linarith only [Real.sq_sqrt (sub_nonneg.mpr (hD.trans hsq)),
      Real.sq_sqrt (sub_nonneg.mpr hD), mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hsr)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  linarith only [mul_le_mul_of_nonneg_left hdiff (sq_nonneg U),
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hsq), mul_nonneg hU.le (sq_nonneg (U - V))]

/-- Part II, (1). Compare the reduced triangle with the endpoint U = 1. -/
theorem circum_le (hU : 1 ≤ U) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hD : D = U * Q) (hD₁ : D ≤ 1) (hW : W = Q + p ^ 2 * U) (hUW : U ≤ W) :
    W * (Q + (1 - p) ^ 2 * U) / (4 * Q) ≤ 1 / (2 * (1 + Real.sqrt (1 - D))) := by
  have hU₀ := zero_lt_one.trans_le hU
  have hl : 3 / 4 * U ^ 2 ≤ D := by
    linarith only [hD, mul_le_mul_of_nonneg_left (circum_q_lower hU₀ hp hp' hW hUW) hU₀.le]
  have hDU := hD₁.trans (one_le_pow₀ hU (n := 2))
  refine (circum_le_strong hU₀ hp hp' hD hDU hW hUW).trans ?_
  simpa only [one_pow] using circum_bound_antitone zero_lt_one hU (by simpa using hD₁) hl

/-- Part V §3. At the lower endpoint U = √D the bound is √D / 2. -/
theorem circum_bound_le_sqrt (hD : 0 < D) (hDU : D ≤ U ^ 2) (hl : 3 / 4 * U ^ 2 ≤ D) :
    U ^ 2 / (2 * (U + Real.sqrt (U ^ 2 - D))) ≤ Real.sqrt D / 2 := by
  rcases le_or_gt U 0 with hU | hU
  · have hr : Real.sqrt (U ^ 2 - D) ≤ -U :=
      (Real.sqrt_le_left (neg_nonneg.mpr hU)).2 (by linarith only [hD])
    exact (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [hr])).trans
      (by positivity)
  have hs := Real.sqrt_pos.mpr hD
  have he := Real.sq_sqrt hD.le
  refine (circum_bound_antitone hs ((Real.sqrt_le_left hU.le).2 hDU) he.ge hl).trans ?_
  rw [he, sub_self, Real.sqrt_zero, add_zero]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  linarith only [he]

end Projected
