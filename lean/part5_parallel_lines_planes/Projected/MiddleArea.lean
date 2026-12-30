-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ShadowBasic
public import Projected.ReducedCover
public import Mathlib.Algebra.Order.Round

/-!
# Plane covering for squared area at least one
Version 1.00. Part V, §3. Use successive rounding or a reduced triangle,
retaining a uniform bound in the strict branch at unit area.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace

set_option autoImplicit false

variable {a b : E4} {u x : ℝ}

private theorem successive_pair_rounding (ha : a ≠ 0) (b : E4) (s t : ℝ) :
    ∃ i j : ℤ, ‖(s - i) • a + (t - j) • b‖ ^ 2 ≤
      (‖a‖ ^ 2 + ‖shadow a b‖ ^ 2) / 4 := by
  obtain ⟨m, _, hm⟩ := reduce_along ha (s • a + (t - (round t : ℝ)) • b)
  rw [shadow_add, shadow_smul, shadow_self, smul_zero, zero_add, shadow_smul,
    norm_smul, Real.norm_eq_abs, mul_pow] at hm
  refine ⟨-m, round t, ?_⟩
  rw [Int.cast_neg, sub_neg_eq_add, add_smul, add_right_comm]
  refine hm.trans ?_
  linarith only [mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round t) 2) (sq_nonneg ‖shadow a b‖)]

-- Use the strong comparison at the given first length before comparing
-- with the endpoint. This preserves strictness when u = 1.
private theorem oriented_circum_rounding (hx : 0 < ‖a‖ ^ 2) (hab : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2)
    (hL : 0 ≤ ⟪a, b⟫_ℝ) (hred : ⟪a, b⟫_ℝ ≤ ‖a‖ ^ 2 / 2)
    (hdet : ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 = u)
    (hu : 0 < u) (hux : u ≤ (‖a‖ ^ 2) ^ 2) (s t : ℝ) :
    ∃ i j : ℤ, ‖(s - i) • a + (t - j) • b‖ ^ 2 ≤
      (‖a‖ ^ 2) ^ 2 / (2 * (‖a‖ ^ 2 + Real.sqrt ((‖a‖ ^ 2) ^ 2 - u))) := by
  let p := ⟪a, b⟫_ℝ / ‖a‖ ^ 2
  let Q := ‖b‖ ^ 2 - p ^ 2 * ‖a‖ ^ 2
  have hp : 0 ≤ p := div_nonneg hL hx.le
  have hp' : p ≤ 1 / 2 := (div_le_iff₀ hx).mpr (by linarith only [hred])
  have hLp : ⟪a, b⟫_ℝ = p * ‖a‖ ^ 2 := (div_mul_cancel₀ _ hx.ne').symm
  have hW : ‖b‖ ^ 2 = Q + p ^ 2 * ‖a‖ ^ 2 := (sub_add_cancel _ _).symm
  have hQ : u = ‖a‖ ^ 2 * Q := by
    rw [← hdet, hLp, hW]
    ring
  obtain ⟨i, j, hij⟩ := exists_triangle_rounding (hdet.symm ▸ hu) s t
  refine ⟨i, j, hij.trans ?_⟩
  change triangleRadiusSq a b ≤ _
  rw [triangleRadiusSq_eq hx hLp hW]
  exact circum_le_strong hx hp hp' hQ hux hW hab

private theorem shear_pair_range (a b : E4) (m : ℤ) :
    Set.range (shift₂ ![a, b + (m : ℝ) • a]) = Set.range (shift₂ ![a, b]) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨(i + j * m, j), ?_⟩
    simp only [shift₂, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add, Int.cast_mul]
    module
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨(i - j * m, j), ?_⟩
    simp only [shift₂, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_mul]
    module

private theorem rounding_of_shear (a b : E4) (m : ℤ) (R : ℝ)
    (hc : ∀ s t : ℝ, ∃ i j : ℤ,
      ‖(s - i) • a + (t - j) • (b + (m : ℝ) • a)‖ ^ 2 ≤ R) :
    ∀ s t : ℝ, ∃ i j : ℤ, ‖(s - i) • a + (t - j) • b‖ ^ 2 ≤ R := by
  have h := rounding_of_range_eq (R := R) (shear_pair_range a b m)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h hc

private theorem middle_circum_rounding (hx : 0 < ‖a‖ ^ 2)
    (hshort : ∀ m : ℤ, ‖a‖ ^ 2 ≤ ‖b + (m : ℝ) • a‖ ^ 2)
    (harea : ‖a‖ ^ 2 * ‖shadow a b‖ ^ 2 = u)
    (hu : 0 < u) (hux : u ≤ (‖a‖ ^ 2) ^ 2) :
    ∀ s t : ℝ, ∃ i j : ℤ, ‖(s - i) • a + (t - j) • b‖ ^ 2 ≤
      (‖a‖ ^ 2) ^ 2 / (2 * (‖a‖ ^ 2 + Real.sqrt ((‖a‖ ^ 2) ^ 2 - u))) := by
  have ha : a ≠ 0 := norm_ne_zero_iff.mp (sq_pos_iff.mp hx)
  obtain ⟨m, hm, _⟩ := reduce_along ha b
  let c := b + (m : ℝ) • a
  have hac : ‖a‖ ^ 2 ≤ ‖c‖ ^ 2 := hshort m
  have hdet : ‖a‖ ^ 2 * ‖c‖ ^ 2 - ⟪a, c⟫_ℝ ^ 2 = u := by
    rw [← shadow_gram, show shadow a c = shadow a b by
      simp only [c, shadow_add, shadow_smul, shadow_self, smul_zero, add_zero]]
    exact harea
  have hred : |⟪a, c⟫_ℝ| ≤ ‖a‖ ^ 2 / 2 := by
    change |2 * ⟪a, c⟫_ℝ| ≤ ‖a‖ ^ 2 at hm
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hm
    linarith only [hm]
  refine rounding_of_shear a b m _ ?_
  intro s t
  change ∃ i j : ℤ, ‖(s - i) • a + (t - j) • c‖ ^ 2 ≤ _
  rcases le_total 0 ⟪a, c⟫_ℝ with h | h
  · exact oriented_circum_rounding hx hac h ((le_abs_self _).trans hred) hdet hu hux s t
  · obtain ⟨i, j, hij⟩ := oriented_circum_rounding (b := -c) hx (by simpa using hac)
      (by rw [inner_neg_right]; exact neg_nonneg.mpr h)
      (by rw [inner_neg_right, ← abs_of_nonpos h]; exact hred)
      (by rw [norm_neg, inner_neg_right, neg_sq]; exact hdet) hu hux s (-t)
    refine ⟨i, -j, ?_⟩
    rw [Int.cast_neg, sub_neg_eq_add]
    rw [smul_neg, ← neg_smul, neg_sub, sub_neg_eq_add, add_comm (j : ℝ)] at hij
    exact hij

/-- At unit area the endpoint comparison is strict above squared length one. -/
theorem circum_bound_lt_half (hx : 1 < x) (hl : 3 / 4 * x ^ 2 ≤ 1) :
    x ^ 2 / (2 * (x + Real.sqrt (x ^ 2 - 1))) < 1 / 2 := by
  have hx₀ := zero_lt_one.trans hx
  have hr : 0 < x ^ 2 - 1 := by nlinarith only [hx]
  have hs := Real.sqrt_pos.mpr hr
  have hs' : Real.sqrt (x ^ 2 - 1) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith only [hl])
  apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
  linarith only [hx, Real.sq_sqrt hr.le, mul_lt_mul_of_pos_left hs' hs]

/-- Part V, §3. Round in the original plane coordinates when the squared
area is at least one and no integral shear of the second vector is shorter. -/
theorem exists_middle_area_rounding (hx : 1 ≤ ‖a‖ ^ 2)
    (hy : 3 * ‖a‖ ^ 2 / 4 ≤ ‖shadow a b‖ ^ 2)
    (hshort : ∀ m : ℤ, ‖a‖ ^ 2 ≤ ‖b + (m : ℝ) • a‖ ^ 2)
    (hu : 1 ≤ ‖a‖ ^ 2 * ‖shadow a b‖ ^ 2) (s t : ℝ) :
    ∃ i j : ℤ, ‖(s - i) • a + (t - j) • b‖ ^ 2 ≤
      (1 + ‖a‖ ^ 2 * ‖shadow a b‖ ^ 2) / 4 := by
  have hx₀ := zero_lt_one.trans_le hx
  -- Since x is positive and u = xy, x ≤ √u is equivalent to x ≤ y.
  rcases le_total (‖a‖ ^ 2) (‖shadow a b‖ ^ 2) with hxy | hyx
  · have ha : a ≠ 0 := norm_ne_zero_iff.mp (sq_pos_iff.mp hx₀)
    obtain ⟨i, j, hij⟩ := successive_pair_rounding ha b s t
    refine ⟨i, j, hij.trans ?_⟩
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (hx.trans hxy))]
  · have hu₀ := zero_lt_one.trans_le hu
    have hux : ‖a‖ ^ 2 * ‖shadow a b‖ ^ 2 ≤ (‖a‖ ^ 2) ^ 2 := by
      rw [pow_two (‖a‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left hyx hx₀.le
    have hl : 3 / 4 * (‖a‖ ^ 2) ^ 2 ≤ ‖a‖ ^ 2 * ‖shadow a b‖ ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_left hy hx₀.le]
    obtain ⟨i, j, hij⟩ := middle_circum_rounding hx₀ hshort rfl hu₀ hux s t
    refine ⟨i, j, hij.trans ((circum_bound_le_sqrt hu₀ hux hl).trans ?_)⟩
    linarith only [Real.sq_sqrt hu₀.le, sq_nonneg (Real.sqrt (‖a‖ ^ 2 * ‖shadow a b‖ ^ 2) - 1)]

/-- Part V, §3 at unit area. Unless both squared orthogonal lengths are
one, a single squared radius strictly below one half works for all inputs. -/
theorem middle_area_strict_or_eq (hx : 1 ≤ ‖a‖ ^ 2)
    (hy : 3 * ‖a‖ ^ 2 / 4 ≤ ‖shadow a b‖ ^ 2)
    (hshort : ∀ m : ℤ, ‖a‖ ^ 2 ≤ ‖b + (m : ℝ) • a‖ ^ 2)
    (hu : ‖a‖ ^ 2 * ‖shadow a b‖ ^ 2 = 1) :
    (∃ R : ℝ, R < 1 / 2 ∧ ∀ s t : ℝ, ∃ i j : ℤ,
      ‖(s - i) • a + (t - j) • b‖ ^ 2 ≤ R) ∨
      (‖a‖ ^ 2 = 1 ∧ ‖shadow a b‖ ^ 2 = 1) := by
  rcases hx.eq_or_lt with he | hlt
  · right
    exact ⟨he.symm, by simpa only [← he, one_mul] using hu⟩
  · have hx₀ := zero_lt_one.trans hlt
    have hl : 3 / 4 * (‖a‖ ^ 2) ^ 2 ≤ 1 := by
      linarith only [hu, mul_le_mul_of_nonneg_left hy hx₀.le]
    exact Or.inl ⟨_, circum_bound_lt_half hlt hl,
      middle_circum_rounding hx₀ hshort hu zero_lt_one (one_le_pow₀ hx)⟩

end Projected
