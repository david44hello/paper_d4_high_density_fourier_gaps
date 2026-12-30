-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Foundation

@[expose] public section

noncomputable section

namespace Projected.Covering

set_option autoImplicit false

/-- An algebraic bound when two of the three factors lie on the same
side of one and the remaining factor lies in `[3/4, 4/3]`. -/
private theorem sum_le_of_pair {a b c : ℝ}
    (hlo : 3 / 4 ≤ a) (hhi : a ≤ 4 / 3)
    (hpair : 0 ≤ (b - 1) * (c - 1))
    (hprod : a * b * c ≤ 1) :
    a + b + c ≤ 37 / 12 := by
  have ha : 0 < a := by linarith only [hlo]
  have hinterval : 0 ≤ (a - 3 / 4) * (4 / 3 - a) :=
    mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  have hcert : 0 ≤ a * (37 / 12 - (a + b + c)) := by
    calc
      0 ≤ (1 - a * b * c) + (a - 3 / 4) * (4 / 3 - a) +
          a * ((b - 1) * (c - 1)) :=
        add_nonneg (add_nonneg (sub_nonneg.mpr hprod) hinterval)
          (mul_nonneg ha.le hpair)
      _ = a * (37 / 12 - (a + b + c)) := by ring
  by_contra! h
  exact (not_lt_of_ge hcert) (mul_neg_of_pos_of_neg ha (sub_neg.mpr h))

/-- The sum of the squared successive projected lengths in Part I,
Section 1, bounded using only the lift and product inequalities. -/
theorem projected_sum_le {x y z : ℝ}
    (hx : 1 ≤ x) (hy : 3 * x / 4 ≤ y) (hz : 3 * y / 4 ≤ z)
    (hxyz : x * y * z ≤ 1) :
    x + y + z ≤ 37 / 12 := by
  rcases le_total y 1 with hy₁ | hy₁
  · rcases le_total z 1 with hz₁ | hz₁
    · -- Both y and z are at most one.
      apply sum_le_of_pair
      · linarith only [hx]
      · linarith only [hy, hy₁]
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr hy₁) (sub_nonpos.mpr hz₁)
      · exact hxyz
    · -- Both x and z are at least one.
      rw [add_comm x y]
      apply sum_le_of_pair
      · linarith only [hx, hy]
      · linarith only [hy₁]
      · exact mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz₁)
      · rw [mul_comm y x]
        exact hxyz
  · -- Both x and y are at least one, so the product bounds z.
    have hzlo : 3 / 4 ≤ z := by linarith only [hy₁, hz]
    have hxy : 1 ≤ x * y := by
      calc
        1 ≤ y := hy₁
        _ = 1 * y := (one_mul y).symm
        _ ≤ x * y := mul_le_mul_of_nonneg_right hx (by linarith only [hy₁])
    have hz₁ : z ≤ 1 := by
      calc
        z = 1 * z := (one_mul z).symm
        _ ≤ x * y * z :=
          mul_le_mul_of_nonneg_right hxy (by linarith only [hzlo])
        _ ≤ 1 := hxyz
    rw [add_comm (x + y) z, ← add_assoc]
    apply sum_le_of_pair
    · exact hzlo
    · linarith only [hz₁]
    · exact mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy₁)
    · rw [mul_assoc, mul_comm z (x * y)]
      exact hxyz

/-- The squared covering bound obtained by successive rounding. -/
theorem projected_rounding_le {x y z : ℝ}
    (hx : 1 ≤ x) (hy : 3 * x / 4 ≤ y) (hz : 3 * y / 4 ≤ z)
    (hxyz : x * y * z ≤ 1) :
    (x + y + z) / 4 ≤ 37 / 48 := by
  linarith only [projected_sum_le hx hy hz hxyz]

/-- The squared covolume lower bound controls the line density. -/
theorem line_density_sq_le {δ : ℝ} (hδ : 1 / 2 ≤ δ ^ 2) :
    (1 / (2 * δ)) ^ 2 ≤ 1 / 2 := by
  have hden : 2 ≤ (2 * δ) ^ 2 := by
    calc
      (2 : ℝ) = 4 * (1 / 2) := by norm_num
      _ ≤ 4 * δ ^ 2 := mul_le_mul_of_nonneg_left hδ (by norm_num)
      _ = (2 * δ) ^ 2 := by ring
  have hpos : 0 < (2 * δ) ^ 2 := by linarith only [hden]
  rw [div_pow, one_pow]
  apply (div_le_iff₀ hpos).mpr
  linarith only [hden]

/-- The gap left by the covering estimate strictly exceeds half the
line density whenever its square is at most one half. -/
theorem half_density_lt_gap {q : ℝ} (hq : q ^ 2 ≤ 1 / 2) :
    q / 2 < Real.sqrt (11 / 48) := by
  have hh : Real.sqrt (11 / 48) ^ 2 = (11 : ℝ) / 48 :=
    Real.sq_sqrt (by norm_num)
  by_contra! h
  have hcomp := mul_self_le_mul_self (Real.sqrt_nonneg _) h
  nlinarith only [hq, hh, hcomp]

/-- Part I, Section 2, with `q = 1/(2δ)` and `h = √(11/48)`. -/
theorem line_gap {δ : ℝ} (hδ : 1 / 2 ≤ δ ^ 2) :
    (1 / (2 * δ)) / 2 < Real.sqrt (11 / 48) :=
  half_density_lt_gap (line_density_sq_le hδ)

end Projected.Covering

end
