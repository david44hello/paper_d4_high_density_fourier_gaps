-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.ArcPair
public import Projected.Box
public import Mathlib.Algebra.Order.Round

/-!
# Frequencies along one row
Version 1.00. Part III, §6. The closed interval includes the endpoint
needed for the independent row steps in §7.
-/

@[expose] public section
namespace Projected

set_option autoImplicit false

open FourierGaps FourierGaps.Line

variable {q b ySq : ℝ} {A : SeqC}

-- The maximum of x/4 + 1/(4x) on [(24/25)², 1] is at the left endpoint.
private theorem row_endpoint_le (hq : 24 / 25 ≤ q) (hqb : q ≤ b) (hb : b ≤ 1) :
    1 / (4 * b ^ 2) + q ^ 2 / 4 ≤ 1 / (4 * (24 / 25) ^ 2) + (24 / 25) ^ 2 / 4 := by
  have hq₀ : 0 < q := by linarith only [hq]
  have hlo := pow_le_pow_left₀ (by norm_num) hq 2
  have hhi : q ^ 2 ≤ (25 / 24) ^ 2 :=
    pow_le_pow_left₀ hq₀.le (by linarith only [hqb, hb]) 2
  have hinv : 1 / (4 * b ^ 2) ≤ 1 / (4 * q ^ 2) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₀.le hqb 2) (by norm_num))
  refine (add_le_add hinv le_rfl).trans ?_
  rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  -- Clearing the denominator gives (q² - (24/25)²) ((25/24)² - q²) ≥ 0.
  norm_num at hlo hhi ⊢
  linarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

theorem row_min_sq_gt (hq : 24 / 25 ≤ q) (hqb : q ≤ b) (hb : b ≤ 1) :
    0.498 < 1 - q ^ 2 / 4 - 1 / (4 * b ^ 2) := by
  have he := row_endpoint_le hq hqb hb
  norm_num at he ⊢
  linarith only [he]

theorem row_covol_le (hq : 24 / 25 ≤ q) (hb : b ≤ 1) :
    b / (2 * q) ≤ 25 / 48 := by
  rw [div_le_iff₀ (show 0 < 2 * q by linarith only [hq])]
  linarith only [hq, hb]

theorem row_basis_bound : (25 / 48 : ℝ) ^ 2 / 0.498 + 0.498 / 4 < 0.670 := by
  norm_num

theorem row_quarter_lt (hq : 24 / 25 ≤ q) (hqb : q ≤ b) (hb : b ≤ 1) :
    1 / (4 * b ^ 2) + q ^ 2 / 16 < 0.329 := by
  have he := row_endpoint_le hq hqb hb
  have hlo := pow_le_pow_left₀ (by norm_num) hq 2
  norm_num at he hlo ⊢
  linarith only [he, hlo]

/-- A label occurring on the row has a spectral frequency. Use its nearest
integer translate to bound the squared label length from below. -/
theorem row_label_lower (hne : ∃ m, A m ≠ 0)
    (hgap : ∀ t, Wave A t → ∀ n : ℤ, 1 ≤ ySq + q ^ 2 * (t - n) ^ 2 + 1 / (4 * b ^ 2)) :
    1 - q ^ 2 / 4 - 1 / (4 * b ^ 2) ≤ ySq := by
  obtain ⟨m, hm⟩ := hne
  by_contra h
  apply hm
  refine absent_zero ?_ m
  intro t ht
  have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round t) 2
  rw [sq_abs] at hs
  linarith only [h, hgap t ht (round t), mul_le_mul_of_nonneg_left hs (sq_nonneg q)]

/-- Both squared lengths of an ordered reduced basis satisfy the row cutoff. -/
theorem row_basis_lengths_lt {u w d : ℝ} (hq : 24 / 25 ≤ q) (hqb : q ≤ b) (hb : b ≤ 1)
    (hmin : 1 - q ^ 2 / 4 - 1 / (4 * b ^ 2) ≤ u) (horder : u ≤ w)
    (hred : |d| ≤ u / 2) (hdet : u * w - d ^ 2 = (b / (2 * q)) ^ 2) :
    u < 0.670 ∧ w < 0.670 := by
  have hq₀ : 0 < q := by linarith only [hq]
  have hb₀ := hq₀.trans_le hqb
  have hu := (row_min_sq_gt hq hqb hb).le.trans hmin
  have hw := Box.reduced_upper (by norm_num) hu horder hred hdet
  have hsq := pow_le_pow_left₀ (by positivity) (row_covol_le hq hb) 2
  have hw' : w < 0.670 := calc
    w ≤ (b / (2 * q)) ^ 2 / 0.498 + 0.498 / 4 := hw
    _ ≤ (25 / 48) ^ 2 / 0.498 + 0.498 / 4 :=
      add_le_add (div_le_div_of_nonneg_right hsq (by norm_num)) le_rfl
    _ < 0.670 := row_basis_bound
  exact ⟨horder.trans_lt hw', hw'⟩

/-- The row gap excludes the closed quarter-neighborhood of each integer.
The two integers bracketing a frequency then give the open middle half. -/
theorem MiddleArc.of_row_gap (hq : 24 / 25 ≤ q) (hqb : q ≤ b) (hb : b ≤ 1)
    (hy : ySq ≤ 0.670) (hA : ∃ C : ℝ, ∀ m, ‖A m‖ ≤ C)
    (hgap : ∀ t, Wave A t → ∀ n : ℤ, 1 ≤ ySq + q ^ 2 * (t - n) ^ 2 + 1 / (4 * b ^ 2)) :
    MiddleArc A := by
  refine ⟨hA, ?_⟩
  intro t ht
  have hcut : ySq + (1 / (4 * b ^ 2) + q ^ 2 / 16) < 1 :=
    (add_lt_add_of_le_of_lt hy (row_quarter_lt hq hqb hb)).trans (by norm_num)
  have hdist (n : ℤ) : 1 / 4 < |t - (n : ℝ)| := by
    by_contra! hn
    have hs := pow_le_pow_left₀ (abs_nonneg _) hn 2
    rw [sq_abs] at hs
    linarith only [hcut, hgap t ht n, mul_le_mul_of_nonneg_left hs (sq_nonneg q)]
  refine ⟨⌊t⌋, ?_, ?_⟩
  · simpa only [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))] using hdist ⌊t⌋
  · have hu := hdist (⌊t⌋ + 1)
    rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one t))] at hu
    linarith only [hu]

end Projected
