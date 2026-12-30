-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Grid

/-!
# A common integer shift with small cutting loss

Over one period, a displacement of `R` steps crosses exactly `R` grid boundaries
in total, counting multiplicity. Summing the coordinate bounds for each ordered
pair allows the same shift to be used in every coordinate.
-/

@[expose] public section
noncomputable section
namespace Annular.Grid

open FourierGaps MeasureTheory
open scoped Classical

/-- Split the sum up to `R + L` at each of `R` and `L`. The two end blocks of
length `R` differ by one per term. -/
private theorem sum_increments (f : ℕ → ℤ) (R L : ℕ) (hf : ∀ s, f (L + s) = f s + 1) :
    ∑ s ∈ Finset.range L, (f (R + s) - f s) = R := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_range_add_sub_sum_range,
    Nat.add_comm R L, Finset.sum_range_add]
  simp_rw [hf]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  abel

/-- Separation of two coordinates costs at least one unit of floor increase
when the smaller coordinate is advanced by `R`. -/
private theorem coordinate_bound {x y : ℝ} {R L : ℕ} (hL : 0 < L) (h : |x - y| < R) :
    (∑ s ∈ Finset.range L, if ⌊(x + s) / L⌋ ≠ ⌊(y + s) / L⌋ then (1 : ℝ) else 0) ≤ R := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [ne_comm] using this (x := y) (y := x) (by rwa [abs_sub_comm]) (le_of_not_ge hxy)
  let f (s : ℕ) := ⌊(x + s) / L⌋
  have hperiod (s : ℕ) : f (L + s) = f s + 1 := by
    dsimp [f]
    rw [Nat.cast_add, add_comm (L : ℝ), ← add_assoc, add_div,
      div_self (by positivity), Int.floor_add_one]
  calc
    _ ≤ ∑ s ∈ Finset.range L, ((f (R + s) - f s : ℤ) : ℝ) := by
      refine Finset.sum_le_sum fun s _ => ?_
      have hlo : f s ≤ ⌊(y + s) / L⌋ :=
        Int.floor_mono (div_le_div_of_nonneg_right (add_le_add_left hxy _) (by positivity))
      have hhi : ⌊(y + s) / L⌋ ≤ f (R + s) := by
        apply Int.floor_mono
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [Nat.cast_add, ← add_assoc]
        exact add_le_add_left (by linarith [(abs_lt.mp h).1]) _
      change (if f s ≠ ⌊(y + s) / L⌋ then (1 : ℝ) else 0) ≤ _
      split <;> norm_cast <;> omega
    _ = R := by rw [← Int.cast_sum, sum_increments f R L hperiod, Int.cast_natCast]

/-- A change of label requires a cut in at least one coordinate. -/
private theorem label_bound {x y : V} {R L : ℕ} (hL : 0 < L) (h : ‖x - y‖ < R) :
    (∑ s ∈ Finset.range L, if label L s x ≠ label L s y then (1 : ℝ) else 0) ≤ 4 * R := by
  calc
    _ ≤ ∑ s ∈ Finset.range L, ∑ i : Fin 4,
        if label L s x i ≠ label L s y i then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [Finset.sum_boole]
      split
      · rename_i hne
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
        exact_mod_cast Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      · positivity
    _ ≤ ∑ _ : Fin 4, (R : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => coordinate_bound (x := x i) (y := y i) hL ?_
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - y) i).trans_lt h
    _ = _ := by simp

/-- Sum first over shifts for each ordered pair of sites. The normalization
is common to all shifts, including when the window is empty. -/
private theorem sum_loss_le (X : Config) (r : ℝ) (R L : ℕ) (hL : 0 < L) :
    ∑ s ∈ Finset.range L, loss X r R L s ≤
      (4 * R : ℝ) * (framePairs X r).real (Metric.ball 0 R) := by
  rw [measureReal_def, framePairs_apply, ENNReal.toReal_ofReal (by positivity)]
  unfold loss
  rw [← Finset.mul_sum, mul_left_comm (4 * (R : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_boole, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Metric.mem_ball, dist_zero_right]
  by_cases h : ‖X.pos j - X.pos i‖ < R
  · simpa only [h, true_and, ite_true, mul_one] using label_bound hL h
  · simp [h]

/-- Some common shift cuts no more short pairs than the bound on the average. -/
theorem shift_bound : ShiftBound := by
  intro X r R L hR hRL
  have hL := hR.trans_le hRL
  simp only [← Finset.mem_range]
  refine Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.mpr hL⟩ ?_
  refine (sum_loss_le X r R L hL).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    mul_div_cancel₀ _ (by positivity)]

end Annular.Grid
