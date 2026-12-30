-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.ArcPair
public import FourierGaps.WaveMode

/-!
# Normal frequencies of the first two harmonics
Version 1.00. Part V, §2. The first gap confines the spectrum to the middle
arc, so squaring the character doubles its frequency.
-/

@[expose] public section
namespace Projected

set_option autoImplicit false

open FourierGaps FourierGaps.Line

/-- The first frequency lies between `a` and `H - a` in height units.
Its double is therefore within `H - 2 * a` of the layer at height `H`. -/
theorem harmonic_arc {A : ℤ → ℂ} {H a E : ℝ}
    (hA : ∀ n, ‖A n‖ = 1) (hH : 0 < H) (ha : H / 4 < a)
    (h₁ : ∀ t, Wave A t → ∀ j : ℤ, a ^ 2 ≤ (t - j) ^ 2 * H ^ 2)
    (h₂ : ∀ t, Wave (fun n => A n ^ 2) t → ∀ j : ℤ, E ≤ (t - j) ^ 2 * H ^ 2) :
    2 * a ≤ H ∧ E ≤ (H - 2 * a) ^ 2 := by
  have hdist (t : ℝ) (hw : Wave A t) (j : ℤ) : a ≤ |t - j| * H := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_abs]
    exact h₁ t hw j
  have hm : MiddleArc A := by
    refine ⟨⟨1, fun n => (hA n).le⟩, ?_⟩
    intro t hw
    have hfar (j : ℤ) : 1 / 4 < |t - j| := by
      apply lt_of_mul_lt_mul_right _ hH.le
      linarith only [ha, hdist t hw j]
    have hl := hfar ⌊t⌋
    have hu := hfar (⌊t⌋ + 1)
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))] at hl
    rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one t))] at hu
    exact ⟨⌊t⌋, hl, by linarith only [hu]⟩
  obtain ⟨s, hs, he⟩ := hm.character hA
  have h0 : A 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hA]; exact one_ne_zero)
  have hw : Wave A s := wave_mode h0 he
  have hw₂ : Wave (fun n => A n ^ 2) (2 * s) := by
    refine wave_mode (pow_ne_zero 2 h0) ?_
    intro n
    rw [he n, mul_pow, two_mul s, freq_add, pow_two (freq s _)]
  have hl := hdist s hw 0
  have hu := hdist s hw 1
  rw [Int.cast_zero, sub_zero, abs_of_pos (show 0 < s by linarith only [hs.1])] at hl
  rw [Int.cast_one, abs_of_neg (show s - 1 < 0 by linarith only [hs.2])] at hu
  refine ⟨by linarith only [hl, hu], (h₂ (2 * s) hw₂ 1).trans ?_⟩
  rw [Int.cast_one, ← mul_pow]
  exact sq_le_sq' (by linarith only [hl]) (by linarith only [hu])

end Projected
