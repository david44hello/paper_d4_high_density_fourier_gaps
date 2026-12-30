-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SignalData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

namespace Frame

variable {n : E4} (V : Frame n) (T : TimeProfile) (Q : Screen)

theorem young_loss {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P r q w : ℝ}, 1 ≤ P → 1 ≤ r → 0 ≤ q → 0 ≤ w → w ≤ 1 →
      b * P⁻¹ * (1/r^301) * q^299 * w ≤ (a/2) * (1/r^302) * q^300 + C/P^280 * w := by
  let H : ℝ := 2 * b / a
  have hH : 0 < H := div_pos (mul_pos zero_lt_two hb) ha
  have hcancel : (a/2) * H = b := by
    dsimp only [H]
    rw [← mul_div_assoc, ← mul_assoc,
      div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      mul_comm a b, mul_div_cancel_right₀ _ ha.ne']
  have hC : 0 < b * H^299 := mul_pos hb (pow_pos hH 299)
  refine ⟨b * H^299, hC, ?_⟩
  intro P r q w hP hr hq hw hw1
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  by_cases h : H * r / P ≤ q
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hrstep : 1 / r^302 * r = 1 / r^301 := by
      rw [show r^302 = r^301 * r from pow_succ r 301,
        ← div_div, div_mul_cancel₀ _ hr0.ne']
    calc
      _ ≤ b * P⁻¹ * (1/r^301) * q^299 :=
        mul_le_of_le_one_right (by positivity) hw1
      _ = ((a/2) * H) * P⁻¹ * (1/r^302 * r) * q^299 := by
        rw [hcancel, hrstep]
      _ = (a/2) * (1/r^302) * q^299 * (H * r / P) := by
        simp only [div_eq_mul_inv]
        ac_rfl
      _ ≤ (a/2) * (1/r^302) * q^299 * q :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = (a/2) * (1/r^302) * q^300 := by
        rw [mul_assoc _ (q^299) q, ← pow_succ]
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine mul_le_mul_of_nonneg_right ?_ hw
    have hqpow : q^299 ≤ H^299 * r^299 / P^299 := by
      simpa only [div_pow, mul_pow] using
        pow_le_pow_left₀ hq (le_of_not_ge h) 299
    have hrpow : 1 / r^301 * r^299 ≤ 1 := by
      calc
        _ ≤ 1 / r^301 * r^301 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) (by positivity)
        _ = 1 := div_mul_cancel₀ _ (pow_pos hr0 301).ne'
    calc
      _ ≤ b * P⁻¹ * (1/r^301) * (H^299 * r^299 / P^299) :=
        mul_le_mul_of_nonneg_left hqpow (by positivity)
      _ = b * H^299 / P^299 * P⁻¹ * (1/r^301 * r^299) := by
        simp only [div_eq_mul_inv]
        ac_rfl
      _ ≤ b * H^299 / P^299 * P⁻¹ :=
        mul_le_of_le_one_right (by positivity) hrpow
      _ ≤ b * H^299 / P^299 :=
        mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hP)
      _ ≤ b * H^299 / P^280 :=
        div_le_div_of_nonneg_left hC.le (pow_pos hP0 280)
          (pow_le_pow_right₀ hP (by decide))

end Frame

end BallRigidity

end

end
