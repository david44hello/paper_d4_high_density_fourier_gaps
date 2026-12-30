-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PacketData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem spectral_powers {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P R : ℝ}, 1 ≤ P → P^64 ≤ R →
    (P*R)^4 * ((a/P)^280 + 1/(b*R)^12) ≤ C * spectralError P R ∧
    R * ((P*R)^4 * (1/(b*R)^12)) ≤ C * spectralError P R := by
  have ha280 : 0 ≤ a^280 := pow_nonneg ha 280
  have hb12 : 0 < 1 / b^12 := one_div_pos.mpr (pow_pos hb 12)
  refine ⟨a^280 + 1 / b^12, add_pos_of_nonneg_of_pos ha280 hb12, ?_⟩
  intro P R hP hR
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hR1 : 1 ≤ R := (one_le_pow₀ hP).trans hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hpow : P^274 ≤ R^11 := by
    calc
      P^274 ≤ P^(64 * 11 : ℕ) := pow_le_pow_right₀ hP (by decide)
      _ = (P^64)^11 := pow_mul P 64 11
      _ ≤ R^11 := pow_le_pow_left₀ (pow_nonneg hP0.le 64) hR 11
  have hbound (x d : ℝ) (hx : 0 ≤ x) (hd : P^274 ≤ d) :
      (P*R)^4 * (x/d) ≤ x * spectralError P R := by
    have hd0 : 0 < d := (pow_pos hP0 274).trans_le hd
    rw [spectralError, ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff₀ hd0 (pow_pos hP0 270), mul_pow]
    calc
      _ = x * R^4 * (P^4 * P^270) := by ring
      _ ≤ x * R^4 * d := by
        rw [← pow_add]
        exact mul_le_mul_of_nonneg_left hd (mul_nonneg hx (pow_nonneg hR0.le 4))
  have htail : R * ((P*R)^4 * (1/(b*R)^12)) ≤
      (1 / b^12) * spectralError P R := by
    rw [mul_left_comm R, mul_pow b R 12, ← div_div,
      show R^12 = R^11 * R from pow_succ R 11,
      ← div_div, mul_comm R, div_mul_cancel₀ _ hR0.ne']
    exact hbound _ _ hb12.le hpow
  constructor
  · rw [mul_add, add_mul, div_pow]
    refine add_le_add
      (hbound (a^280) (P^280) ha280 (pow_le_pow_right₀ hP (by decide))) ?_
    refine le_trans ?_ htail
    exact le_mul_of_one_le_left (by positivity) hR1
  · refine htail.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha280) ?_)
    exact div_nonneg (pow_nonneg hR0.le 4) (pow_nonneg hP0.le 270)

end BallRigidity

end

end
