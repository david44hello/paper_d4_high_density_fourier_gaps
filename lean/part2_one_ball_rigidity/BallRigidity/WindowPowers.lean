-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SampleWindow

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem window_powers (k : ℕ) :
    spatial k * ((((15*k:ℕ):ℝ)+1) * ((tolerance k)^2 + ((2:ℝ)^(15*k)/spatial k)^8) +
      ratio (13*k) (15*k) * tolerance k) ≤ 40 * (2:ℝ)^(11*k) ∧
    (spatial k)^2 * strainScale (spatial k) (tolerance k) ((2:ℝ)^(13*k)) ≤
      3 * (2:ℝ)^(11*k) := by
  have hk : (k : ℝ) ≤ (2 : ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      have hn : 1 ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
      linarith only [ih, hn]
  have hp : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
  have hpow (n : ℕ) : (2 : ℝ)^(n*k) = ((2 : ℝ)^k)^n := by
    rw [Nat.mul_comm n k, pow_mul]
  simp only [spatial, tolerance, ratio, strainScale, hpow, Nat.cast_mul, Nat.cast_ofNat]
  generalize (2 : ℝ)^k = p at hk hp ⊢
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmono (n : ℕ) (hn : n ≤ 11) : p^n ≤ p^11 :=
    pow_le_pow_right₀ hp hn
  constructor
  · have hcount : 15 * (k : ℝ) + 1 ≤ 16 * p := by
      linarith only [hk, hp]
    calc
      _ = (15 * (k : ℝ) + 1) * (2 * p^8) + p^10 := by
        field_simp [hp0.ne'] <;> ring
      _ ≤ 16 * p * (2 * p^8) + p^10 :=
        add_le_add (mul_le_mul_of_nonneg_right hcount (by positivity)) le_rfl
      _ = 32 * p^9 + p^10 := by ring
      _ ≤ 40 * p^11 := by
        linarith only [hmono 9 (by norm_num), hmono 10 (by norm_num),
          show 0 ≤ p^11 by positivity]
  · calc
      _ = p^6 + p^11 + p^8 := by
        field_simp [hp0.ne'] <;> ring
      _ ≤ 3 * p^11 := by
        linarith only [hmono 6 (by norm_num), hmono 8 (by norm_num)]

end BallRigidity

end

end
