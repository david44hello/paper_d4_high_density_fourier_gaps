-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.EdgeTarget
public import BallRigidity.PointSum

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

private theorem budget_weaken {e B A S : ℝ} {N : ℕ} (hs : 1 ≤ S)
    (ha : 0 ≤ A) (hab : A ≤ B) :
    A * e^2 * ((N:ℝ)+1)^2 ≤ B * e^2 * S * ((N:ℝ)+1)^4 := by
  have hB := ha.trans hab
  calc
    _ ≤ B * e^2 * ((N:ℝ)+1)^4 := by gcongr <;> first | simp | norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hs)
      (by positivity)

theorem weighted_budgets {e B C K S P : ℝ} (N : ℕ)
    (hs : 10 ≤ S) (hc : 0 < C) (hk : 0 < K)
    (hb : 2*10^10*C*K ≤ B) (hb' : 10^17 ≤ B)
    (hp : P ≤ K * e^2 * ((N:ℝ)+1)^2 * S^6) :
    let b := B * e^2 * S * ((N:ℝ)+1)^4
    200000*C / S^6 * P ≤ b ∧
    20*S⁻¹*(4096000*C/S^4 * P) ≤ b ∧
    2*10^10*C/S^5 * P ≤ b ∧
    10^17 * e^2 * ((N:ℝ)+1)^2 ≤ b := by
  have hs1 : 1 ≤ S := by linarith
  have hs0 : 0 < S := by linarith
  have hB : 0 ≤ B := by linarith
  have hpow : ((N:ℝ)+1)^2 ≤ ((N:ℝ)+1)^4 :=
    pow_le_pow_right₀ (by simp) (by norm_num)
  have hmain : 2*10^10*C*K * e^2 * S * ((N:ℝ)+1)^2 ≤
      B * e^2 * S * ((N:ℝ)+1)^4 := by gcongr
  refine ⟨?_, ?_, ?_, budget_weaken hs1 (by norm_num) hb'⟩
  · calc
      _ ≤ 200000*C / S^6 * (K * e^2 * ((N:ℝ)+1)^2 * S^6) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (200000*C*K) * e^2 * ((N:ℝ)+1)^2 := by field_simp
      _ ≤ _ := budget_weaken hs1 (by positivity) (by nlinarith [mul_pos hc hk])
  · calc
      _ ≤ 20*S⁻¹*(4096000*C/S^4 * (K * e^2 * ((N:ℝ)+1)^2 * S^6)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
      _ = 81920000*C*K * e^2 * S * ((N:ℝ)+1)^2 := by field_simp; ring
      _ ≤ _ := by
        apply le_trans _ hmain
        gcongr
        norm_num
  · calc
      _ ≤ 2*10^10*C/S^5 * (K * e^2 * ((N:ℝ)+1)^2 * S^6) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 2*10^10*C*K * e^2 * S * ((N:ℝ)+1)^2 := by field_simp
      _ ≤ _ := hmain

end BallRigidity
