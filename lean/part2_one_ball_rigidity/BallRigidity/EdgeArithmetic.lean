-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Telescoping

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem edge_arithmetic {e a K B C L H : ℝ} {N J : ℕ}
    (he : 0 < e) (ha : 0 < a) (hK : 0 < K) (hB : 0 < B) (hC : 0 < C)
    (hL : 0 < L) (hH : 0 < H) (hj : J ≤ 2*N)
    (hsq : ((2:ℝ)^N)⁻¹ ^ 2 ≤ e)
    (hr : ratio N J ≤ (1000/a)*e*(2:ℝ)^N) :
    let S := (2:ℝ)^N
    B * (C * ratio N J) * e * ((N:ℝ)+1) +
      (J:ℝ) * (K * e^2 * ((N:ℝ)+1)^2 * S) +
      L * H * e * ((N:ℝ)+1) / S ≤
      (B*C*(1000/a)+2*K+L*H) * e^2 * S * ((N:ℝ)+1)^4 := by
  intro S
  let T := (N:ℝ) + 1
  have hS : 0 < S := by
    unfold S
    positivity
  have hT : 1 ≤ T := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hT4 : T ≤ T^4 := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ hT (by norm_num : (1 : ℕ) ≤ 4))
  have hT34 : T^3 ≤ T^4 := pow_le_pow_right₀ hT (by norm_num)
  have hJ : (J:ℝ) ≤ 2 * T := by
    have hcast : (J:ℝ) ≤ 2 * (N:ℝ) := by exact_mod_cast hj
    unfold T
    linarith only [hcast]
  have hinv : 1 / S ≤ e * S := by
    calc
      1 / S = S⁻¹ ^ 2 * S := by
        rw [one_div, sq, mul_assoc, inv_mul_cancel₀ hS.ne', mul_one]
      _ ≤ e * S := mul_le_mul_of_nonneg_right hsq hS.le
  have h₁ : B * (C * ratio N J) * e * T ≤
      B*C*(1000/a) * e^2 * S * T^4 := by
    calc
      B * (C * ratio N J) * e * T = (B*C*e*T) * ratio N J := by ring
      _ ≤ (B*C*e*T) * ((1000/a)*e*S) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = B*C*(1000/a) * e^2 * S * T := by ring
      _ ≤ B*C*(1000/a) * e^2 * S * T^4 :=
        mul_le_mul_of_nonneg_left hT4 (by positivity)
  have h₂ : (J:ℝ) * (K * e^2 * T^2 * S) ≤
      2*K * e^2 * S * T^4 := by
    calc
      (J:ℝ) * (K * e^2 * T^2 * S) ≤
          (2*T) * (K * e^2 * T^2 * S) :=
        mul_le_mul_of_nonneg_right hJ (by positivity)
      _ = 2*K * e^2 * S * T^3 := by ring
      _ ≤ 2*K * e^2 * S * T^4 :=
        mul_le_mul_of_nonneg_left hT34 (by positivity)
  have h₃ : L * H * e * T / S ≤ L*H * e^2 * S * T^4 := by
    calc
      L * H * e * T / S = L * H * e * T * (1 / S) := by
        rw [one_div, div_eq_mul_inv]
      _ ≤ L * H * e * T * (e * S) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = L*H * e^2 * S * T := by ring
      _ ≤ L*H * e^2 * S * T^4 :=
        mul_le_mul_of_nonneg_left hT4 (by positivity)
  simpa only [T, add_mul] using add_le_add (add_le_add h₁ h₂) h₃

end BallRigidity

end

end
