-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Definitions

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem rates {C K c ε A : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hc : 0 < c) (he : 0 < ε) (ha : 0 < A) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ T : ℝ in atTop,
      let S := Real.exp (κ * T)
      let η := ε / (1 + A * S) ^ 8
      Real.exp (-c * T) ≤ (2 * K * C * (1 + η⁻¹))⁻¹ := by
  refine ⟨c / 16, by positivity, ?_⟩
  let B := 2 * K * C * (1 + (1 + A) ^ 8 * ε⁻¹)
  have hlim : Tendsto (fun T : ℝ => Real.exp (c / 2 * T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < c / 2))
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hlim.eventually (eventually_ge_atTop B)] with T hT hB
  let S := Real.exp (c / 16 * T)
  have hS : 1 ≤ S := Real.one_le_exp_iff.mpr (by positivity)
  have hSpos : 0 < S := Real.exp_pos _
  have h8 : S ^ 8 = Real.exp (c / 2 * T) := by
    unfold S
    rw [← Real.exp_natCast_mul]
    congr 1
    norm_num
    ring
  have hpow : (1 + A * S) ^ 8 ≤ (1 + A) ^ 8 * S ^ 8 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [add_mul, one_mul]
    exact add_le_add hS le_rfl
  change Real.exp (-c * T) ≤ (2 * K * C * (1 + (ε / (1 + A * S) ^ 8)⁻¹))⁻¹
  rw [neg_mul, Real.exp_neg]
  refine inv_anti₀ (by positivity) ?_
  rw [div_eq_mul_inv ε, mul_inv_rev, inv_inv]
  calc
    _ ≤ 2 * K * C * (S ^ 8 + (1 + A) ^ 8 * S ^ 8 * ε⁻¹) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (one_le_pow₀ hS)
          (mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr he.le)))
        (by positivity)
    _ = B * S ^ 8 := by
      unfold B
      ring
    _ ≤ Real.exp (c / 2 * T) * Real.exp (c / 2 * T) := by
      rw [h8]
      exact mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le
    _ = Real.exp (c * T) := by
      rw [← Real.exp_add]
      congr 1
      ring

end BallRigidity
