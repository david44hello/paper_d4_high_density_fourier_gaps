-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Telescoping

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem stop_scale {a e : ℝ} {N : ℕ} (ha : 0 < a) (ha' : a ≤ 1/10)
    (he : 0 < e) (hsmall : e * (2:ℝ)^N ≤ a/1000) (hsq : ((2:ℝ)^N)⁻¹ ^ 2 ≤ e) :
    ∃ J : ℕ, N ≤ J ∧ J ≤ 2*N ∧ e * (2:ℝ)^J < a/300 ∧
      a/1000 ≤ e * (2:ℝ)^J := by
  have htop : N ≤ 2*N ∧ a/1000 ≤ e * (2:ℝ)^(2*N) := by
    refine ⟨by omega, ?_⟩
    rw [Nat.mul_comm 2 N, pow_mul]
    rw [inv_pow, ← one_div, div_le_iff₀ (by positivity)] at hsq
    exact (show a/1000 ≤ 1 by linarith only [ha']).trans hsq
  have hex : ∃ j : ℕ, N ≤ j ∧ a/1000 ≤ e * (2:ℝ)^j := ⟨2*N, htop⟩
  let J := Nat.find hex
  have hJ : N ≤ J ∧ a/1000 ≤ e * (2:ℝ)^J := Nat.find_spec hex
  refine ⟨J, hJ.1, Nat.find_min' hex htop, ?_, hJ.2⟩
  rcases hJ.1.eq_or_lt with h | h
  · rw [← h]
    linarith only [hsmall, show 0 < e * (2:ℝ)^N by positivity]
  · have hprev : e * (2:ℝ)^(J-1) < a/1000 := by
      apply lt_of_not_ge
      intro hle
      exact Nat.find_min hex (show J - 1 < J by omega) ⟨by omega, hle⟩
    have hstep : (2:ℝ)^J = (2:ℝ)^(J-1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ J by omega)]
    rw [hstep]
    linarith only [ha, hprev]

theorem ratio_stop {a e : ℝ} {N J : ℕ} (ha : 0 < a) (hNJ : N ≤ J)
    (hlo : a/1000 ≤ e * (2:ℝ)^J) :
    0 < ratio N J ∧ ratio N J ≤ 1 ∧ ratio N J ≤ (1000/a)*e*(2:ℝ)^N := by
  refine ⟨ratio_pos N J, ?_, ?_⟩
  · rw [ratio, div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hNJ
  · rw [ratio, div_le_iff₀ (by positivity), mul_right_comm]
    apply le_mul_of_one_le_left (by positivity)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [hlo]

theorem bandFactor_bound (N j : ℕ) :
    0 < bandFactor N j ∧ bandFactor N j ≤ 1 ∧ (2:ℝ)^j * bandFactor N j ≤ (2:ℝ)^N := by
  unfold bandFactor
  refine ⟨lt_min zero_lt_one (ratio_pos N j), min_le_left _ _, ?_⟩
  rw [mul_comm, ← le_div_iff₀ (by positivity)]
  exact min_le_right _ _

end BallRigidity
