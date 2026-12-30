-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Directions

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

private theorem dyadic_quartic_decay :
    Tendsto (fun n : ℕ => (n : ℝ)^4 / (2 : ℝ)^n) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x ^ (4 : ℕ) * Real.exp (-Real.log 2 * x))
      atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      ((4 : ℕ) : ℝ) (Real.log 2) (Real.log_pos (by norm_num))
  refine (ht.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards with n
  change (n : ℝ)^4 * Real.exp (-Real.log 2 * (n : ℝ)) = _
  rw [neg_mul, Real.exp_neg, mul_comm (Real.log 2), Real.exp_natCast_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]

theorem scale_choice {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ e : ℝ, 0 < e → e ≤ a → ∃ N : ℕ,
      let S := (2:ℝ)^N
      10 ≤ S ∧ e * S ≤ ε ∧ S⁻¹ ^ 2 ≤ ε * e ∧
        C * e^2 * S * ((N:ℝ)+1)^4 ≤ ε * e := by
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have htail : ∀ᶠ n : ℕ in atTop, 10 ≤ (2 : ℝ)^n ∧
      4 ≤ ε^2 * (2 : ℝ)^n ∧
      4 * C * ((n : ℝ) + 1)^4 ≤ ε^2 * (2 : ℝ)^n := by
    have hp := (dyadic_quartic_decay.comp (tendsto_add_atTop_nat 1)).eventually
      (gt_mem_nhds (show 0 < ε^2 / (8 * C) by positivity))
    filter_upwards [hpow.eventually (eventually_ge_atTop 10),
      (hpow.const_mul_atTop (pow_pos hε 2)).eventually (eventually_ge_atTop 4),
      hp] with n h10 h4 hn
    refine ⟨h10, h4, ?_⟩
    change ((n + 1 : ℕ) : ℝ)^4 / (2 : ℝ)^(n + 1) < ε^2 / (8 * C) at hn
    rw [Nat.cast_add, Nat.cast_one, pow_succ (2 : ℝ) n,
      div_lt_div_iff₀ (by positivity) (by positivity)] at hn
    linarith only [hn]
  obtain ⟨K, hK⟩ := eventually_atTop.1 htail
  refine ⟨1 / (ε * ((2 : ℝ)^K)^2), by positivity, ?_⟩
  intro e he hea
  have hsmall : ε * e * ((2 : ℝ)^K)^2 ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hea
    linarith only [hea]
  -- Choose the first dyadic scale at which ε * e * S² exceeds one.
  have hex : ∃ n : ℕ, 1 < ε * e * ((2 : ℝ)^n)^2 := by
    have ht : Tendsto (fun n : ℕ => ε * e * ((2 : ℝ)^n)^2) atTop atTop :=
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hpow).const_mul_atTop
        (mul_pos hε he)
    exact (ht.eventually (eventually_gt_atTop 1)).exists
  let N := Nat.find hex
  have hlo : 1 < ε * e * ((2 : ℝ)^N)^2 := Nat.find_spec hex
  have hKN : K < N := by
    by_contra! hNK
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hNK
    exact hlo.not_ge ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h 2) (mul_pos hε he).le).trans hsmall)
  have hup : ε * e * ((2 : ℝ)^N)^2 ≤ 4 := by
    have hprev : ε * e * ((2 : ℝ)^(N - 1))^2 ≤ 1 :=
      le_of_not_gt (Nat.find_min hex (show N - 1 < N by omega))
    have hstep : (2 : ℝ)^N = 2^(N - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ N by omega)]
    rw [hstep]
    linarith only [hprev]
  obtain ⟨h10, h4, hpoly⟩ := hK N hKN.le
  have hpos : 0 < ε * (2 : ℝ)^N := by positivity
  refine ⟨N, h10, ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hpos
    linarith only [hup, h4]
  · rw [inv_pow, ← one_div, div_le_iff₀ (by positivity)]
    exact hlo.le
  · apply le_of_mul_le_mul_left _ hpos
    linarith only [mul_le_mul_of_nonneg_right hup
      (show 0 ≤ C * e * ((N : ℝ) + 1)^4 by positivity),
      mul_le_mul_of_nonneg_right hpoly he.le]

end BallRigidity
