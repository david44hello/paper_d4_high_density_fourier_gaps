-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Exceptional

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem sparse_scale {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : Tendsto (fun s : ℝ => f s / s^4) atTop (𝓝 0)) :
    ∃ N : ℕ, 1 ≤ N ∧ f (5*r*(N:ℝ)) < (N:ℝ)^4 := by
  have h5 : 0 < 5*r := by positivity
  have hsmall : ∀ᶠ s : ℝ in atTop, f s / s^4 < ((5*r)^4)⁻¹ :=
    hf.eventually (gt_mem_nhds (by positivity))
  obtain ⟨A, hA⟩ := eventually_atTop.mp hsmall
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (A / (5*r)))
  have hNpos : 0 < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hNnat : 0 < N := by exact_mod_cast hNpos
  have hscale : A < 5*r*(N:ℝ) := by
    rw [mul_comm (5*r), ← div_lt_iff₀ h5]
    exact (le_max_right _ _).trans_lt hN
  refine ⟨N, hNnat, ?_⟩
  have hs : 0 < 5*r*(N:ℝ) := mul_pos h5 hNpos
  have h := (div_lt_iff₀ (pow_pos hs 4)).mp (hA _ hscale.le)
  rw [mul_pow (5*r) (N:ℝ), inv_mul_cancel_left₀ (pow_pos h5 4).ne'] at h
  exact h

theorem support_scale {r : ℝ} (hr : 0 < r) {H : ℝ → ℝ}
    (hh : Tendsto (fun s : ℝ => H s / s) atTop (𝓝 0)) :
    ∃ T : ℝ, 4*r < T ∧ ∀ s : ℝ, T/2 ≤ s → s ≤ 2*T → H s < T/4 := by
  have hsmall : ∀ᶠ s : ℝ in atTop, H s / s < 1/8 :=
    hh.eventually (gt_mem_nhds (show (0 : ℝ) < 1/8 by norm_num))
  obtain ⟨A, hA⟩ := eventually_atTop.mp hsmall
  obtain ⟨T, hT⟩ := exists_gt (max (4*r) (2*A))
  have hrT : 4*r < T := (le_max_left _ _).trans_lt hT
  have hAT : 2*A < T := (le_max_right _ _).trans_lt hT
  refine ⟨T, hrT, ?_⟩
  intro s hlo hhi
  have hs : 0 < s := by linarith only [hr, hrT, hlo]
  have hAs : A ≤ s := by linarith only [hAT, hlo]
  have h := (div_lt_iff₀ hs).mp (hA s hAs)
  linarith only [h, hhi]

end BallRigidity
