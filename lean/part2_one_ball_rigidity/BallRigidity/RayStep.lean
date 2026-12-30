-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Ray
public import BallRigidity.AlignChain

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

theorem ray_step {X : Config} {n : E4} (hv : ‖n‖ = 1)
    {A : ℝ} (hA : 0 < A) (h : ∀ᶠ k : ℕ in atTop, MatchesFrom X n (A*spatial k) (spatial k) (tolerance k)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ∀ (x : E4), 0 ≤ ⟪x,n⟫_ℝ →
      ∀ (j : ℕ), k ≤ j → j ≤ k+1 →
      ∀ (g q : E4 ≃ᵢ E4) (y : E4), dist y x ≤ (65536*A+1)*spatial k →
        A*spatial k ≤ ⟪y,n⟫_ℝ →
        Fits X g (depthCenter n A k x) (spatial k) (tolerance k) →
        Fits X q y (spatial j) (tolerance j) →
        Paired g q x (spatial k) (C*tolerance k) := by
  obtain ⟨C, hC, hchain⟩ := chain_tracks (65537*A+4) (by linarith only [hA])
  refine ⟨C, hC, ?_⟩
  have hlim : Tendsto (fun k : ℕ => C*tolerance k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tolerance_zero.const_mul C
  have hsmall : ∀ᶠ k : ℕ in atTop, C*tolerance k < 1 :=
    hlim.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  have hlarge : ∀ᶠ k : ℕ in atTop, 64 ≤ spatial k :=
    spatial_top.eventually (eventually_ge_atTop 64)
  filter_upwards [h, hlarge, hsmall] with k hm hR hs
  intro x hx j hkj _hj g q y hyx hy hg hq
  have hq' : Fits X q y (spatial k) (tolerance k) :=
    fit_restrict hq (by rw [dist_self, zero_add]; exact spatial_mono hkj)
      (tolerance_anti hkj)
  have hc := center_depth hv A k x
  have hd := center_dist hv hA.le k hx
  have hAR := mul_nonneg hA.le (spatial_pos k).le
  have hxy : dist x y ≤ (65536*A+1)*spatial k := by
    rw [dist_comm]
    exact hyx
  have hcy : dist (depthCenter n A k x) y ≤ (65537*A+4)*spatial k := by
    linarith only [dist_triangle (depthCenter n A k x) x y, hd, hxy, hR]
  have hyc : dist y (depthCenter n A k x) ≤ (65537*A+4)*spatial k := by
    rw [dist_comm]
    exact hcy
  have hforward := hchain hR (tolerance_pos k) hs.le hm hc hy hcy hg hq'
  have hreverse := hchain hR (tolerance_pos k) hs.le hm hy hc hyc hq' hg
  refine ⟨hforward.restrict ?_ le_rfl, hreverse.restrict ?_ le_rfl⟩
  · rw [dist_comm]
    linarith only [hd, hAR, hR]
  · linarith only [hxy, hAR, hR]

end BallRigidity
