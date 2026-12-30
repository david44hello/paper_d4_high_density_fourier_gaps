-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.MatchGeometry

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem rigid_compact (g : ℕ → E4 ≃ᵢ E4) (h : ∀ j, ‖g j 0‖ ≤ 1) :
    ∃ (s : ℕ → ℕ) (h : E4 ≃ᵢ E4), StrictMono s ∧
      (∀ x : E4, Tendsto (fun j => g (s j) x) atTop (𝓝 (h x))) ∧
      ∀ x : E4, Tendsto (fun j => (g (s j)).symm x) atTop (𝓝 (h.symm x)) := by
  let O (j : ℕ) : E4 →L[ℝ] E4 :=
    (g j).toRealLinearIsometryEquiv.toLinearIsometry.toContinuousLinearMap
  have hO (j : ℕ) (x : E4) : ‖O j x‖ = ‖x‖ :=
    (g j).toRealLinearIsometryEquiv.norm_map x
  have hg (j : ℕ) (x : E4) : O j x + g j 0 = g j x := by
    have he : O j x = g j x - g j 0 :=
      IsometryEquiv.toRealLinearIsometryEquiv_apply (g j) x
    rw [he, sub_add_cancel]
  have hball (j : ℕ) : O j ∈ Metric.closedBall (0 : E4 →L[ℝ] E4) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (O j).opNorm_le_bound zero_le_one ?_
    intro x
    simpa only [one_mul] using (hO j x).le
  have htrans (j : ℕ) : g j 0 ∈ Metric.closedBall (0 : E4) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact h j
  -- Extract a common subsequence of the linear and translation components.
  have hK := (isCompact_closedBall (0 : E4 →L[ℝ] E4) 1).prod
    (isCompact_closedBall (0 : E4) 1)
  obtain ⟨⟨L, b⟩, _, s, hs, ht⟩ :=
    hK.tendsto_subseq (x := fun j => (O j, g j 0))
      (fun j => ⟨hball j, htrans j⟩)
  have hL : Tendsto (fun j => O (s j)) atTop (𝓝 L) :=
    (continuous_fst.tendsto _).comp ht
  have hb : Tendsto (fun j => g (s j) 0) atTop (𝓝 b) :=
    (continuous_snd.tendsto _).comp ht
  have heval (x : E4) : Tendsto (fun j => O (s j) x) atTop (𝓝 (L x)) :=
    ((ContinuousLinearMap.apply ℝ E4 x).continuous.tendsto L).comp hL
  have hnorm (x : E4) : ‖L x‖ = ‖x‖ := by
    have hc : Tendsto (fun _ : ℕ => ‖x‖) atTop (𝓝 ‖L x‖) :=
      (heval x).norm.congr (fun j => hO (s j) x)
    exact tendsto_nhds_unique hc tendsto_const_nhds
  -- Equal finite ranks make the limiting linear isometry surjective.
  let li : E4 →ₗᵢ[ℝ] E4 := ⟨L.toLinearMap, hnorm⟩
  let U : E4 ≃ₗᵢ[ℝ] E4 := li.toLinearIsometryEquiv rfl
  let f : E4 ≃ᵢ E4 := U.toIsometryEquiv.trans (IsometryEquiv.addRight b)
  have hf (x : E4) : Tendsto (fun j => g (s j) x) atTop (𝓝 (f x)) := by
    change Tendsto (fun j => g (s j) x) atTop (𝓝 (L x + b))
    exact ((heval x).add hb).congr (fun j => hg (s j) x)
  refine ⟨s, f, hs, hf, fun x => ?_⟩
  have hx := hf (f.symm x)
  rw [f.apply_symm_apply] at hx
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hx ε hε] with j hj
  rw [← (g (s j)).dist_eq, (g (s j)).apply_symm_apply, dist_comm]
  exact hj

end BallRigidity
