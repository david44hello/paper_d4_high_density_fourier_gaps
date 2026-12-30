-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Ramp

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

/-- The translated ramp difference is a compactly supported frequency test
strictly inside the gap ball and vanishes at the origin. -/
theorem ramp_test {h δ A : ℝ} {g : 𝓢(ℝ, ℂ)} (hr : Ramp h A g)
    (hh : 0 < h) (h1 : h ≤ 1/10) (hδ : 0 ≤ δ) (hd : δ ≤ h)
    (v : E4) (hv : ‖v‖ = 1) (θ : 𝓢(E4, ℂ))
    (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ Metric.closedBall (0:E4) h) :
    ∃ ψ : 𝓢(E4, ℂ), HasCompactSupport ψ ∧ tsupport ψ ⊆ Metric.ball (0:E4) (1-δ) ∧
      ψ 0 = 0 ∧ ∀ k : E4,
        ψ (v+k) = (((A - (δ+h^2) - ⟪k,v⟫_ℝ : ℝ) : ℂ) - g (δ+h^2+⟪k,v⟫_ℝ)) * θ k := by
  let z : E4 → ℝ := fun k => δ + h^2 + ⟪v,k⟫_ℝ
  let F : E4 → ℂ := fun k => (((A - z k : ℝ) : ℂ) - g (z k)) * θ k
  let f : E4 → ℂ := fun x => F (x - v)
  have hi : ContDiff ℝ ∞ (fun k : E4 => ⟪v,k⟫_ℝ) :=
    (innerSL ℝ v).contDiff
  have hz : ContDiff ℝ ∞ z :=
    contDiff_const.add hi
  have ha : ContDiff ℝ ∞ (fun k : E4 => A - z k) :=
    contDiff_const.sub hz
  have hcast : ContDiff ℝ ∞ (fun k : E4 => ((A - z k : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ha
  have hF : ContDiff ℝ ∞ F :=
    (hcast.sub ((g.smooth ⊤).comp hz)).mul (θ.smooth ⊤)
  have hshift : ContDiff ℝ ∞ (fun x : E4 => x - v) :=
    contDiff_id.sub contDiff_const
  have hf : ContDiff ℝ ∞ f := hF.comp hshift
  have hmem (k : E4) (hk : F k ≠ 0) : k ∈ tsupport θ := by
    change (((A - z k : ℝ) : ℂ) - g (z k)) * θ k ≠ 0 at hk
    exact subset_tsupport θ (right_ne_zero_of_mul hk)
  have hbound (k : E4) (hk : F k ≠ 0) : ‖k‖ ≤ h := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hs (hmem k hk)
  have hcompact : HasCompactSupport f := by
    have hK : IsCompact ((fun k : E4 => k + v) '' tsupport θ) :=
      hc.isCompact.image (continuous_id.add continuous_const)
    refine HasCompactSupport.intro hK ?_
    intro x hx
    by_contra hn
    exact hx ⟨x - v, hmem (x - v) hn, sub_add_cancel x v⟩
  let R : ℝ := 1 - 2 * δ - h^2 / 2
  -- Ramp cancellation forces every nonzero value into the smaller closed set.
  have hnorm (k : E4) (hk : F k ≠ 0) : ‖v + k‖ ^ 2 ≤ R := by
    have hkn := hbound k hk
    have hinner : ⟪v,k⟫_ℝ ≤ ‖k‖ := by
      have hcs := abs_real_inner_le_norm v k
      rw [hv, one_mul] at hcs
      exact (le_abs_self _).trans hcs
    have hsq : h^2 ≤ h := by
      rw [sq]
      exact mul_le_of_le_one_right hh.le (by linarith only [h1])
    have hzhi : z k ≤ 3 * h := by
      dsimp only [z]
      linarith only [hd, hsq, hinner, hkn]
    have hzlt : z k < h^2 / 4 := by
      apply lt_of_not_ge
      intro hge
      apply hk
      dsimp only [F]
      rw [hr.2.2.2.2 (z k) hge hzhi, sub_self, zero_mul]
    dsimp only [z] at hzlt
    dsimp only [R]
    rw [norm_add_sq_real, hv, one_pow]
    linarith only [hzlt, pow_le_pow_left₀ (norm_nonneg k) hkn 2]
  have hclosed : IsClosed {x : E4 | ‖x‖ ^ 2 ≤ R} :=
    isClosed_le (continuous_norm.pow 2) continuous_const
  have hsub : tsupport f ⊆ {x : E4 | ‖x‖ ^ 2 ≤ R} := by
    refine closure_minimal (fun x hx => ?_) hclosed
    change F (x - v) ≠ 0 at hx
    have hx' := hnorm (x - v) hx
    rw [add_comm v, sub_add_cancel] at hx'
    exact hx'
  have hlt : R < (1 - δ) ^ 2 := by
    dsimp only [R]
    rw [sub_sq, one_pow]
    linarith only [pow_pos hh 2, pow_nonneg hδ 2]
  have hball : tsupport f ⊆ Metric.ball (0 : E4) (1 - δ) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    have hd1 : 0 ≤ 1 - δ := by linarith only [hd, h1]
    have hx' : ‖x‖ ^ 2 ≤ R := hsub hx
    exact (sq_lt_sq₀ (norm_nonneg x) hd1).mp (lt_of_le_of_lt hx' hlt)
  let ψ : 𝓢(E4, ℂ) :=
    HasCompactSupport.toSchwartzMap (f := f) hcompact hf
  refine ⟨ψ, hcompact, hball, ?_, ?_⟩
  · change F (0 - v) = 0
    by_contra hn
    have hb := hbound (0 - v) hn
    rw [zero_sub, norm_neg, hv] at hb
    linarith only [hb, h1]
  · intro k
    change F (v + k - v) = _
    rw [add_sub_cancel_left]
    dsimp only [F, z]
    have hcomm : ⟪v,k⟫_ℝ = ⟪k,v⟫_ℝ := real_inner_comm _ _
    rw [hcomm, sub_add_eq_sub_sub]

end BallRigidity

end

end
