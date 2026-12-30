-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SampleWindow

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

theorem MatchedWindow.rescale_field {X : Config} {c : E4} {R η B : ℝ}
    (W : MatchedWindow X c R η)
    (hr : 0 < R) (θ : Probe4) (a : D4)
    (h : ∀ w : E4, ‖w‖ ≤ 1 → |⟪w,W.u a⟫_ℝ - W.field θ a.val w| ≤ B)
    (w : E4) (hw : ‖w‖ ≤ R) :
    |⟪w,W.u a⟫_ℝ - W.field θ a.val w| ≤ R*B := by
  have hw' : ‖R⁻¹ • w‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_le_iff₀ hr, mul_one]
    exact hw
  have hf : W.field θ a.val (R⁻¹ • w) = R⁻¹ * W.field θ a.val w := by
    simp only [MatchedWindow.field, real_inner_smul_left, mul_assoc, ← Finset.mul_sum]
    exact mul_left_comm _ _ _
  have hb := h (R⁻¹ • w) hw'
  rw [real_inner_smul_left, hf, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr),
    inv_mul_le_iff₀ hr] at hb
  exact hb

theorem MatchedWindow.atLabel_center {X : Config} {c : E4} {R η : ℝ}
    (W : MatchedWindow X c R η)
    (he : η ≤ 1) (a : D4) (ha : dist a.val c < R / 2) :
    a ∈ (W.atLabel a).F ∧
    (∀ x ∈ (W.atLabel a).F, ((W.atLabel a).l x).val = 0 ↔ x = a) ∧
    (∀ x ∈ (W.atLabel a).F, ‖(W.atLabel a).u x‖ ≤ 1) := by
  refine ⟨(W.label_mem a).mpr ?_, ?_, ?_⟩
  · linarith only [ha, dist_nonneg (x := a.val) (y := c)]
  · intro x _
    change x.val - a.val = 0 ↔ x = a
    rw [sub_eq_zero]
    exact Subtype.ext_iff.symm
  · intro x hx
    rw [W.atLabel_u]
    exact (W.u_le x hx).trans he

end BallRigidity
