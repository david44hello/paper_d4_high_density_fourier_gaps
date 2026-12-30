-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.FixedData
public import BallRigidity.SampleTelescope

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

namespace Fixed

variable {X : Config} {n : E4}

private theorem eval_le_firstMoment {ι : Type} (P : Sample ι) {φ : Probe4}
    (hp : ProbeAt 1 φ) {B s : ℝ} (hK : SmoothDecay 1 B (kernel φ))
    (hs : 0 < s) {w : E4} (hw : ‖w‖ ≤ 1) :
    P.eval φ s w ≤ B * P.firstMoment s := by
  unfold Sample.eval Sample.firstMoment
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hi : ⟪w, P.u x⟫_ℝ ≤ ‖P.u x‖ :=
    (real_inner_le_norm w (P.u x)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hw)
  have hd : decay 1 (s⁻¹ • P.z x) 12 = decay s (P.z x) 12 := by
    unfold decay
    rw [div_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      ← div_eq_inv_mul]
  have h0 : 0 ≤ kernel φ (s⁻¹ • P.z x) := by
    rw [kernel, ← hp.2.2.2]
    exact norm_nonneg _
  have hk : kernel φ (s⁻¹ • P.z x) ≤ B * decay s (P.z x) 12 := by
    simpa only [one_pow, div_one, hd] using
      (abs_le.mp (hK.2 (s⁻¹ • P.z x)).1).2
  have ha : 0 ≤ (s^4)⁻¹ := by positivity
  rw [mul_left_comm B, spatialWeight, mul_left_comm B]
  exact mul_le_mul hi (mul_le_mul_of_nonneg_left hk ha)
    (mul_nonneg ha h0) (norm_nonneg _)

theorem recover_point {φ : Probe4} (hp : ProbeAt 1 φ) (h : Recovery φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (P : Sample ι) (o : ι), o ∈ P.F →
    (∀ x ∈ P.F, (P.l x).val = 0 ↔ x = o) → (∀ x ∈ P.F, ‖P.u x‖ ≤ 1) →
    ∀ (J : ℕ) (E : ℝ), 0 ≤ E → (∀ j ≤ J, P.Good ((2:ℝ)^j) E) →
    ‖P.u o‖ ≤ C * (((J:ℝ)+1)*E + P.firstMoment ((2:ℝ)^J)) := by
  obtain ⟨A, hA, hrec⟩ := h
  obtain ⟨B, hB, hscale⟩ := smooth_scale φ
  have ht : scaledTest φ φ 1 := by
    intro k
    rw [one_smul]
  have hK := hscale 1 le_rfl φ ht
  refine ⟨A + 2*B, by positivity, ?_⟩
  intro ι P o ho hz hu J E hE hG
  have hs : 0 < (2:ℝ)^J := by positivity
  obtain ⟨w, hw, hi⟩ : ∃ w : E4, ‖w‖ ≤ 1 ∧ ⟪w, P.u o⟫_ℝ = ‖P.u o‖ := by
    by_cases hzero : P.u o = 0
    · exact ⟨0, by simp, by simp [hzero]⟩
    have hn := norm_pos_iff.mpr hzero
    refine ⟨‖P.u o‖⁻¹ • P.u o, ?_, ?_⟩
    · apply le_of_eq
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
        inv_mul_cancel₀ hn.ne']
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two,
        inv_mul_cancel_left₀ hn.ne']
  have hr := hrec P o ho hz hu J J le_rfl E hE hG w hw
  rw [hi, ratio, div_self hs.ne', one_mul] at hr
  have hev := eval_le_firstMoment P hp hK hs hw
  have hsum : P.firstMoment ((2:ℝ)^J) ≤
      ((J:ℝ)+1)*E + P.firstMoment ((2:ℝ)^J) :=
    le_add_of_nonneg_left (by positivity)
  rw [add_mul, mul_assoc (2:ℝ) B]
  refine (sub_le_iff_le_add.mp (abs_le.mp hr).2).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left
    (hev.trans (mul_le_mul_of_nonneg_left hsum hB.le)) (by norm_num)

end Fixed

end BallRigidity

end

end
