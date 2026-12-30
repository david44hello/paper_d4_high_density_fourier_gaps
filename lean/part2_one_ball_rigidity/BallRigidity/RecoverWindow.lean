-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SampleGood
public import BallRigidity.WindowPowers
public import BallRigidity.WindowExtend
public import BallRigidity.WindowMass

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

theorem recover_window {φ : Probe4} (h : Recovery φ) : WindowRecovery φ := by
  obtain ⟨A, hA, hrec⟩ := h
  obtain ⟨C, hC, hbound⟩ := MatchedWindow.bounded_exists
  refine ⟨A * C * 40, by positivity, Eventually.of_forall ?_⟩
  intro k X c W hX θ hθ a ha w hw
  have hR : 1 ≤ spatial k := by
    unfold spatial
    exact one_le_pow₀ (by norm_num)
  have hR0 : 0 < spatial k := zero_lt_one.trans_le hR
  have hη0 : 0 ≤ tolerance k := by
    unfold tolerance
    positivity
  have hη : tolerance k ≤ 1 := by
    unfold tolerance
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hb := hbound W hX hR
  obtain ⟨ho, hl, hu⟩ := W.atLabel_center hη a ha
  let T : ℝ := (2:ℝ)^(15*k)
  let E : ℝ := C * ((tolerance k)^2 + (T / spatial k)^8)
  have hE : 0 ≤ E := by
    unfold E T
    positivity
  have hgood (j : ℕ) (hj : j ≤ 15*k) :
      (W.atLabel a).Good ((2:ℝ)^j) E ∧
      (W.atLabel a).firstMoment ((2:ℝ)^j) ≤ C * tolerance k := by
    have hs : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hst : (2:ℝ)^j ≤ T := by
      unfold T
      exact pow_le_pow_right₀ (by norm_num) hj
    exact W.atLabel_good hX hC hb hR hη0 a ha hs hst
  have hmoment := (hgood (15*k) le_rfl).2
  have hscale : 0 < (2:ℝ)^(13*k) := by positivity
  have hunit (v : E4) (hv : ‖v‖ ≤ 1) :
      |⟪v,W.u a⟫_ℝ - W.field θ a.val v| ≤
        A * ((((15*k:ℕ):ℝ)+1) * E +
          ratio (13*k) (15*k) * (C * tolerance k)) := by
    have hv' := hrec (W.atLabel a) a ho hl hu (13*k) (15*k) (by omega)
      E hE (fun j hj => (hgood j hj).1) v hv
    rw [W.atLabel_u a a, W.atLabel_field a hscale hθ v] at hv'
    exact hv'.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hmoment (ratio_pos _ _).le)) hA.le)
  have hfinal := mul_le_mul_of_nonneg_left (window_powers k).1 (mul_pos hA hC).le
  rw [← mul_assoc (A * C) 40] at hfinal
  refine (W.rescale_field hR0 θ a hunit w hw).trans ?_
  refine le_trans (le_of_eq ?_) hfinal
  unfold E T
  ring

end BallRigidity

end

end
