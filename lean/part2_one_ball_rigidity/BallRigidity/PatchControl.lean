-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Modulation
public import BallRigidity.SmoothInduction
public import BallRigidity.OpenCarriers

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

private theorem patch_control_of_zero {a : ℝ} {φ θ : Probe4} {v : E4}
    (hz : θ = 0 ∨ v = 0) : PieceControl a φ θ v := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro e δ f N D j t r ψ S _ _ _ _ _ ht _ _ hm
  have hs : HasSum (sumTerm D v ψ S r) 0 := by
    have hzero : HasSum (fun _ : D4 => (0 : ℝ)) 0 := hasSum_zero
    refine hzero.congr_fun ?_
    intro x
    rcases hz with hθ | hv
    · subst θ
      have hm0 : modified 0 φ 0 t := by
        intro k
        change (0 : ℂ) = 0 * (1 - φ (t • k))
        rw [zero_mul]
      have h := delta_add 0 0 S r x.val
      rw [zero_add] at h
      have hd : deltaAt 0 S r x.val = 0 :=
        add_left_cancel (h.symm.trans (add_zero _).symm)
      rw [sumTerm, hm.unique hm0, hd, mul_zero]
    · rw [sumTerm, hv, inner_zero_left, zero_mul]
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, abs_zero]
  dsimp only [S]
  positivity

private theorem patch_control_smul {a : ℝ} {φ θ : Probe4} {v : E4}
    (c : ℝ) (hv : PieceControl a φ θ v) :
    PieceControl a φ θ (c • v) := by
  obtain ⟨C, hC, h⟩ := hv
  refine ⟨|c| * C + 1, by positivity, ?_⟩
  intro e δ f N D j t r ψ S he he1 hδ hg hj ht ht1 hr hm
  obtain ⟨hs, hb⟩ := h D j t r ψ he he1 hδ hg hj ht ht1 hr hm
  have hid : sumTerm D (c • v) ψ S r =
      (fun x => c * sumTerm D v ψ S r x) := by
    funext x
    simp only [sumTerm, real_inner_smul_left, mul_assoc]
  rw [hid]
  refine ⟨hs.mul_left c, ?_⟩
  rw [tsum_mul_left, abs_mul]
  refine (mul_le_mul_of_nonneg_left hb (abs_nonneg c)).trans ?_
  simp only [S, mul_assoc]
  rw [← mul_assoc |c| C]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity)

theorem patch_control {a : ℝ} (ha : 0 < a) (φ θ : Probe4) (hb : Band a θ)
    (H : ∀ (ψ : Probe4) (v : E4), InBand a v ψ → PieceControl a φ ψ v)
    (w : E4) : PieceControl a φ θ w := by
  refine (probe_induction
    (fun ψ => HasCompactSupport ψ ∧ PieceControl a φ ψ w)
    ?_ ?_ θ hb.1 ?_).2
  · refine ⟨?_, patch_control_of_zero (Or.inl rfl)⟩
    refine HasCompactSupport.intro (isCompact_empty : IsCompact (∅ : Set E4)) ?_
    intro x _
    rfl
  · intro u v hu hv
    exact ⟨hu.1.add hv.1, control_add hu.1 hv.1 hu.2 hv.2⟩
  · intro x hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (ha.trans_le (hb.2 x hx).1)
    obtain ⟨U, hU, hxU, hw⟩ := local_carriers hx0 w
    refine ⟨U, hU, hxU, ?_⟩
    intro ψ hs hsub
    have hc : HasCompactSupport ψ :=
      IsCompact.of_isClosed_subset hb.1.isCompact (isClosed_tsupport ψ) hs
    have hbψ : Band a ψ := ⟨hc, fun z hz => hb.2 z (hs hz)⟩
    refine ⟨hc, ?_⟩
    induction hw using Submodule.span_induction with
    | mem v hv =>
        change ∀ z ∈ U, v ∈ dirs z at hv
        exact H ψ v ⟨(hv x hxU).1, hbψ, fun z hz => hv z (hsub hz)⟩
    | zero =>
        exact patch_control_of_zero (Or.inr rfl)
    | add v u _ _ hv hu =>
        exact all_controls ψ φ v u hv hu
    | smul c v _ hv =>
        exact patch_control_smul c hv

end BallRigidity

end

end
