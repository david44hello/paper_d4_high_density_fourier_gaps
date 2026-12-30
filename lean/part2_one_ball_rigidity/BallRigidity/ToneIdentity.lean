-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PacketData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

private theorem translated_tone_sum {ψ : Probe4} (hc : HasCompactSupport ψ)
    (hs : ∀ k ∈ tsupport ψ, ‖k‖ < 1)
    {X : Config} (hu : X.UnitGap) (y : E4) :
    HasSum (fun i : X.Site => (𝓕 ψ) (X.pos i-y)) ((1 / 2 : ℂ) * ψ 0) := by
  have hg : Gap (X.translate (-y)) 0 := ((gap_zero X).mpr hu).translate (-y)
  have hball : tsupport ψ ⊆ Metric.ball (0 : E4) (1 - 0) := by
    intro k hk
    rw [Metric.mem_ball, dist_zero_right, sub_zero]
    exact hs k hk
  simp only [sub_eq_add_neg]
  exact hg ψ hc hball

theorem zero_tone {v : E4} (hv : frequency v) {ψ : Probe4} (hc : HasCompactSupport ψ)
    (hs : ∀ k ∈ tsupport ψ, ‖k‖ < 1 ∧ ‖k+v‖ < 1 ∧ k ≠ 0)
    {X : Config} {n : E4} (D : Fixed X n) (y : E4) :
    HasSum (fun i => (1 - phase v (D.u i)) * (𝓕 ψ) (X.pos i-y)) 0 := by
  obtain ⟨χ, hχc, hχs, _, hshift⟩ := band_shift ψ hc v
  have hχball : ∀ k ∈ tsupport χ, ‖k‖ < 1 := by
    intro k hk
    simpa only [sub_add_cancel] using (hs (k - v) (hχs k hk)).2.1
  have hψ0 : ψ 0 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hk
    exact (hs 0 hk).2.2 rfl
  have hχ0 : χ 0 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hk
    have h := (hs (0 - v) (hχs 0 hk)).1
    rw [zero_sub, norm_neg, hv.1] at h
    exact (lt_irrefl (1 : ℝ)) h
  have hψsum := translated_tone_sum hc (fun k hk => (hs k hk).1) D.gap y
  have hχsum := translated_tone_sum hχc hχball D.gap y
  have hsum := hψsum.sub (hχsum.mul_left (phase v y))
  simp only [hψ0, hχ0, mul_zero, sub_zero] at hsum
  refine hsum.congr_fun ?_
  intro i
  change (1 - phase v (D.u i)) * (𝓕 ψ) (X.pos i-y) =
    (𝓕 ψ) (X.pos i-y) - phase v y * (𝓕 χ) (X.pos i-y)
  have hp : phase v y * phase v (X.pos i-y) = phase v (D.u i) := by
    rw [← phase_add, add_comm y, sub_add_cancel, Fixed.u, phase_label hv]
  rw [sub_mul, one_mul, hshift, ← mul_assoc, hp]

theorem equal_tone {ψ : Probe4} (hc : HasCompactSupport ψ)
    (hs : ∀ k ∈ tsupport ψ, ‖k‖ < 1)
    {X : Config} (hu : X.UnitGap) (y : E4) :
    (∑' i, (𝓕 ψ) (X.pos i-y)) = (∑' x : D4, (𝓕 ψ) (x.val-y)) := by
  exact (translated_tone_sum hc hs hu y).tsum_eq.trans
    (translated_tone_sum hc hs FourierGaps.checkerboard_gap y).tsum_eq.symm

end BallRigidity

end

end
