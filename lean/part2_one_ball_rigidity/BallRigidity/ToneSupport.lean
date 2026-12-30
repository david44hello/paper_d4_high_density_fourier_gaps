-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PacketData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem tone_support {Q : E4 → ℝ} (hq : realBand Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : E4, ∀ P R : ℝ, 0 < P → 0 < R → ∀ s : ℝ,
    ∃ ψ : Probe4, HasCompactSupport ψ ∧ (∀ x, (𝓕 ψ) x = tone n Q P R s x) ∧
      ∀ k ∈ tsupport ψ, ‖k - (s/R) • n‖ ≤ C/(P*R) := by
  obtain ⟨θ, hθc, hθ⟩ := hq
  obtain ⟨B, hB⟩ := hθc.isCompact.isBounded.subset_ball (0 : E4)
  refine ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro n P R hP hR s
  have hPR : 0 < P * R := mul_pos hP hR
  obtain ⟨φ, hφ, hφc, hφs⟩ := band_scale_test hθc hPR
  obtain ⟨χ, hχc, hχs, _, hshift⟩ := band_shift φ hφc ((s/R) • n)
  let ψ : Probe4 := (((P * R)^4 : ℝ) : ℂ) • χ
  have hψs : tsupport ψ ⊆ tsupport χ := by
    refine closure_minimal ?_ (isClosed_tsupport χ)
    intro k hk
    change (((P * R)^4 : ℝ) : ℂ) * χ k ≠ 0 at hk
    exact subset_tsupport χ (right_ne_zero_of_mul hk)
  have hψc : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset hχc.isCompact (isClosed_tsupport ψ) hψs
  refine ⟨ψ, hψc, ?_, ?_⟩
  · intro x
    have hphase : phase ((s/R) • n) x = waveFactor (s * coord n R x) := by
      rw [phase, real_inner_smul_left, coord, div_mul_eq_mul_div, mul_div_assoc]
    have hne : (((P * R)^4 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 hPR.ne')
    unfold ψ
    rw [FourierTransform.fourier_smul]
    change (((P * R)^4 : ℝ) : ℂ) * (𝓕 χ) x = tone n Q P R s x
    rw [tone, loc, hshift x, band_fourier_scale hPR hφ x, hθ,
      Complex.real_smul, Complex.ofReal_inv, mul_left_comm,
      mul_inv_cancel_left₀ hne, hphase]
  · intro k hk
    have hb := Metric.mem_ball.mp (hB (hφs _ (hχs k (hψs hk))))
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hPR.le] at hb
    rw [le_div_iff₀ hPR, mul_comm]
    exact hb.le.trans (le_max_left _ _)

end BallRigidity

end

end
