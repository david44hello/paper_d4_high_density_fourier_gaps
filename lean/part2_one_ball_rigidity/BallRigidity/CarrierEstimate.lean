-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.BandData
public import BallRigidity.BandError
public import BallRigidity.BandDecay
public import BallRigidity.BandZero
public import BallRigidity.Modulation

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace

private theorem carrier_diff (ψ : Probe4) (S : ℝ) (r : E4) :
    Differentiable ℝ (scaledDiff ψ S r) := by
  have hF : ContDiff ℝ 1 (fun x : E4 => (𝓕 ψ) x) :=
    (𝓕 ψ).smooth 1
  have hL : ContDiff ℝ 1 (fun x : E4 => S⁻¹ • x) :=
    (S⁻¹ • ContinuousLinearMap.id ℝ E4).contDiff
  have hsub : ContDiff ℝ 1 (fun x : E4 => x - r) :=
    contDiff_id.sub contDiff_const
  have hc : ContDiff ℝ 1 (fun _ : E4 => ((S^4 : ℝ)⁻¹ : ℂ)) :=
    contDiff_const
  have hd : ContDiff ℝ 1 (scaledDiff ψ S r) :=
    hc.mul ((hF.comp (hL.comp hsub)).sub (hF.comp hL))
  exact hd.differentiable one_ne_zero

private theorem carrier_im_zero {z : D4 → ℂ} (hz : HasSum z 0) :
    HasSum (fun x => -((z x).im) / (2 * Real.pi)) 0 := by
  have hi : HasSum (fun x => (z x).im) 0 := by
    have ht : Tendsto (fun F : Finset D4 => ∑ x ∈ F, z x)
        atTop (𝓝 (0 : ℂ)) := hz
    have hfin (F : Finset D4) :
        (∑ x ∈ F, z x).im = ∑ x ∈ F, (z x).im :=
      map_sum Complex.imCLM z F
    change Tendsto (fun F : Finset D4 => ∑ x ∈ F, (z x).im)
      atTop (𝓝 (0 : ℝ))
    simpa only [Function.comp_def, hfin, Complex.zero_im] using
      (Complex.continuous_im.tendsto (0 : ℂ)).comp ht
  simpa only [div_eq_mul_inv, neg_zero, zero_mul] using
    hi.neg.mul_right (2 * Real.pi)⁻¹

theorem carrier_estimate {a : ℝ} (ha : 0 < a) {θ φ : Probe4} {v : E4}
    (hb : InBand a v θ)
    (hf : ∃ C : ℝ, 0 < C ∧ ∀ (ψ : Probe4) (t : ℝ), 0 < t → t ≤ 1 →
      modified θ φ ψ t → ScaledDecay ψ (C*t)) :
    PieceControl a φ θ v := by
  obtain ⟨C, hC, hdecay⟩ := hf
  obtain ⟨K, hK, hpoint⟩ := point_sum
  refine ⟨10^19*C*K, by positivity, ?_⟩
  intro e δ f N D j t r ψ S he he1 hδ hg hj ht ht1 hr hm
  have hs : 1 ≤ S := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hS : 0 < S := zero_lt_one.trans_le hs
  obtain ⟨hE, htotal, _⟩ := hpoint D he j hj
  -- The modified probe inherits the support and direction conditions.
  have hψc : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset hb.2.1.1.isCompact
      (isClosed_tsupport _) hm.subset
  have hψ : InBand a v ψ :=
    ⟨hb.1, ⟨hψc, fun k hk => hb.2.1.2 k (hm.subset hk)⟩,
      fun k hk => hb.2.2 k (hm.subset hk)⟩
  -- Reindex the exact cancellation by the lattice labels.
  let y (x : D4) := D.X.pos (D.label x)
  let z (x : D4) := (phase v (y x) - 1) * scaledDiff ψ S r (y x)
  have hz : HasSum z 0 :=
    D.label.hasSum_iff.mpr (band_zero ha hs hδ hg hψ D.gap r)
  let b (x : D4) := -((z x).im) / (2 * Real.pi)
  have hb0 : HasSum b 0 := carrier_im_zero hz
  -- Retain the factor t in both decay estimates.
  have hdec := band_decay (mul_pos hC ht) hs (hdecay ψ t ht ht1 hm) hr
  have hB : 0 < 10^9 * (C*t) := by positivity
  let A : ℝ := 10^10 * (10^9 * (C*t)) / S^5
  have hA : 0 ≤ A := by
    unfold A
    positivity
  let R (x : D4) := b x - sumTerm D v ψ S r x
  have hbound (x : D4) : ‖R x‖ ≤ A * pointError D S x := by
    rw [Real.norm_eq_abs]
    exact paired_remainder D he1 hs hB hb.1 (carrier_diff ψ S r) hdec x
  have hn : Summable (fun x => ‖R x‖) :=
    Summable.of_nonneg_of_le (fun x => norm_nonneg (R x)) hbound
      (hE.mul_left A)
  have hR : Summable R := Summable.of_norm hn
  -- Subtract the summable remainder from the vanishing sum.
  have hlin : HasSum (sumTerm D v ψ S r) (-(∑' x, R x)) := by
    have h : HasSum (fun x : D4 => b x - (b x - sumTerm D v ψ S r x))
        (0 - ∑' x, R x) := hb0.sub hR.hasSum
    simpa only [sub_sub_cancel, zero_sub] using h
  refine ⟨hlin.summable, ?_⟩
  rw [hlin.tsum_eq, abs_neg, ← Real.norm_eq_abs]
  calc
    ‖∑' x, R x‖ ≤ ∑' x, ‖R x‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' x : D4, A * pointError D S x :=
      hn.tsum_le_tsum hbound (hE.mul_left A)
    _ = A * (∑' x : D4, pointError D S x) := tsum_mul_left
    _ ≤ A * (K * e^2 * ((N : ℝ)+1)^2 * S^6) :=
      mul_le_mul_of_nonneg_left htotal hA
    _ = 10^19*C*K * e^2 * ((N : ℝ)+1)^2 * S * t := by
      unfold A
      rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 5 hS.ne')]
      ring

end BallRigidity

end

end
