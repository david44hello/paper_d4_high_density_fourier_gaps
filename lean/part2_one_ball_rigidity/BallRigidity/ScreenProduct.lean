-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.FluxData
public import BallRigidity.SmoothScale
public import Mathlib.Analysis.Fourier.Convolution

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem realBand.mul {K L : E4 → ℝ} (h : realBand K) (g : realBand L) :
    realBand (fun x => K x * L x) := by
  obtain ⟨φ, hφ, hK⟩ := h
  obtain ⟨ψ, hψ, hL⟩ := g
  let χ : Probe4 :=
    SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) φ ψ
  refine ⟨χ, ?_, ?_⟩
  · have hs : IsCompact
        ((fun p : E4 × E4 => p.1 + p.2) '' (tsupport φ ×ˢ tsupport ψ)) :=
      (hφ.isCompact.prod hψ.isCompact).image (continuous_fst.add continuous_snd)
    refine IsCompact.of_isClosed_subset hs (isClosed_tsupport χ) ?_
    refine closure_minimal ?_ hs.isClosed
    intro x hx
    change χ x ≠ 0 at hx
    by_contra hout
    apply hx
    unfold χ
    rw [SchwartzMap.convolution_apply]
    change (∫ y : E4, φ y * ψ (x - y)) = 0
    have hzero (y : E4) : φ y * ψ (x - y) = 0 := by
      by_contra hy
      exact hout ⟨(y, x - y),
        ⟨subset_tsupport φ (left_ne_zero_of_mul hy),
          subset_tsupport ψ (right_ne_zero_of_mul hy)⟩,
        add_sub_cancel y x⟩
    simp only [hzero, integral_zero]
  · intro x
    unfold χ
    rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
    change (𝓕 φ) x * (𝓕 ψ) x = ((K x * L x : ℝ) : ℂ)
    rw [hK x, hL x, Complex.ofReal_mul]

theorem realBand.pow {K : E4 → ℝ} (h : realBand K) (m : ℕ) (hm : 0 < m) :
    realBand (fun x => K x ^ m) := by
  change 1 ≤ m at hm
  induction m, hm using Nat.le_induction with
  | base => simpa only [pow_one] using h
  | succ n _ ih => simpa only [pow_succ] using ih.mul h

theorem realBand.smooth {K : E4 → ℝ} (h : realBand K) :
    ∃ C : ℝ, 0 < C ∧ SmoothDecay 1 C K := by
  obtain ⟨θ, _, hθ⟩ := h
  obtain ⟨C, hC, hs⟩ := smooth_scale θ
  have hk : kernel θ = K := by
    funext x
    simp only [kernel, hθ x, Complex.ofReal_re]
  have ht : scaledTest θ θ 1 := by
    intro k
    rw [one_smul]
  refine ⟨C, hC, ?_⟩
  rw [← hk]
  exact hs 1 le_rfl θ ht

end BallRigidity

end

end
