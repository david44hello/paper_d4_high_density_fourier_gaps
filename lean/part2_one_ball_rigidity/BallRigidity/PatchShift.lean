-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Bands

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

private theorem patch_fourier (f : Probe4) (x : E4) :
    (𝓕 f) x = ∫ k : E4, phase k x * f k := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  simp only [phase, waveFactor, smul_eq_mul]

private theorem patch_phase_add (u v x : E4) :
    phase (u + v) x = phase u x * phase v x := by
  unfold phase waveFactor
  rw [inner_add_left, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem patch_phase_comm (u v : E4) :
    phase u v = phase v u := by
  unfold phase
  rw [real_inner_comm]

/-- Translating a frequency test multiplies its Fourier transform by the
corresponding phase and translates its support. -/
theorem band_shift (θ : Probe4) (hc : HasCompactSupport θ) (v : E4) :
    ∃ ψ : Probe4, HasCompactSupport ψ ∧
      (∀ k ∈ tsupport ψ, k-v ∈ tsupport θ) ∧ (∀ k, ψ k = θ (k-v)) ∧
      ∀ x, (𝓕 ψ) x = phase v x * (𝓕 θ) x := by
  let g : E4 → ℂ := fun k => θ (k - v)
  have htr : ContDiff ℝ ∞ (fun k : E4 => k - v) :=
    contDiff_id.sub contDiff_const
  have hg : ContDiff ℝ ∞ g := (θ.smooth ⊤).comp htr
  have hK : IsCompact ((fun k : E4 => k + v) '' tsupport θ) :=
    hc.isCompact.image (continuous_id.add continuous_const)
  have hs : tsupport g ⊆ (fun k : E4 => k + v) '' tsupport θ := by
    refine closure_minimal ?_ hK.isClosed
    intro k hk
    change θ (k - v) ≠ 0 at hk
    exact ⟨k - v, subset_tsupport θ hk, sub_add_cancel k v⟩
  have hcompact : HasCompactSupport g :=
    IsCompact.of_isClosed_subset hK (isClosed_tsupport g) hs
  let ψ : Probe4 :=
    HasCompactSupport.toSchwartzMap (f := g) hcompact hg
  have hψ (k : E4) : ψ k = θ (k - v) := rfl
  refine ⟨ψ, hcompact, ?_, hψ, ?_⟩
  · intro k hk
    obtain ⟨y, hy, rfl⟩ := hs hk
    simpa only [add_sub_cancel_right] using hy
  · intro x
    have hshift := integral_add_left_eq_self (μ := (volume : Measure E4))
      (fun k : E4 => phase k x * ψ k) v
    rw [patch_fourier ψ, patch_fourier θ, ← hshift, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    change phase (v + k) x * ψ (v + k) = phase v x * (phase k x * θ k)
    rw [patch_phase_add, hψ, add_sub_cancel_left, mul_assoc]

/-- Modulation followed by subtraction realizes a Fourier difference
without enlarging the support of the test. -/
theorem band_diff (θ : Probe4) (hc : HasCompactSupport θ) (r : E4) :
    ∃ ψ : Probe4, HasCompactSupport ψ ∧ tsupport ψ ⊆ tsupport θ ∧
      ∀ x : E4, (𝓕 ψ) x = (𝓕 θ) (x-r) - (𝓕 θ) x := by
  let m : E4 → ℂ := fun k => phase (-r) k
  have hm : ContDiff ℝ ∞ m := by
    have hi : ContDiff ℝ ∞ (fun k : E4 => ⟪-r, k⟫_ℝ) :=
      (innerSL ℝ (-r)).contDiff
    have hp : ContDiff ℝ ∞ (fun k : E4 => -2 * π * ⟪-r, k⟫_ℝ) :=
      contDiff_const.mul hi
    have hz : ContDiff ℝ ∞
        (fun k : E4 => ((-2 * π * ⟪-r, k⟫_ℝ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hp
    unfold m phase waveFactor
    exact (hz.mul contDiff_const).cexp
  have hk : HasCompactSupport (m * (θ : E4 → ℂ)) := hc.mul_left
  let φ : Probe4 :=
    HasCompactSupport.toSchwartzMap hk (hm.mul (θ.smooth ⊤))
  have hshift (x : E4) : (𝓕 φ) x = (𝓕 θ) (x - r) := by
    rw [patch_fourier φ, patch_fourier θ]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    change phase k x * (phase (-r) k * θ k) = phase k (x - r) * θ k
    rw [sub_eq_add_neg, patch_phase_comm k (x + -r), patch_phase_add,
      patch_phase_comm x k, mul_assoc]
  let ψ : Probe4 := φ - θ
  have hs : tsupport ψ ⊆ tsupport θ := by
    refine closure_minimal ?_ (isClosed_tsupport θ)
    intro k h
    change m k * θ k - θ k ≠ 0 at h
    apply subset_tsupport θ
    change θ k ≠ 0
    intro hz
    apply h
    rw [hz, mul_zero, sub_self]
  have hcompact : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport ψ) hs
  refine ⟨ψ, hcompact, hs, ?_⟩
  intro x
  unfold ψ
  rw [FourierTransform.fourier_sub]
  change (𝓕 φ) x - (𝓕 θ) x = _
  rw [hshift x]

end BallRigidity

end

end
