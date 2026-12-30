-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.RootEstimate
public import BallRigidity.ScaleChoice

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- The remaining estimate on a normalized lattice deformation. The
scale grows with decreasing error, so constants here must be uniform. -/
def UniformStrain : Prop :=
  ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N),
    let S := (2:ℝ)^N
    0 < e → e ≤ a → 0 ≤ δ → δ ≤ e → 10 ≤ S → S⁻¹^2 ≤ e → e*S ≤ a →
    ∃ (θ : 𝓢(E4, ℂ)) (A : Tensor), ProbeAt S⁻¹ θ ∧
      StrainEstimate D S⁻¹ (C * e^2 * S * ((N:ℝ)+1)^4) θ A

theorem bound_from_scales (hk : Kissing) (h : UniformStrain)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ {e δ : ℝ} {X : Config}, 0 < e → e ≤ a → HasError X e →
      0 ≤ δ → Gap X δ → 1 ≤ 12*(δ/e) + ε := by
  obtain ⟨C, a, hC, ha, hu⟩ := h
  obtain ⟨b, hb, hn⟩ := normalize hk
  let η := min (min 1 a) (ε/60)
  have hη : 0 < η := lt_min (lt_min zero_lt_one ha) (by positivity)
  have hη' : η ≤ ε/60 := min_le_right _ _
  have hηa : η ≤ a := (min_le_left _ _).trans (min_le_right _ _)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨d, hd, hs⟩ := scale_choice hC hη
  refine ⟨min (min a b) d, lt_min (lt_min ha hb) hd, ?_⟩
  intro e δ X he he' herr hδ hg
  obtain ⟨⟨hea, heb⟩, hed⟩ := (show (e ≤ a ∧ e ≤ b) ∧ e ≤ d by
    simpa only [le_min_iff] using he')
  rw [← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ he]
  by_cases hde : δ ≤ e
  · obtain ⟨N, hN, hsmall, hsq, hrest⟩ := hs e he hed
    let S := (2:ℝ)^N
    have hS : 0 < S := by positivity
    have hδS : δ ≤ S⁻¹ := by
      rw [← one_div, le_div_iff₀ hS]
      exact (mul_le_mul_of_nonneg_right hde hS.le).trans (hsmall.trans hη1)
    let f := e - min (η*e) (e/2)
    have hf : 0 ≤ f := sub_nonneg.mpr ((min_le_right _ _).trans (by linarith))
    have hfe : f < e := sub_lt_self e (lt_min (by positivity) (by positivity))
    have hfl : e - η*e ≤ f := sub_le_sub_left (min_le_left _ _) _
    obtain ⟨D⟩ := hn e δ f X he heb hf hfe herr hg N
    obtain ⟨θ, A, hp, hA⟩ := hu D he hea hδ hde hN
      (hsq.trans (mul_le_of_le_one_left he.le hη1)) (hsmall.trans hηa)
    have h1 : S⁻¹ ≤ 1/10 := by rw [one_div]; exact inv_anti₀ (by norm_num) hN
    have hh := root_estimate D (inv_pos.mpr hS) h1 hδ hδS hp hA
    change f < 12*δ + 12*S⁻¹^2 + 47*(C*e^2*S*((N:ℝ)+1)^4) at hh
    change S⁻¹^2 ≤ η*e at hsq
    change C*e^2*S*((N:ℝ)+1)^4 ≤ η*e at hrest
    linarith only [hh, hfl, hsq, hrest, mul_le_mul_of_nonneg_right hη' he.le]
  · linarith [mul_pos he hε]

theorem ratio_of_strain (hk : Kissing) (h : UniformStrain) : RatioBound := by
  intro X e δ γ he ht herr hδ hg hlim
  by_contra! hγ
  let ε := (1-12*γ)/2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨a, ha, ha'⟩ := bound_from_scales hk h hε
  have hseq : 1 ≤ 12*γ + ε := by
    apply ge_of_tendsto ((hlim.const_mul 12).add_const ε)
    filter_upwards [ht.eventually (gt_mem_nhds ha)] with n hn
    exact ha' (he n) hn.le (herr n) (hδ n) (hg n)
  unfold ε at hseq
  linarith

end BallRigidity
