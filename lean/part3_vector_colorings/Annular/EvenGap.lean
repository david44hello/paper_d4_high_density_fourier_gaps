-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.EvenPacking
public import Annular.Foundation.Reference
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Evaluating a unit gap on a low-pass test

Modulation and an orthogonal change of variables give the sum at every translate
of a configuration, in every orientation. The arguments here apply to any normalized
test whose Fourier transform has nonnegative real part.
-/

@[expose] public section
noncomputable section

namespace Annular.EvenReduction

open FourierGaps Real MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap ENNReal ContDiff

variable {X : Config} {f : 𝓢(V, ℂ)}

/-- Modulation in frequency translates the physical argument. -/
theorem gap_shift (hg : X.UnitGap) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Metric.ball 0 1) (t : V) :
    HasSum (fun i : X.Site => (𝓕 f) (X.pos i + t)) ((1 / 2 : ℂ) * f 0) := by
  let a : V → ℂ := fun ξ => Complex.exp ((↑(-2 * π * ⟪ξ, t⟫_ℝ) * Complex.I))
  have ha : ContDiff ℝ ∞ a := by
    have hi : ContDiff ℝ ∞ (fun ξ : V => -2 * π * ⟪ξ, t⟫_ℝ) :=
      contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)
    have hr := Complex.ofRealCLM.contDiff.comp hi
    exact (hr.mul (contDiff_const (c := Complex.I))).cexp
  have hc' : HasCompactSupport (fun ξ => a ξ * f ξ) := hc.mul_left
  let g := hc'.toSchwartzMap (ha.mul (f.smooth ⊤))
  have hs' : tsupport g ⊆ Metric.ball 0 1 := tsupport_mul_subset_right.trans hs
  have h0 : g 0 = f 0 := by
    change a 0 * f 0 = _
    simp [a]
  have he (x : V) : (𝓕 g) x = (𝓕 f) (x + t) := by
    change 𝓕 (fun ξ => a ξ * f ξ) x = 𝓕 (⇑f) (x + t)
    rw [Real.fourier_eq', Real.fourier_eq']
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun ξ => ?_
    simp only [a, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, inner_add_right]
    congr 2
    push_cast
    ring
  have heval := hg g hc' hs'
  simp_rw [he, h0] at heval
  exact heval

/-- Orthogonal maps preserve the frequency ball and the value of a test at zero. -/
theorem gap_isometry (hg : X.UnitGap) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Metric.ball 0 1) (A : V ≃ₗᵢ[ℝ] V) (t : V) :
    HasSum (fun i : X.Site => (𝓕 f) (A (X.pos i) + t)) ((1 / 2 : ℂ) * f 0) := by
  have hc' : HasCompactSupport (⇑f ∘ A) := hc.comp_homeomorph A.toHomeomorph
  let g := hc'.toSchwartzMap ((f.smooth ⊤).comp A.toContinuousLinearEquiv.contDiff)
  have hs' : tsupport g ⊆ Metric.ball 0 1 := by
    intro x hx
    have hx' := hs (tsupport_comp_subset_preimage (⇑f) A.continuous hx)
    simpa [Metric.mem_ball] using hx'
  have h0 : g 0 = f 0 := congrArg f (map_zero A)
  have he (x : V) : (𝓕 g) x = (𝓕 f) (A x) :=
    Real.fourier_comp_linearIsometry A (⇑f) x
  have heval := gap_shift (f := g) hg hc' hs' (A.symm t)
  simp_rw [he, map_add, A.apply_symm_apply, h0] at heval
  exact heval

/-- A single frequency test. Only the real part of its Fourier transform is needed.
The normalization at zero gives mass one by inversion. -/
structure LowPass (f : 𝓢(V, ℂ)) : Prop where
  compact : HasCompactSupport f
  support : tsupport f ⊆ Metric.ball 0 1
  normalized : f 0 = 1
  nonneg : ∀ x : V, 0 ≤ ((𝓕 f) x).re

namespace LowPass

theorem sum (hf : LowPass f) (hg : X.UnitGap) (t : V) :
    HasSum (fun i : X.Site => ((𝓕 f) (X.pos i + t)).re) (1 / 2) := by
  have h := Complex.hasSum_re (gap_shift hg hf.compact hf.support t)
  simpa [hf.normalized] using h

theorem sum_isometry (hf : LowPass f) (hg : X.UnitGap) (A : V ≃ₗᵢ[ℝ] V) (t : V) :
    HasSum (fun i : X.Site => ((𝓕 f) (A (X.pos i) + t)).re) (1 / 2) := by
  have h := Complex.hasSum_re (gap_isometry hg hf.compact hf.support A t)
  simpa [hf.normalized] using h

theorem integral (hf : LowPass f) : (∫ x : V, ((𝓕 f) x).re) = 1 := by
  have hinv : 𝓕⁻ (𝓕 f) = f := fourierInv_fourier_eq f
  have he := congrArg (fun g : 𝓢(V, ℂ) => g 0) hinv
  change (𝓕⁻ (𝓕 f)) 0 = f 0 at he
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', hf.normalized] at he
  have he' : (∫ x : V, (𝓕 f) x) = 1 := by simpa using he
  change (∫ x : V, Complex.reCLM ((𝓕 f) x)) = 1
  rw [Complex.reCLM.integral_comp_comm (𝓕 f).integrable, he']
  rfl

theorem nonempty (hf : LowPass f) (hg : X.UnitGap) : Nonempty X.Site := by
  by_contra h
  have : IsEmpty X.Site := not_nonempty_iff.mp h
  have he := (hf.sum hg 0).tsum_eq
  simp at he

/-- Integrate the constant sum on a packing set. Its translates are disjoint,
so the sum of the integrals on those translates is at most the total mass.
This avoids needing an asymptotic density theorem for a unit-gap configuration. -/
theorem packingBound (hf : LowPass f) (hg : X.UnitGap) : PackingBound X := by
  intro U hm _ hp
  have : Countable X.Site := X.countable
  let k : V → ℝ≥0∞ := fun x => ENNReal.ofReal ((𝓕 f) x).re
  have hk : Measurable k :=
    (Complex.continuous_re.comp (𝓕 f).continuous).measurable.ennreal_ofReal
  have hmass : (∫⁻ x, k x) = 1 := by
    have hfi : Integrable (fun x => ((𝓕 f) x).re) := (𝓕 f).integrable.re
    exact (ofReal_integral_eq_lintegral_ofReal hfi
      (Filter.Eventually.of_forall hf.nonneg)).symm.trans (by rw [hf.integral, ENNReal.ofReal_one])
  have hs (t : V) : ∑' i, k (X.pos i + t) = ENNReal.ofReal (1 / 2) := by
    rw [← (hf.sum hg t).tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun i => hf.nonneg (X.pos i + t)) (hf.sum hg t).summable]
  let F : X.Site → Set V := fun i => (fun x => X.pos i + x) '' U
  have hmeas (i : X.Site) : MeasurableSet (F i) := by
    unfold F
    rw [Set.image_add_left]
    exact hm.preimage (by fun_prop)
  have hle : ENNReal.ofReal (1 / 2) * volume U ≤ 1 := by
    calc
      _ = ∫⁻ t in U, ∑' i, k (X.pos i + t) := by simp_rw [hs, setLIntegral_const]
      _ = ∑' i, ∫⁻ t in U, k (X.pos i + t) :=
        lintegral_tsum (fun i => (hk.comp (measurable_const.add measurable_id)).aemeasurable)
      _ = ∑' i, ∫⁻ t in F i, k t := by
        refine tsum_congr fun i => ?_
        exact (measurePreserving_add_left volume (X.pos i)).setLIntegral_comp_emb
          (measurableEmbedding_addLeft _) k U
      _ = ∫⁻ t in ⋃ i, F i, k t := (lintegral_iUnion hmeas hp k).symm
      _ ≤ 1 := (setLIntegral_le_lintegral _ _).trans_eq hmass
  have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_one, ← measureReal_def] at hreal
  linarith

theorem exists_pos (hf : LowPass f) : ∃ x : V, 0 < ((𝓕 f) x).re := by
  by_contra! hn
  have hz (x : V) : ((𝓕 f) x).re = 0 := le_antisymm (hn x) (hf.nonneg x)
  have hm := hf.integral
  simp [hz] at hm

/-- Inclusion of the occurrences of one unit-gap configuration into an isometric
copy of another is onto. Translate a point of strict positivity to any proposed
hole, then compare finite subsums with the common sum. -/
theorem no_holes (hf : LowPass f) {Y : Config} (hx : X.UnitGap) (hy : Y.UnitGap)
    (A : V ≃ₗᵢ[ℝ] V) (t : V) (e : X.Site → Y.Site) (he : Function.Injective e)
    (hp : ∀ i, X.pos i = A (Y.pos (e i)) + t) : Function.Surjective e := by
  classical
  intro j
  by_contra hj
  obtain ⟨x, hpos⟩ := hf.exists_pos
  let w := x - A (Y.pos j)
  let k : Y.Site → ℝ := fun y => ((𝓕 f) (A (Y.pos y) + w)).re
  have hk : HasSum k (1 / 2) := hf.sum_isometry hy A w
  have hkj : 0 < k j := by simpa [k, w] using hpos
  have hsub : HasSum (fun i => k (e i)) (1 / 2) := by
    have hs := hf.sum hx (w - t)
    simp_rw [hp, add_assoc, add_sub_cancel] at hs
    exact hs
  have hle : (1 / 2 : ℝ) ≤ 1 / 2 - k j := by
    refine hasSum_le_of_sum_le hsub fun s => ?_
    have hnot : j ∉ s.image e := fun hm => hj (by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      exact ⟨i, hi⟩)
    have h := sum_le_hasSum (insert j (s.image e)) (fun y _ => hf.nonneg _) hk
    rw [Finset.sum_insert hnot, Finset.sum_image he.injOn] at h
    linarith
  linarith

end LowPass
end Annular.EvenReduction
