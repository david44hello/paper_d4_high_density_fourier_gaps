-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Foundation.LatticePoisson
public import Annular.Lift
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Horizontal Fourier testing for the annular lift

The vertical transform supplies two Schwartz tests. Translating the transform
of the second test modulates the test itself. Taking real parts leaves a
cosine, so the averaging step works for any finite measure.
-/

@[expose] public section
noncomputable section
namespace Annular

open D4GaussianOptimality FourierGaps Real MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap Topology

/-- The two horizontal Schwartz functions and their transforms obtained
by summing the vertical lattice families. -/
def VerticalTransform (g : Profiles) : Prop :=
  ∃ a b : 𝓢(V, ℂ),
    (∀ x : V, a x = ((F g (‖x‖ ^ 2) + 3 * J g (‖x‖ ^ 2) : ℝ) : ℂ)) ∧
    (∀ x : V, b x = ((F g (‖x‖ ^ 2) - J g (‖x‖ ^ 2) : ℝ) : ℂ)) ∧
    (∀ x : V, (𝓕 a) x = 2 * (vertical g x : ℂ)) ∧
    (∀ x : V, (𝓕 b) x = (2 / 3 : ℂ) * (remaining g x : ℂ))

variable {g : Profiles} {σ η : Measure V}

namespace VerticalTransform

/-- Pull a translation back through the Schwartz Fourier equivalence. -/
private def modulate (b : 𝓢(V, ℂ)) (y : V) : 𝓢(V, ℂ) :=
  𝓕⁻ (SchwartzMap.compSubConstCLM ℂ (-y) (𝓕 b))

private lemma fourier_modulate (b : 𝓢(V, ℂ)) (y x : V) :
    (𝓕 (modulate b y)) x = (𝓕 b) (x + y) := by
  rw [modulate, fourier_fourierInv_eq, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]

private lemma modulate_apply (b : 𝓢(V, ℂ)) (y x : V) :
    modulate b y x =
      Complex.exp (((-(2 * π * ⟪x, y⟫_ℝ) : ℝ) : ℂ) * Complex.I) * b x := by
  change (𝓕 (SchwartzMap.compSubConstCLM ℂ (-y) (𝓕 b))) (-x) = _
  rw [fourier_lattice_translate, inner_neg_right, real_inner_comm y]
  change _ * (𝓕⁻ (𝓕 b)) x = _
  rw [fourierInv_fourier_eq]
  congr 2
  push_cast
  ring

/-- Record integrability on both sides of a scaled real Fourier test.
The factor of one half comes from the normalization of the measure pair. -/
private lemma test_real (hp : FourierPair σ η) (f : 𝓢(V, ℂ)) (c : ℝ)
    (u v : V → ℝ) (hu : ∀ x, u x = c * ((𝓕 f) x).re)
    (hv : ∀ x, v x = c / 2 * (f x).re) :
    Integrable u σ ∧ Integrable v η ∧ (∫ x, u x ∂σ) = ∫ x, v x ∂η := by
  obtain ⟨hσ, hη, he⟩ := hp f
  rw [funext hu, funext hv]
  refine ⟨hσ.re.const_mul c, hη.re.const_mul (c / 2), ?_⟩
  have h₁ : (∫ x, ((𝓕 f) x).re ∂σ) = (∫ x, (𝓕 f) x ∂σ).re := integral_re hσ
  have h₂ : (∫ x, (f x).re ∂η) = (∫ x, f x ∂η).re := integral_re hη
  rw [integral_const_mul, integral_const_mul, h₁, h₂, he]
  norm_num [Complex.mul_re]
  ring

/-- Recover the two individual profiles as real linear combinations
of integrable Schwartz tests. -/
theorem integrable_profiles (ht : VerticalTransform g) (hp : FourierPair σ η) :
    Integrable (fun x : V => F g (‖x‖ ^ 2)) η ∧
    Integrable (fun x : V => J g (‖x‖ ^ 2)) η := by
  obtain ⟨a, b, ha, hb, -, -⟩ := ht
  have hA : Integrable (fun x => (a x).re) η := (hp a).2.1.re
  have hB : Integrable (fun x => (b x).re) η := (hp b).2.1.re
  constructor
  · refine ((hA.add (hB.const_mul 3)).div_const 4).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, ha, hb, Complex.ofReal_re]
    ring
  · refine ((hA.sub hB).div_const 4).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, ha, hb, Complex.ofReal_re]
    ring

/-- The origin term makes the first transform positive at zero. Its
translates detect neighborhoods of every point on both sides of the pair. -/
theorem locallyFinite (ht : VerticalTransform g) (hg : Magic g)
    (hs : ∀ x : V, Summable fun v : D4 => g.dual (‖x‖ ^ 2 + ‖(v : V)‖ ^ 2))
    (hp : FourierPair σ η) : IsLocallyFiniteMeasure σ ∧ IsLocallyFiniteMeasure η := by
  obtain ⟨a, _, -, -, hfa, -⟩ := ht
  have h0 : 1 ≤ vertical g 0 := by
    have h := (hs 0).le_tsum (⟨0, d4_zero_mem⟩ : D4)
      (fun v _ => hg.dual_sign _ (by positivity))
    simpa [vertical, hg.norm.2] using h
  have local_of_tests (ν : Measure V) (hν : ∀ f : 𝓢(V, ℂ), Integrable (⇑f) ν) :
      IsLocallyFiniteMeasure ν := by
    refine ⟨fun z => ?_⟩
    let f := SchwartzMap.compSubConstCLM ℂ z (𝓕 a)
    have hz : 1 < (f z).re := by
      simp [f, hfa, Complex.mul_re]
      linarith
    refine ⟨{x | 1 < (f x).re}, ?_, (hν f).re.measure_gt_lt_top zero_lt_one⟩
    exact (isOpen_lt continuous_const (Complex.continuous_re.comp f.continuous)).mem_nhds hz
  refine ⟨local_of_tests σ (fun f => ?_), local_of_tests η (fun f => (hp f).2.1)⟩
  simpa only [fourier_fourierInv_eq] using (hp (𝓕⁻ f)).1

/-- The unshifted family uses the inverse factor of two on the physical side. -/
theorem vertical_test (ht : VerticalTransform g) (hp : FourierPair σ η) :
    Integrable (vertical g) σ ∧
    Integrable (fun x : V => (F g (‖x‖ ^ 2) + 3 * J g (‖x‖ ^ 2)) / 4) η ∧
    (∫ x, vertical g x ∂σ) = ∫ x, (F g (‖x‖ ^ 2) + 3 * J g (‖x‖ ^ 2)) / 4 ∂η := by
  obtain ⟨a, _, ha, -, hfa, -⟩ := ht
  apply test_real hp a (1 / 2)
  · intro x
    simp [hfa, Complex.mul_re]
  · intro x
    rw [ha, Complex.ofReal_re]
    ring

private lemma remaining_eq {b : 𝓢(V, ℂ)}
    (hfb : ∀ x : V, (𝓕 b) x = (2 / 3 : ℂ) * (remaining g x : ℂ)) (x : V) :
    remaining g x = 3 / 2 * ((𝓕 b) x).re := by
  rw [hfb]
  norm_num [Complex.mul_re]
  ring

/-- The translated physical slice is tested by the modulated second function.
Its real part gives the cosine in cycles per unit length. -/
theorem translated_test (ht : VerticalTransform g) (hp : FourierPair σ η) (y : V) :
    Integrable (fun x => remaining g (x + y)) σ ∧
    Integrable (fun x => Real.cos (2 * π * ⟪x, y⟫_ℝ) *
      (3 * (F g (‖x‖ ^ 2) - J g (‖x‖ ^ 2)) / 4)) η ∧
    (∫ x, remaining g (x + y) ∂σ) =
      ∫ x, Real.cos (2 * π * ⟪x, y⟫_ℝ) * (3 * (F g (‖x‖ ^ 2) - J g (‖x‖ ^ 2)) / 4) ∂η := by
  obtain ⟨_, b, -, hb, -, hfb⟩ := ht
  apply test_real hp (modulate b y) (3 / 2)
  · intro x
    rw [fourier_modulate]
    exact remaining_eq hfb _
  · intro x
    rw [modulate_apply, hb, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring

/-- Averaging translated tests. The cosine is bounded by one, so the
frequency integral is absolutely convergent on the product. The physical
integrand is nonnegative, giving absolute convergence there as well. -/
theorem averaged_test (ht : VerticalTransform g) (hg : Magic g)
    (hs : ∀ x : V, Summable fun v : D4 => g.dual (‖x‖ ^ 2 + ‖(v : V)‖ ^ 2))
    (hp : FourierPair σ η) (μ : Measure V) [IsFiniteMeasure μ] :
    Integrable (fun p : V × V => remaining g (p.1 + p.2)) (σ.prod μ) ∧
    Integrable (fun y => ∫ x, remaining g (x + y) ∂σ) μ ∧
    (∀ x : V, Integrable (fun y => Real.cos (2 * π * ⟪x, y⟫_ℝ)) μ) ∧
    Integrable (fun x => (∫ y, Real.cos (2 * π * ⟪x, y⟫_ℝ) ∂μ) *
      (3 * (F g (‖x‖ ^ 2) - J g (‖x‖ ^ 2)) / 4)) η ∧
    (∫ y, ∫ x, remaining g (x + y) ∂σ ∂μ) =
      ∫ x, (∫ y, Real.cos (2 * π * ⟪x, y⟫_ℝ) ∂μ) *
        (3 * (F g (‖x‖ ^ 2) - J g (‖x‖ ^ 2)) / 4) ∂η := by
  obtain ⟨hσ, hη⟩ := ht.locallyFinite hg hs hp
  obtain ⟨hF, hJ⟩ := ht.integrable_profiles hp
  let d := fun x : V => 3 * (F g (‖x‖ ^ 2) - J g (‖x‖ ^ 2)) / 4
  let w := fun y x : V => Real.cos (2 * π * ⟪x, y⟫_ℝ) * d x
  have hd : Integrable d η := ((hF.sub hJ).const_mul 3).div_const 4
  have hw : Integrable (Function.uncurry w) (μ.prod η) := by
    change Integrable (fun z : V × V => Real.cos (2 * π * ⟪z.2, z.1⟫_ℝ) * d z.2) _
    refine (hd.comp_snd μ).bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun z => ?_)
    exact (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _)
  have he (y : V) : (∫ x, remaining g (x + y) ∂σ) = ∫ x, w y x ∂η :=
    (ht.translated_test hp y).2.2
  have hinner (x : V) : (∫ y, w y x ∂μ) = (∫ y, Real.cos (2 * π * ⟪x, y⟫_ℝ) ∂μ) * d x :=
    integral_mul_const _ _
  have hi : Integrable (fun y => ∫ x, remaining g (x + y) ∂σ) μ := by
    simp_rw [he]
    exact hw.integral_prod_left
  refine ⟨?_, hi, ?_, hw.integral_prod_right.congr (ae_of_all _ hinner), ?_⟩
  · have hc : Continuous (remaining g) := by
      obtain ⟨_, b, -, -, -, hfb⟩ := ht
      rw [funext (remaining_eq hfb)]
      exact continuous_const.mul (Complex.continuous_re.comp (𝓕 b).continuous)
    refine (integrable_prod_iff' (hc.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable).2
      ⟨ae_of_all _ fun y => (ht.translated_test hp y).1, ?_⟩
    have hnorm (x : V) : ‖remaining g x‖ = remaining g x :=
      Real.norm_of_nonneg (tsum_nonneg fun v => hg.dual_sign _ (by positivity))
    simpa only [Function.comp_apply, Pi.add_apply, hnorm] using hi
  · intro x
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => ?_)
    exact (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _)
  · simp_rw [he]
    rw [integral_integral_swap hw]
    exact integral_congr_ae (ae_of_all _ hinner)

end VerticalTransform

/-- The vertical transforms and summability of the checkerboard slice
give both horizontal identities of the lift. -/
theorem sliceSummation (hg : Magic g) (ht : VerticalTransform g)
    (hs : ∀ x : V, Summable fun v : D4 => g.dual (‖x‖ ^ 2 + ‖(v : V)‖ ^ 2)) :
    SliceSummation g := by
  intro σ η hp
  obtain ⟨hF, hJ⟩ := ht.integrable_profiles hp.transform
  obtain ⟨hv, -, hv_eq⟩ := ht.vertical_test hp.transform
  refine ⟨hF, hJ, hs, hv, hv_eq, ?_⟩
  intro μ hμ _
  obtain ⟨-, -, -, -, he⟩ := ht.averaged_test hg hs hp.transform μ
  exact he

end Annular
