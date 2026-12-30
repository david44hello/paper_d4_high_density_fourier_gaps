-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Probes
public import Annular.EvenTest
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# A normalized anchor for local detection

Modulation puts a point of strict positivity of the physical kernel at the
origin. Compressing the frequency support then enlarges the region of
positivity, preserving both the gap condition and the value at zero.
-/

@[expose] public section
noncomputable section

namespace Annular

open MeasureTheory FourierTransform Real Metric
open scoped InnerProductSpace SchwartzMap ContDiff Topology

namespace EvenReduction.LowPass

/-- Modulate a low-pass test and compress its support by a factor `a ≥ 1`. -/
theorem rescale {f : 𝓢(V, ℂ)} (hf : LowPass f) (t : V) {a : ℝ} (ha : 1 ≤ a) :
    ∃ g : 𝓢(V, ℂ), LowPass g ∧
      ∀ x : V, ((𝓕 g) x).re = (a ^ 4)⁻¹ * ((𝓕 f) (a⁻¹ • x + t)).re := by
  have ha' : 0 < a := by linarith
  let m (ξ : V) := Complex.exp ((↑(-2 * π * ⟪ξ, t⟫_ℝ) * Complex.I))
  have hm : ContDiff ℝ ∞ m := by
    have hi : ContDiff ℝ ∞ (fun ξ : V => -2 * π * ⟪ξ, t⟫_ℝ) :=
      contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)
    exact ((Complex.ofRealCLM.contDiff.comp hi).mul (contDiff_const (c := Complex.I))).cexp
  let q (ξ : V) := m ξ * f ξ
  have hqc : HasCompactSupport q := hf.compact.mul_left
  have hqs : tsupport q ⊆ ball 0 1 := tsupport_mul_subset_right.trans hf.support
  let d (ξ : V) := a • ξ
  have hd : ContDiff ℝ ∞ d := by unfold d; fun_prop
  have hc : HasCompactSupport (q ∘ d) :=
    hqc.comp_homeomorph (Homeomorph.smul (isUnit_iff_ne_zero.mpr ha'.ne').unit)
  let g := hc.toSchwartzMap ((hm.mul (f.smooth ⊤)).comp hd)
  have hs : tsupport g ⊆ ball 0 1 := by
    intro ξ hξ
    have h := hqs (tsupport_comp_subset_preimage q hd.continuous hξ)
    change a • ξ ∈ ball (0 : V) 1 at h
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ha'.le] at h
    rw [mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) ha) h
  have h0 : g 0 = 1 := by
    change m (a • (0 : V)) * f (a • 0) = _
    simp [m, hf.normalized]
  have he (x : V) : (𝓕 g) x = (a ^ 4)⁻¹ • (𝓕 f) (a⁻¹ • x + t) := by
    change 𝓕 (q ∘ d) x = (a ^ 4)⁻¹ • 𝓕 (⇑f) (a⁻¹ • x + t)
    have hdim : a ^ 4 = a ^ Module.finrank ℝ V := by rw [finrank_euclideanSpace_fin]
    rw [Real.fourier_eq', Real.fourier_eq', hdim,
      ← Measure.integral_comp_smul_of_nonneg volume _ a (hR := ha'.le)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun ξ => ?_
    have hinner : ⟪a • ξ, a⁻¹ • x⟫_ℝ = ⟪ξ, x⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ ha'.ne']
    simp only [Function.comp_apply, d, q, m, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
      inner_add_right, hinner]
    congr 2
    push_cast
    ring
  have hre (x : V) : ((𝓕 g) x).re = (a ^ 4)⁻¹ * ((𝓕 f) (a⁻¹ • x + t)).re := by
    rw [he, Complex.real_smul, Complex.re_ofReal_mul]
  refine ⟨g, ⟨hc, hs, h0, fun x => ?_⟩, hre⟩
  rw [hre]
  exact mul_nonneg (by positivity) (hf.nonneg _)

/-- A positive neighborhood expands to cover the closed ball of radius three. -/
theorem exists_anchor {f : 𝓢(V, ℂ)} (hf : LowPass f) :
    ∃ p : Probe, Anchor p ∧ p.test 0 = 1 := by
  obtain ⟨t, ht⟩ := hf.exists_pos
  obtain ⟨c, hc, hct⟩ := exists_between ht
  have hopen : IsOpen {x : V | c < ((𝓕 f) x).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (𝓕 f).continuous)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hopen t hct
  obtain ⟨a, ha⟩ := exists_gt (max 1 (3 / δ))
  obtain ⟨ha₁, haδ⟩ := max_lt_iff.mp ha
  have ha₀ : 0 < a := by linarith
  obtain ⟨g, hg, he⟩ := hf.rescale t ha₁.le
  refine ⟨⟨g, hg.compact, hg.support⟩, ⟨hg.nonneg, (a ^ 4)⁻¹ * c, by positivity, ?_⟩,
    hg.normalized⟩
  intro x hx
  change _ ≤ ((𝓕 g) x).re
  rw [he]
  refine mul_le_mul_of_nonneg_left (le_of_lt (hb ?_)) (by positivity)
  rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ ha₀]
  exact hx.trans_lt ((div_lt_iff₀ hδ).mp haδ)

end EvenReduction.LowPass

/-- The low-pass construction yields a normalized anchor probe. -/
theorem exists_normalized_anchor : ∃ p : Probe, Anchor p ∧ p.test 0 = 1 := by
  obtain ⟨_, hf⟩ := lowPassExists
  exact hf.exists_anchor

theorem exists_anchor : ∃ p : Probe, Anchor p := by
  obtain ⟨p, hp, _⟩ := exists_normalized_anchor
  exact ⟨p, hp⟩

end Annular
