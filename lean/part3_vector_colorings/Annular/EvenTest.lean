-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.EvenGap
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Fourier.Convolution

/-!
# A low-pass probability for the even-distance reduction

Square the Fourier transform of a real even smooth bump by convolving the bump
with itself. The convolution at the origin is the integral of the squared
bump, which is strictly positive. Normalizing there gives the required test.
-/

@[expose] public section
noncomputable section

namespace Annular

open MeasureTheory FourierTransform Real
open scoped InnerProductSpace SchwartzMap ComplexConjugate Convolution Pointwise

namespace EvenReduction

/-- A real even function has real Fourier transform. -/
theorem fourier_real_even (b : V → ℝ) (he : ∀ x, b (-x) = b x) (y : V) :
    conj (𝓕 (fun x => (b x : ℂ)) y) = 𝓕 (fun x => (b x : ℂ)) y := by
  rw [Real.fourier_eq', ← integral_conj]
  refine Eq.trans ?_ (integral_neg_eq_self _ volume)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    inner_neg_left, he]
  congr 2
  push_cast
  ring

/-- The two frequency supports add under convolution. -/
theorem convolution_support (ψ : 𝓢(V, ℂ))
    (hs : Function.support ψ ⊆ Metric.ball 0 (1 / 4)) :
    tsupport (SchwartzMap.convolution (.mul ℂ ℂ) ψ ψ) ⊆ Metric.closedBall 0 (1 / 2) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  change SchwartzMap.convolution (.mul ℂ ℂ) ψ ψ x ≠ 0 at hx
  rw [SchwartzMap.convolution_apply] at hx
  have hmem : x ∈ Function.support ψ + Function.support ψ :=
    support_convolution_subset (.mul ℂ ℂ) (μ := volume) hx
  obtain ⟨u, hu, v, hv, rfl⟩ := hmem
  have hu' := hs hu
  have hv' := hs hv
  rw [Metric.mem_ball, dist_zero_right] at hu' hv'
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_add_le _ _).trans (by linarith)

end EvenReduction

/-- Existence of one compactly supported frequency test inside the open unit
ball, normalized to one at zero, whose Fourier transform has nonnegative real part. -/
def LowPassExists : Prop := ∃ f : 𝓢(V, ℂ), EvenReduction.LowPass f

/-- A normalized convolution of an even bump with itself gives a low-pass test. -/
theorem lowPassExists : LowPassExists := by
  let b : ContDiffBump (0 : V) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hc : HasCompactSupport (fun x => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let ψ : 𝓢(V, ℂ) := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hψ (x : V) : ψ x = (b x : ℂ) := rfl
  have hs : Function.support ψ ⊆ Metric.ball 0 (1 / 4) := by
    intro x hx
    change x ∈ Metric.ball 0 b.rOut
    rw [← b.support_eq]
    exact fun hz => hx (by rw [hψ, hz, Complex.ofReal_zero])
  let C := ∫ x : V, b x * b x
  have hC : 0 < C := by
    have h0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    exact (b.continuous.mul b.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      b.hasCompactSupport.mul_right (fun x => mul_self_nonneg _) (x := 0) (by simp [h0])
  let q := SchwartzMap.convolution (.mul ℂ ℂ) ψ ψ
  have hq0 : q 0 = (C : ℂ) := by
    unfold q C
    rw [SchwartzMap.convolution_apply, convolution_mul, ← integral_complex_ofReal]
    simp only [zero_sub, hψ, b.neg, Complex.ofReal_mul]
  have hq : tsupport q ⊆ Metric.closedBall 0 (1 / 2) :=
    EvenReduction.convolution_support ψ hs
  let f : 𝓢(V, ℂ) := (C : ℂ)⁻¹ • q
  have hf : tsupport f ⊆ Metric.closedBall 0 (1 / 2) :=
    (tsupport_smul_subset_right (fun _ : V => (C : ℂ)⁻¹) q).trans hq
  refine ⟨f, ?_, hf.trans (Metric.closedBall_subset_ball (by norm_num)), ?_, ?_⟩
  · exact (isCompact_closedBall (0 : V) (1 / 2)).of_isClosed_subset (isClosed_tsupport _) hf
  · change (C : ℂ)⁻¹ * q 0 = 1
    rw [hq0, inv_mul_cancel₀ (by exact_mod_cast hC.ne')]
  · intro x
    have hr : conj ((𝓕 ψ) x) = (𝓕 ψ) x := EvenReduction.fourier_real_even _ b.neg x
    have he : (𝓕 q) x = (𝓕 ψ) x * conj ((𝓕 ψ) x) := by
      unfold q
      rw [SchwartzMap.fourier_convolution, hr]
      rfl
    unfold f
    rw [fourier_smul, smul_apply, he, smul_eq_mul, Complex.mul_conj,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.mpr hC.le) (Complex.normSq_nonneg _)

end Annular
