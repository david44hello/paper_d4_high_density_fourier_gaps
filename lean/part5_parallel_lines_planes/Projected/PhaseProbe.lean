-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Detection
import all Projected.HarmonicTest

/-!
# Detecting a wave on the first row harmonic
Version 1.00. Part IV, §10. Translate to the row origin and dilate the vertical
test so that the normalized fiber evaluation equals the phase pairing.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line FourierTransform MeasureTheory
open scoped InnerProductSpace SchwartzMap

set_option autoImplicit false

private theorem dilate_phase_test {k : ℝ} (hk : 0 < k) {φ : Test} (hφ : HasCompactSupport φ) :
    ∃ h : Test, HasCompactSupport h ∧ (∀ y ∈ tsupport h, y / k ∈ tsupport φ) ∧
      ∀ j : ℤ, (𝓕 h) ((j : ℝ) / k) = (k : ℂ) * (𝓕 φ) (j : ℝ) := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 k⁻¹ (inv_ne_zero hk.ne'))
  let h := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ
  have he (x : ℝ) : e x = x / k := by
    change k⁻¹ * x = _
    rw [mul_comm, ← div_eq_mul_inv]
  refine ⟨h, hφ.comp_homeomorph e.toHomeomorph, ?_, fun j => ?_⟩
  · intro y hy
    rw [← he]
    exact tsupport_comp_subset_preimage φ e.continuous hy
  have hh (x : ℝ) : h x = φ (x / k) := congrArg φ (he x)
  have hscale (p : ℝ → ℂ) : (∫ x : ℝ, p (x / k)) = (k : ℂ) * ∫ x : ℝ, p x := by
    simpa only [abs_of_pos hk, Complex.real_smul] using Measure.integral_comp_div p k
  rw [SchwartzMap.fourier_coe h, SchwartzMap.fourier_coe φ,
    Real.fourier_eq', Real.fourier_eq', ← hscale]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hh, Real.inner_apply, div_mul_eq_mul_div, mul_div_assoc]

namespace FiberRows
variable {X : Config} {D : Mixed X} {z : Label} (G : FiberRows X (D.fiber z) D.a D.q D.M)

private theorem phase_eval_sum {g h φ : Test} (hg : g G.α = 1)
    (hz : ∀ n : ℤ, n ≠ 1 → g ((n : ℝ) * G.α) = 0)
    (hh : ∀ j : ℤ, (𝓕 h) ((j : ℝ) / G.k) = (G.k : ℂ) * (𝓕 φ) (j : ℝ)) :
    HasSum (fun j : ℤ => G.phase j * (𝓕 φ) (j : ℝ))
      (D.eval G.u (G.τ • G.u 1) g h z) := by
  let e := (Equiv.prodComm ℤ ℤ).trans G.e
  have hs := e.hasSum_iff.mpr (D.eval_sum G.axes (G.τ • G.u 1) g h z)
  have hrows : HasSum (fun j : ℤ => (D.q : ℂ) * (G.phase j * (𝓕 φ) (j : ℝ)))
      ((D.q : ℂ) * D.eval G.u (G.τ • G.u 1) g h z) := by
    refine hs.prod_fiberwise fun j => ?_
    have hrow := comb_sampling G.pos 1 g hz (G.t j)
    have hp : Complex.exp (-2 * Real.pi * Complex.I * (G.t j : ℂ) * (1 : ℤ) * (G.α : ℂ)) =
        G.phase j := by
      rw [phase, verticalPhase]
      congr 1
      push_cast
      ring
    rw [hp, Int.cast_one, one_mul, hg, mul_one] at hrow
    have hmass : (D.q : ℂ) * (G.phase j * (𝓕 φ) (j : ℝ)) =
        (G.α : ℂ) * G.phase j * (𝓕 h) ((j : ℝ) / G.k) := by
      rw [hh, ← congrArg Complex.ofReal G.density, Complex.ofReal_mul, mul_mul_mul_comm]
    rw [hmass]
    simpa [e, Function.comp_def, planarValue, inner_sub_right, G.first, G.second,
      real_inner_smul_right, ↓orthonormal_iff_ite.mp G.axes.1] using
      hrow.mul_right ((𝓕 h) ((j : ℝ) / G.k))
  simpa only [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr D.data.pos.ne')] using
    hrows.mul_left (D.q : ℂ)⁻¹

/-- Every wave of the first row phase is detected by a product test in any
prescribed neighborhood of its horizontal frequency. -/
theorem phase_probe {t : ℝ} (ht : Wave G.phase t) (ε : ℝ) (hε : 0 < ε) :
    ∃ p g h, NearTest G.u (synth G.u G.α (G.k * t)) ε g h ∧ D.eval G.u p g h z ≠ 0 := by
  have ho : IsOpen {x : ℝ × ℝ |
      dist (synth G.u x.1 (G.k * x.2)) (synth G.u G.α (G.k * t)) < ε} :=
    isOpen_lt (by unfold synth; fun_prop) continuous_const
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho (G.α, t) (by simpa using hε)
  rw [← ball_prod_same, Real.ball_eq_Ioo t] at hsub
  obtain ⟨g, hg, hgs, hg1, hz⟩ := normal_window G.pos 1 (U := Metric.ball G.α r)
    Metric.isOpen_ball (by simpa using Metric.mem_ball_self (x := G.α) hr)
  rw [Int.cast_one, one_mul] at hg1
  obtain ⟨φ, hφ, hφs, hn⟩ := ht r hr
  obtain ⟨h, hh, hhs, hF⟩ := dilate_phase_test G.kpos hφ
  refine ⟨G.τ • G.u 1, g, h, ⟨hg, hh, ?_⟩, ?_⟩
  · intro x hx y hy
    have hm := @hsub (x, y / G.k) ⟨hgs hx, hφs (hhs y hy)⟩
    simpa only [Set.mem_ofPred_eq, mul_div_cancel₀ _ G.kpos.ne'] using hm
  · intro hzero
    exact hn (hzero ▸ G.phase_eval_sum hg1 hz hF)

end FiberRows
end Projected
