-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Ramp
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace

private theorem filtered_waveFactor_mul (s t : ℝ) :
    waveFactor s * waveFactor t = waveFactor (s + t) := by
  unfold waveFactor
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem filtered_phase (v x k : E4) (β t : ℝ) :
    waveFactor ⟪k, x⟫_ℝ * waveFactor ⟪t, -(β + ⟪k, v⟫_ℝ)⟫_ℝ =
      waveFactor (-β * t) * waveFactor ⟪k, x - t • v⟫_ℝ := by
  rw [filtered_waveFactor_mul, filtered_waveFactor_mul]
  apply congrArg waveFactor
  rw [Real.inner_apply, inner_sub_right, inner_smul_right]
  ring

private theorem filtered_inversion (g : 𝓢(ℝ, ℂ)) (z : ℝ) :
    g z = ∫ t : ℝ, waveFactor ⟪t, -z⟫_ℝ * (𝓕 g) t := by
  have he : 𝓕⁻ (𝓕 g) = g := FourierTransform.fourierInv_fourier_eq g
  have h := congrArg (fun φ : 𝓢(ℝ, ℂ) => φ z) he
  change (𝓕 (𝓕 g)) (-z) = g z at h
  rw [SchwartzMap.fourier_coe (𝓕 g), Real.fourier_eq'] at h
  simpa only [waveFactor, smul_eq_mul] using h.symm

/-- The joint kernel has norm equal to the product of the two
Schwartz norms, giving both Fubini and integrability of the outer integral. -/
private theorem filtered_fubini (v : E4) (β : ℝ) (g : 𝓢(ℝ, ℂ))
    (θ : 𝓢(E4, ℂ)) (x : E4) :
    filtered v β g θ x =
      (∫ t : ℝ, (𝓕 g) t * waveFactor (-β * t) * (𝓕 θ) (x - t • v)) ∧
    Integrable (fun t : ℝ =>
      (𝓕 g) t * waveFactor (-β * t) * (𝓕 θ) (x - t • v)) volume := by
  let G : 𝓢(ℝ, ℂ) := 𝓕 g
  let F : ℝ → E4 → ℂ := fun t k =>
    G t * waveFactor (-β * t) * (waveFactor ⟪k, x - t • v⟫_ℝ * θ k)
  have hnorm (t : ℝ) (k : E4) :
      ‖F t k‖ = ‖G t‖ * ‖θ k‖ := by
    simp only [F, norm_mul, waveFactor_norm, mul_one, one_mul]
  have hcont : Continuous (Function.uncurry F) := by
    have hβ : Continuous (fun p : ℝ × E4 => waveFactor (-β * p.1)) := by
      unfold waveFactor
      fun_prop
    have hx : Continuous (fun p : ℝ × E4 =>
        waveFactor ⟪p.2, x - p.1 • v⟫_ℝ) := by
      unfold waveFactor
      fun_prop
    dsimp only [Function.uncurry, F]
    exact ((G.continuous.comp continuous_fst).mul hβ).mul
      (hx.mul (θ.continuous.comp continuous_snd))
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    rw [integrable_prod_iff hcont.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun t => ?_
      have ht : Continuous (fun k : E4 => (t, k)) := by fun_prop
      have hFt : Continuous (F t) := hcont.comp ht
      change Integrable (F t) volume
      exact ((θ.integrable (μ := volume)).norm.const_mul ‖G t‖).mono'
        hFt.aestronglyMeasurable
        (Eventually.of_forall fun k => (hnorm t k).le)
    · change Integrable (fun t : ℝ => ∫ k : E4, ‖F t k‖) volume
      simp_rw [hnorm, integral_const_mul]
      exact (G.integrable (μ := volume)).norm.mul_const _
  have hθ (t : ℝ) :
      (∫ k : E4, F t k) =
        G t * waveFactor (-β * t) * (𝓕 θ) (x - t • v) := by
    simp only [F, integral_const_mul, SchwartzMap.fourier_coe θ,
      Real.fourier_eq', waveFactor, smul_eq_mul]
  have hk (k : E4) :
      waveFactor ⟪k, x⟫_ℝ * g (β + ⟪k, v⟫_ℝ) * θ k =
        ∫ t : ℝ, F t k := by
    rw [filtered_inversion g, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [F]
    rw [← mul_assoc (waveFactor ⟪k, x⟫_ℝ) (waveFactor ⟪t, -(β + ⟪k, v⟫_ℝ)⟫_ℝ) (G t),
      filtered_phase v x k β t]
    change (waveFactor (-β * t) * waveFactor ⟪k, x - t • v⟫_ℝ) *
      G t * θ k = _
    ac_rfl
  constructor
  · calc
      filtered v β g θ x = ∫ k : E4, ∫ t : ℝ, F t k := by
        unfold filtered
        exact integral_congr_ae (Eventually.of_forall hk)
      _ = ∫ t : ℝ, ∫ k : E4, F t k :=
        (integral_integral_swap hF).symm
      _ = _ := integral_congr_ae (Eventually.of_forall hθ)
  · exact hF.integral_prod_left.congr (Eventually.of_forall hθ)

theorem filtered_eq (v : E4) (β : ℝ) (g : 𝓢(ℝ, ℂ)) (θ : 𝓢(E4, ℂ)) (x : E4) :
    filtered v β g θ x =
    ∫ t : ℝ, (𝓕 g) t * waveFactor (-β*t) * (𝓕 θ) (x - t • v) :=
  (filtered_fubini v β g θ x).1

theorem filtered_integrable (v : E4) (β : ℝ) (g : 𝓢(ℝ, ℂ)) (θ : 𝓢(E4, ℂ)) (x : E4) :
    Integrable (fun t : ℝ => (𝓕 g) t * waveFactor (-β*t) * (𝓕 θ) (x - t • v)) volume :=
  (filtered_fubini v β g θ x).2

end BallRigidity

end

end
