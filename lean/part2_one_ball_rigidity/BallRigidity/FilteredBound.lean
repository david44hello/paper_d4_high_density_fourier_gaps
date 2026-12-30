-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Filtered
public import BallRigidity.GapShift

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace

private theorem filtered_hasSum_norm {ι : Type} {u : ι → ℂ} {z : ℂ}
    (hu : HasSum u z) (hp : ∀ i, ‖u i‖ = (u i).re) :
    HasSum (fun i => ‖u i‖) z.re := by
  have ht : Tendsto (fun s : Finset ι => ∑ i ∈ s, u i)
      atTop (𝓝 z) := hu
  have hfin (s : Finset ι) :
      (∑ i ∈ s, u i).re = ∑ i ∈ s, ‖u i‖ := by
    simp only [hp]
    exact map_sum Complex.reCLM u s
  change Tendsto (fun s : Finset ι => ∑ i ∈ s, ‖u i‖)
    atTop (𝓝 z.re)
  simpa only [Function.comp_def, hfin] using
    (Complex.continuous_re.tendsto z).comp ht

theorem filtered_bound {h δ A : ℝ} {g : 𝓢(ℝ, ℂ)} (hr : Ramp h A g)
    {X : Config} (hg : Gap X δ) (v : E4) (β : ℝ) (θ : 𝓢(E4, ℂ))
    (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ Metric.ball (0:E4) (1-δ))
    (h0 : θ 0 = 1) (hp : ∀ x, ‖(𝓕 θ) x‖ = ((𝓕 θ) x).re)
    (F : Finset X.Site) : (∑ i ∈ F, ‖filtered v β g θ (X.pos i)‖) ≤ A/2 := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast <;> ring
  have hbound (t : ℝ) :
      (∑ i ∈ F, ‖(𝓕 θ) (X.pos i - t • v)‖) ≤ 1 / 2 := by
    have hsum : HasSum (fun i : X.Site => (𝓕 θ) (X.pos i - t • v))
        ((1 / 2 : ℂ) * θ 0) := by
      simp only [sub_eq_add_neg]
      exact (hg.translate (-(t • v))) θ hc hs
    have hn := filtered_hasSum_norm hsum (fun i => hp (X.pos i - t • v))
    rw [h0, mul_one, hhalf, Complex.ofReal_re] at hn
    rw [← hn.tsum_eq]
    exact hn.summable.sum_le_tsum F (fun i _ => norm_nonneg _)
  let K (i : X.Site) (t : ℝ) : ℂ :=
    (𝓕 g) t * waveFactor (-β * t) * (𝓕 θ) (X.pos i - t • v)
  have hK : ∀ i ∈ F, Integrable (fun t : ℝ => ‖K i t‖) volume :=
    fun i _ => (filtered_integrable v β g θ (X.pos i)).norm
  have hgi : Integrable (fun t : ℝ => ‖(𝓕 g) t‖) volume :=
    ((𝓕 g).integrable (μ := volume)).norm
  calc
    (∑ i ∈ F, ‖filtered v β g θ (X.pos i)‖)
        ≤ ∑ i ∈ F, ∫ t : ℝ, ‖K i t‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [filtered_eq]
          exact norm_integral_le_integral_norm (K i)
    _ = ∫ t : ℝ, ∑ i ∈ F, ‖K i t‖ :=
      (integral_finsetSum F hK).symm
    _ ≤ ∫ t : ℝ, ‖(𝓕 g) t‖ * (1 / 2 : ℝ) := by
      refine integral_mono (integrable_finsetSum F hK) (hgi.mul_const (1 / 2)) ?_
      intro t
      change (∑ i ∈ F, ‖K i t‖) ≤ ‖(𝓕 g) t‖ * (1 / 2)
      simp only [K, norm_mul, waveFactor_norm, mul_one]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hbound t) (norm_nonneg _)
    _ ≤ A / 2 := by
      rw [integral_mul_const, ← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right hr.2.2.2.1 (by norm_num)

end BallRigidity

end

end
