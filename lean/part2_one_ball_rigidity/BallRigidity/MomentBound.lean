-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Ramp

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Phase of an occurrence relative to a unit reciprocal vector. -/
def phase (v x : E4) : ℂ := waveFactor ⟪v,x⟫_ℝ

theorem phase_norm (v x : E4) : ‖phase v x‖ = 1 := waveFactor_norm _

theorem partial_bound {ι : Type} {f : ι → ℂ} {A : ℝ}
    (h : ∀ F : Finset ι, (∑ i ∈ F, ‖f i‖) ≤ A) :
    Summable f ∧ ‖∑' i, f i‖ ≤ A := by
  have hs : Summable f := .of_norm (summable_of_sum_le (fun _ => norm_nonneg _) h)
  refine ⟨hs, le_of_tendsto hs.hasSum.norm ?_⟩
  exact Eventually.of_forall fun F => (norm_sum_le _ _).trans (h F)

/-- Positivity and the exact zero-frequency identity bound the total mass
of a twisted nonnegative probe by one half. -/
theorem phase_mass {X : Config} {δ : ℝ} (hg : Gap X δ) (v : E4) (θ : 𝓢(E4, ℂ))
    (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ Metric.ball (0:E4) (1-δ))
    (h0 : θ 0 = 1) (hp : ∀ x, ‖(𝓕 θ) x‖ = ((𝓕 θ) x).re) :
    Summable (fun i : X.Site => phase v (X.pos i) * (𝓕 θ) (X.pos i)) ∧
    ‖∑' i : X.Site, phase v (X.pos i) * (𝓕 θ) (X.pos i)‖ ≤ 1/2 := by
  have hz := hg θ hc hs
  rw [h0, mul_one] at hz
  have ht : Tendsto (fun F : Finset X.Site => ∑ i ∈ F, (𝓕 θ) (X.pos i))
      atTop (𝓝 (1/2 : ℂ)) := hz
  apply partial_bound
  intro F
  have hreal := (Complex.continuous_re.tendsto _).comp ht
  have he : ((1/2:ℂ)).re = (1/2:ℝ) := by norm_num
  rw [he] at hreal
  apply ge_of_tendsto hreal
  filter_upwards [eventually_ge_atTop F] with G hG
  change _ ≤ (∑ i ∈ G, (𝓕 θ) (X.pos i)).re
  have hsum (u : X.Site → ℂ) : (∑ i ∈ G, u i).re = ∑ i ∈ G, (u i).re :=
    map_sum Complex.reCLM u G
  rw [hsum]
  simp only [norm_mul, phase_norm, one_mul, ← hp]
  exact Finset.sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => norm_nonneg _)

/-- Summing the multiplier identity gives a bound of β/2 plus
10h times the loss of phase alignment. The application matches the
multipliers on the portion of the probe support outside the gap. -/
theorem moment_estimate {ι : Type} {a b m z : ι → ℂ} {A h β : ℝ}
    (ha : Summable a) (ha' : ‖∑' i, a i‖ ≤ 1/2)
    (hb : ∀ F : Finset ι, (∑ i ∈ F, ‖b i‖) ≤ A/2)
    (hz : HasSum z 0)
    (hid : ∀ i, z i = ((A-β : ℝ) : ℂ) * a i - m i - b i)
    (hA : A ≤ 10*h) (hβ : 0 ≤ β) :
    Summable m ∧ -(∑' i, m i).re ≤ β/2 + 10*h*(1/2 - (∑' i, a i).re) := by
  obtain ⟨hs, ht⟩ := partial_bound hb
  have hm : HasSum m (((A-β : ℝ) : ℂ) * (∑' i, a i) - (∑' i, b i) - 0) := by
    have he : m = (fun i => ((A-β : ℝ) : ℂ) * a i - b i - z i) := by
      funext i
      rw [hid]
      ring
    rw [he]
    exact ((ha.hasSum.mul_left _).sub hs.hasSum).sub hz
  refine ⟨hm.summable, ?_⟩
  rw [hm.tsum_eq, sub_zero, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hr := (Complex.re_le_norm _).trans ha'
  have hb' := (Complex.re_le_norm _).trans ht
  linarith only [hb', mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left hr hβ]

end BallRigidity
