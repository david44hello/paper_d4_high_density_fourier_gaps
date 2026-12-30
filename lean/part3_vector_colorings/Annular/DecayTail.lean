-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.DecayBound

/-!
# Uniform tails for rapidly decreasing tests

The tests only need to be continuous and satisfy one pointwise decay estimate.
On the complement of a ball, reserve one factor of decay for the tail and
integrate the remaining power uniformly.
-/

@[expose] public section
noncomputable section
namespace Annular

open MeasureTheory Metric Filter
open scoped ENNReal Topology SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] {f : V → E} {σ : Measure V}

/-- A continuous test with decay of order eight. No derivative bounds are required. -/
def Rapid (f : V → E) : Prop :=
  Continuous f ∧ ∃ A : ℝ, ∀ x, (1 + ‖x‖) ^ 8 * ‖f x‖ ≤ A

theorem Rapid.of_le_div (hf : Continuous f) {A : ℝ}
    (h : ∀ x, ‖f x‖ ≤ A / (1 + ‖x‖) ^ 8) : Rapid f :=
  ⟨hf, A, fun x => (le_div_iff₀' (by positivity)).mp (h x)⟩

theorem schwartz_pow_mul_norm_le [NormedSpace ℝ E] (f : 𝓢(V, E)) (n : ℕ) :
    ∃ A : ℝ, ∀ x, (1 + ‖x‖) ^ n * ‖f x‖ ≤ A := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n, 0)) le_rfl le_rfl f
  simp only [norm_iteratedFDeriv_zero] at h
  exact ⟨_, h⟩

theorem rapid_schwartz [NormedSpace ℝ E] (f : 𝓢(V, E)) : Rapid ⇑f :=
  ⟨f.continuous, schwartz_pow_mul_norm_le f 8⟩

/-- This bound is uniform in both the measure and the test. For polynomial
local mass growth of degree `k`, use decay of order `8 + k`. -/
theorem uniform_tail_bound_of_polynomial (E : Type*) [NormedAddCommGroup E]
    (C A : ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ : Measure V,
      (∀ y, σ (ball y 1) ≤ ENNReal.ofReal (C * (1 + ‖y‖) ^ k)) →
      ∀ f : V → E, AEStronglyMeasurable f σ →
        (∀ x, (1 + ‖x‖) ^ (8 + k) * ‖f x‖ ≤ A) →
        Integrable f σ ∧ ∀ R : ℝ, 0 ≤ R →
          (∫ x in (ball (0 : V) R)ᶜ, ‖f x‖ ∂σ) ≤ B / (1 + R) := by
  obtain ⟨D, hD, hw⟩ := uniform_integral_inv_pow_of_polynomial C k 7 (by norm_num)
  refine ⟨|A| * D, by positivity, fun σ hσ f hm hf => ?_⟩
  obtain ⟨hi, hb⟩ := hw σ hσ
  let g (x : V) := |A| * ((1 + ‖x‖) ^ (7 + k))⁻¹
  have hg : Integrable g σ := hi.const_mul _
  have hle (x : V) (R : ℝ) (h : R ≤ ‖x‖) : (1 + R) * ‖f x‖ ≤ g x := by
    refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl h) (norm_nonneg (f x))).trans ?_
    unfold g
    rw [← div_eq_mul_inv, le_div_iff₀' (by positivity), ← mul_assoc, ← pow_succ,
      show 7 + k + 1 = 8 + k by omega]
    exact (hf x).trans (le_abs_self _)
  have hint : Integrable f σ := hg.mono' hm (Eventually.of_forall fun x => by
    simpa using hle x 0 (norm_nonneg _))
  refine ⟨hint, fun R hR => ?_⟩
  rw [le_div_iff₀' (by positivity), ← integral_const_mul]
  calc
    _ ≤ ∫ x in (ball (0 : V) R)ᶜ, g x ∂σ := by
      refine setIntegral_mono_on (hint.norm.const_mul _).integrableOn hg.integrableOn
        measurableSet_ball.compl fun x hx => hle x R ?_
      simpa using hx
    _ ≤ ∫ x, g x ∂σ := setIntegral_le_integral hg (Eventually.of_forall fun x => by
      change 0 ≤ |A| * ((1 + ‖x‖) ^ (7 + k))⁻¹
      positivity)
    _ ≤ _ := by
      unfold g
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg A)

/-- A common bound for the integral outside the open ball, including the sphere. -/
theorem Rapid.tail_bound (hf : Rapid f) (C : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ : Measure V, (∀ y, σ (ball y 1) ≤ ENNReal.ofReal C) →
      Integrable f σ ∧ ∀ R : ℝ, 0 ≤ R →
        (∫ x in (ball (0 : V) R)ᶜ, ‖f x‖ ∂σ) ≤ B / (1 + R) := by
  obtain ⟨hc, A, hA⟩ := hf
  obtain ⟨B, hB, h⟩ := uniform_tail_bound_of_polynomial E C A 0
  exact ⟨B, hB, fun σ hσ => h σ (by simpa using hσ) f hc.aestronglyMeasurable hA⟩

theorem Rapid.integrable (hf : Rapid f) (hσ : PhysicalBound σ) : Integrable f σ := by
  obtain ⟨C, hC⟩ := hσ
  obtain ⟨_, _, h⟩ := hf.tail_bound C
  exact (h σ hC).1

theorem PhysicalBound.integrable_schwartz [NormedSpace ℝ E] (hσ : PhysicalBound σ)
    (f : 𝓢(V, E)) : Integrable ⇑f σ :=
  (rapid_schwartz f).integrable hσ

/-- A single radius works for all measures and tests satisfying the two estimates. -/
theorem uniform_tail_of_polynomial (E : Type*) [NormedAddCommGroup E]
    (C A : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ σ : Measure V,
      (∀ y, σ (ball y 1) ≤ ENNReal.ofReal (C * (1 + ‖y‖) ^ k)) →
      ∀ f : V → E, AEStronglyMeasurable f σ →
        (∀ x, (1 + ‖x‖) ^ (8 + k) * ‖f x‖ ≤ A) →
        (∫ x in (ball (0 : V) R)ᶜ, ‖f x‖ ∂σ) < ε := by
  obtain ⟨B, _, h⟩ := uniform_tail_bound_of_polynomial E C A k
  have ht : Tendsto (fun R : ℝ => B / (1 + R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  filter_upwards [eventually_ge_atTop 0, ht.eventually (gt_mem_nhds hε)]
    with R hR hlt σ hσ f hm hf
  exact ((h σ hσ f hm hf).2 R hR).trans_lt hlt

/-- A single radius suffices simultaneously for all measures with the given bound. -/
theorem Rapid.uniform_tail (hf : Rapid f) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ σ : Measure V, (∀ y, σ (ball y 1) ≤ ENNReal.ofReal C) →
      (∫ x in (ball (0 : V) R)ᶜ, ‖f x‖ ∂σ) < ε := by
  obtain ⟨hc, A, hA⟩ := hf
  filter_upwards [uniform_tail_of_polynomial E C A 0 hε] with R hR σ hσ
  exact hR σ (by simpa using hσ) f hc.aestronglyMeasurable hA

theorem Rapid.tendstoUniformly_tail (hf : Rapid f) {ι : Type*} {μ : ι → Measure V}
    {C : ℝ} (hμ : ∀ i y, μ i (ball y 1) ≤ ENNReal.ofReal C) :
    TendstoUniformly (fun (R : ℝ) i => ∫ x in (ball (0 : V) R)ᶜ, ‖f x‖ ∂μ i)
      (fun _ => 0) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hf.uniform_tail C hε] with R hR i
  rw [dist_zero_left, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hR (μ i) (hμ i)

end Annular
