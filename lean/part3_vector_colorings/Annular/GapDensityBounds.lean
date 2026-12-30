-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Decay
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Uniform bounds on sums over translated configurations

The counting measure sums Dirac masses over occurrences, including repeated positions.
A common unit-ball bound gives a common tail estimate for rapidly decreasing tests.
Applying the estimate at radius zero bounds the entire Gaussian row.
-/

@[expose] public section
noncomputable section

namespace Annular

open FourierGaps MeasureTheory Metric Filter
open scoped ENNReal Topology

variable {X : Config}

/-- The counting measure after adding `t` to each position. -/
def translatedOccurrences (X : Config) (t : V) : Measure V :=
  Measure.sum fun i : X.Site => Measure.dirac (X.pos i + t)

theorem translatedOccurrences_ball (X : Config) (t y : V) (r : ℝ) :
    translatedOccurrences X t (ball y r) = ((X.translate (t - y)).window r).card := by
  let s : Finset X.Site := (X.translate (t - y)).window r
  have hm (i : X.Site) : i ∈ s ↔ X.pos i + t ∈ ball y r := by
    rw [mem_ball, dist_eq_norm, add_sub_assoc]
    exact Config.mem_window (X := X.translate (t - y)) (i := i) (r := r)
  rw [translatedOccurrences, Measure.sum_apply _ measurableSet_ball, tsum_eq_sum (s := s)]
  · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) (fun i hi => by
      rw [Measure.dirac_apply, Set.indicator_of_mem ((hm i).mp hi), Pi.one_apply])]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  · intro i hi
    rw [Measure.dirac_apply, Set.indicator_of_notMem (mt (hm i).mpr hi)]

theorem translatedOccurrences_ball_le {N : ℕ}
    (hN : ∀ t : V, ((X.translate t).window 1).card ≤ N) (t y : V) :
    translatedOccurrences X t (ball y 1) ≤ ENNReal.ofReal N := by
  rw [translatedOccurrences_ball, ENNReal.ofReal_natCast]
  exact_mod_cast hN (t - y)

theorem translatedOccurrences_physicalBound (ht : X.TranslationBounded) (t : V) :
    PhysicalBound (translatedOccurrences X t) := by
  obtain ⟨N, hN⟩ := ht
  exact ⟨N, translatedOccurrences_ball_le hN t⟩

variable {E : Type*} [NormedAddCommGroup E] {f : V → E}

/-- Absolute summability and a quantitative tail bound, uniform in the translation
and in all configurations with the same bound on unit-ball counts. The tail includes
occurrences on the boundary sphere. -/
theorem Rapid.translated_tail_bound (hf : Rapid f) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : Config, (∀ t : V, ((X.translate t).window 1).card ≤ N) →
      ∀ (t : V) (R : ℝ), 0 ≤ R →
        Summable (fun i : X.Site => if R ≤ ‖X.pos i + t‖ then ‖f (X.pos i + t)‖ else 0) ∧
        (∑' i : X.Site, if R ≤ ‖X.pos i + t‖ then ‖f (X.pos i + t)‖ else 0) ≤ B / (1 + R) := by
  obtain ⟨B, hB, hb⟩ := hf.tail_bound N
  refine ⟨B, hB, fun X hN t R hR => ?_⟩
  obtain ⟨hi, htail⟩ := hb (translatedOccurrences X t) (translatedOccurrences_ball_le hN t)
  have hs : HasSum (fun i : X.Site => if R ≤ ‖X.pos i + t‖ then ‖f (X.pos i + t)‖ else 0)
      (∫ x in (ball (0 : V) R)ᶜ, ‖f x‖ ∂translatedOccurrences X t) := by
    have hm := hi.norm.indicator (measurableSet_ball (x := (0 : V)) (ε := R)).compl
    unfold translatedOccurrences at hm ⊢
    rw [← integral_indicator measurableSet_ball.compl]
    simpa only [integral_dirac, Set.indicator,
      Set.mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hasSum_integral_measure hm
  exact ⟨hs.summable, hs.tsum_eq.trans_le (htail R hR)⟩

/-- A common truncation radius suffices for all translates. -/
theorem Rapid.translated_tail (hf : Rapid f) (ht : X.TranslationBounded)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ t : V,
      Summable (fun i : X.Site => if R ≤ ‖X.pos i + t‖ then ‖f (X.pos i + t)‖ else 0) ∧
      (∑' i : X.Site, if R ≤ ‖X.pos i + t‖ then ‖f (X.pos i + t)‖ else 0) < ε := by
  obtain ⟨N, hN⟩ := ht
  obtain ⟨B, _, hb⟩ := hf.translated_tail_bound N
  have hlim : Tendsto (fun R : ℝ => B / (1 + R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  filter_upwards [eventually_ge_atTop 0, hlim.eventually_lt_const hε] with R hR hsmall t
  exact ⟨(hb X hN t R hR).1, (hb X hN t R hR).2.trans_lt hsmall⟩

/-- A finite sum approximates the full sum whenever it retains all translated occurrences
in a sufficiently large ball. The radius works for every shift and every choice of
additional occurrences. -/
theorem Rapid.translated_sum_approx (hf : Rapid f) (ht : X.TranslationBounded)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (t : V) (s : Finset X.Site),
      (∀ i, ‖X.pos i + t‖ < R → i ∈ s) →
      ∀ a : E, HasSum (fun i : X.Site => f (X.pos i + t)) a →
        ‖a - ∑ i ∈ s, f (X.pos i + t)‖ < ε := by
  classical
  filter_upwards [hf.translated_tail ht hε] with R hR t s hs a ha
  let g (i : X.Site) := if i ∈ s then f (X.pos i + t) else 0
  have hg : HasSum g (∑ i ∈ s, f (X.pos i + t)) := by
    rw [Finset.sum_congr rfl (g := g) (fun i hi => (ite_eq_left hi).symm)]
    exact hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right hi
  refine lt_of_le_of_lt ((ha.sub hg).norm_le_of_bounded (hR t).1.hasSum ?_) (hR t).2
  intro i
  by_cases hi : i ∈ s
  · simp only [g, ite_eq_left hi, sub_self, norm_zero]
    split <;> positivity
  · simp [g, hi, le_of_not_gt (mt (hs i) hi)]

/-- The sum of norms on each translate converges and is bounded independently of the shift. -/
theorem Rapid.translated_sum_bound (hf : Rapid f) (ht : X.TranslationBounded) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : V, Summable (fun i : X.Site => ‖f (X.pos i + t)‖) ∧
      (∑' i : X.Site, ‖f (X.pos i + t)‖) ≤ B := by
  obtain ⟨N, hN⟩ := ht
  obtain ⟨B, hB, hb⟩ := hf.translated_tail_bound N
  exact ⟨B, hB, fun t => by simpa using hb X hN t 0 le_rfl⟩

/-- Positive Gaussian parameters give the decay required by the translated sum bound. -/
theorem rapid_gaussian {a : ℝ} (ha : 0 < a) :
    Rapid (fun x : V => Real.exp (-a * ‖x‖ ^ 2)) := by
  exact rapid_schwartz (D4GaussianOptimality.gaussianSchwartzReal a ha)

/-- Bound the complete row at any center, keeping all occurrences. -/
theorem gaussian_row_bound (ht : X.TranslationBounded) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : V,
      Summable (fun i : X.Site => Real.exp (-a * ‖X.pos i - y‖ ^ 2)) ∧
      (∑' i : X.Site, Real.exp (-a * ‖X.pos i - y‖ ^ 2)) ≤ B := by
  obtain ⟨B, hB, hb⟩ := (rapid_gaussian ha).translated_sum_bound ht
  exact ⟨B, hB, fun y => by
    simpa only [sub_eq_add_neg, Real.norm_of_nonneg (Real.exp_pos _).le] using hb (-y)⟩

/-- The same bound applies to every finite window, including empty ones. -/
theorem finiteEnergy_uniform_bound (ht : X.TranslationBounded) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, X.finiteEnergy a r ≤ B := by
  classical
  obtain ⟨B, hB, hb⟩ := gaussian_row_bound ht ha
  refine ⟨B, hB, fun r => ?_⟩
  let s := X.window r
  have hrow (i : X.Site) :
      (∑ j ∈ s.erase i, Real.exp (-a * ‖X.pos j - X.pos i‖ ^ 2)) ≤ B :=
    ((hb (X.pos i)).1.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)).trans (hb (X.pos i)).2
  unfold Config.finiteEnergy
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := s) fun i _ => hrow i)
    (by positivity)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  by_cases hs : s.card = 0
  · change (s.card : ℝ)⁻¹ * s.card * B ≤ B
    simpa [hs] using hB
  · rw [inv_mul_cancel₀ (by exact_mod_cast hs : (s.card : ℝ) ≠ 0), one_mul]

/-- Translation boundedness alone ensures finite Gaussian energy at every positive parameter. -/
theorem energy_ne_top_of_translationBounded (ht : X.TranslationBounded) :
    ∀ a : ℝ, 0 < a → X.energy a ≠ ∞ := by
  intro a ha
  obtain ⟨B, _, hb⟩ := finiteEnergy_uniform_bound ht ha
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B))
  unfold Config.energy
  exact (liminf_le_liminf (Eventually.of_forall fun r => ENNReal.ofReal_mono (hb r))).trans_eq
    (tendsto_const_nhds (x := ENNReal.ofReal B)).liminf_eq

end Annular
