-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Foundation.Statistics
public import Annular.AnchorTest
public import Annular.AnchorAverage

/-!
# Local counts from an anchor probe

If adding `v` puts a family of occurrences within radius two of zero, adding
any `x` in the unit ball about `v` puts it within radius three. The weighted
average thus controls the square of its cardinality. This includes the
translated unit windows and the entire half-open origin cube.

When the discrepancy vanishes identically, polynomial growth of the unit
counts suffices to prove a uniform bound without assuming one in advance.
-/

@[expose] public section
noncomputable section

namespace Annular.Anchor

open FourierGaps FourierTransform MeasureTheory Metric
open scoped SchwartzMap

variable {p : Probe} {Y : Config}

/-- Compare a finite subsum with the real part of the convergent full sum.
The occurrence labels need not have distinct positions. -/
theorem count_le (hp : Anchor p) {c : ℝ}
    (hc : ∀ z : V, ‖z‖ ≤ 3 → c ≤ ((𝓕 p.test) z).re) {x : V}
    (hs : Summable (fun i : Y.Site => (𝓕 p.test) (Y.pos i + x)))
    (s : Finset Y.Site) (h : ∀ i ∈ s, ‖Y.pos i + x‖ ≤ 3) :
    (s.card : ℝ) * c ≤ ‖p.value Y x‖ + ‖(1 / 2 : ℂ) * p.test 0‖ := by
  let F (i : Y.Site) := (𝓕 p.test) (Y.pos i + x)
  have hsum : HasSum (fun i => (F i).re) (∑' i, F i).re := Complex.hasSum_re hs.hasSum
  calc
    _ = ∑ _i ∈ s, c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, (F i).re := Finset.sum_le_sum fun i hi => hc (Y.pos i + x) (h i hi)
    _ ≤ (∑' i, F i).re := sum_le_hasSum s (fun i _ => hp.1 (Y.pos i + x)) hsum
    _ ≤ ‖∑' i, F i‖ := Complex.re_le_norm _
    _ = ‖p.value Y x + (1 / 2 : ℂ) * p.test 0‖ := by rw [Probe.value, sub_add_cancel]
    _ ≤ _ := norm_add_le _ _

private theorem square_bound {n c u m D R Z : ℝ} (hn : 0 ≤ n) (hc : 0 < c)
    (hD : 0 ≤ D) (hR : 1 ≤ R) (hZ : 0 ≤ Z)
    (h : n * c ≤ u + m) (hu : u ^ 2 ≤ D * R * Z) :
    n ^ 2 ≤ 2 * (D + m ^ 2) / c ^ 2 * R * (1 + Z) := by
  have hr : 1 ≤ R * (1 + Z) := one_le_mul_of_one_le_of_one_le hR (by linarith)
  have hu' : u ^ 2 ≤ D * (R * (1 + Z)) := by
    rw [← mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg hD (zero_le_one.trans hR)))
  have hm := le_mul_of_one_le_right (sq_nonneg m) hr
  calc
    _ = (n * c) ^ 2 / c ^ 2 := by rw [mul_pow, mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ (2 * (u ^ 2 + m ^ 2)) / c ^ 2 :=
      div_le_div_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) h 2).trans add_sq_le) (by positivity)
    _ ≤ (2 * (D * (R * (1 + Z)) + m ^ 2 * (R * (1 + Z)))) / c ^ 2 := by
      gcongr
    _ = _ := by ring

/-- A common constant controls all finite families in translated closed
balls of radius two. It depends only on the probe. -/
theorem finite_sq_bound (hp : Anchor p) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : Config, Y.TranslationBounded → ∀ (v : V) (s : Finset Y.Site),
      (∀ i ∈ s, ‖Y.pos i + v‖ ≤ 2) →
      (s.card : ℝ) ^ 2 ≤ C * (1 + ‖v‖) ^ 8 * (1 + p.average Y) := by
  obtain ⟨c, hc, hl⟩ := hp.2
  let D := 2 ^ 8 * (volume.real (ball (0 : V) 1))⁻¹
  have hv : 0 < volume.real (ball (0 : V) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2 * (D + ‖(1 / 2 : ℂ) * p.test 0‖ ^ 2) / c ^ 2, by positivity,
    fun Y hY v s hs => ?_⟩
  obtain ⟨x, hx, hu⟩ := p.exists_near_le_average hY v
  apply square_bound (Nat.cast_nonneg _) hc hD.le (one_le_pow₀ (by simp)) (p.average_nonneg Y)
    _ hu
  refine hp.count_le hl (p.summable_of_translationBounded hY x) s fun i hi => ?_
  rw [mem_ball, dist_eq_norm] at hx
  calc
    ‖Y.pos i + x‖ = ‖Y.pos i + v + (x - v)‖ := by rw [add_assoc, add_sub_cancel]
    _ ≤ ‖Y.pos i + v‖ + ‖x - v‖ := norm_add_le _ _
    _ ≤ 3 := by linarith [hs i hi]

/-- The weighted discrepancy controls the square of each translated unit count. -/
theorem window_sq_bound (hp : Anchor p) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : Config, Y.TranslationBounded → ∀ v : V,
      (((Y.translate v).window 1).card : ℝ) ^ 2 ≤
        C * (1 + ‖v‖) ^ 8 * (1 + p.average Y) := by
  obtain ⟨C, hC, hb⟩ := hp.finite_sq_bound
  refine ⟨C, hC, fun Y hY v => hb Y hY v ((Y.translate v).window 1) ?_⟩
  intro i hi
  have h : ‖Y.pos i + v‖ < 1 :=
    (Config.mem_window (X := Y.translate v) (i := i) (r := 1)).mp hi
  linarith

/-- A common bound on averages gives a common polynomial count bound of
degree four, even when the individual translation bounds vary. -/
theorem window_bound_of_average_le (hp : Anchor p) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : Config, Y.TranslationBounded → p.average Y ≤ A → ∀ v : V,
      (((Y.translate v).window 1).card : ℝ) ≤ C * (1 + ‖v‖) ^ 4 := by
  obtain ⟨C, hC, hb⟩ := hp.window_sq_bound
  refine ⟨Real.sqrt (C * (1 + |A|)), by positivity, fun Y hY hA v => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_right_comm]
  exact (hb Y hY v).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (hA.trans (le_abs_self A))) (by positivity))

/-- The half-open origin cube lies in the closed ball of radius two
about zero. This bound keeps all sites on its included faces. -/
theorem translated_population_sq_bound (hp : Anchor p) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : Config, Y.TranslationBounded → ∀ v : V,
      ((Y.translate v).population : ℝ) ^ 2 ≤ C * (1 + ‖v‖) ^ 8 * (1 + p.average Y) := by
  obtain ⟨C, hC, hb⟩ := hp.finite_sq_bound
  refine ⟨C, hC, fun Y hY v => ?_⟩
  have hs : {i | (Y.translate v).pos i ∈ originCube}.Finite :=
    ((Y.translate v).finite 3).subset fun i hi =>
    lt_of_le_of_lt (originCube_norm hi) (by norm_num)
  rw [Config.population, Set.ncard_eq_toFinset_card _ hs]
  exact hb Y hY v hs.toFinset fun _ hi => originCube_norm (hs.mem_toFinset.mp hi)

theorem population_sq_bound (hp : Anchor p) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : Config, Y.TranslationBounded →
      (Y.population : ℝ) ^ 2 ≤ C * (1 + p.average Y) := by
  obtain ⟨C, hC, hb⟩ := hp.translated_population_sq_bound
  refine ⟨C, hC, fun Y hY => ?_⟩
  simpa [Config.population, Config.translate] using hb Y hY 0

/-- A single bound works for all configurations with vanishing discrepancy,
independently of the degree and constant of the initial polynomial estimate. -/
theorem uniform_count_of_zero (hp : Anchor p) :
    ∃ N : ℕ, ∀ (Y : Config) (C : ℝ) (k : ℕ),
      (∀ v : V, (((Y.translate v).window 1).card : ℝ) ≤ C * (1 + ‖v‖) ^ k) →
      (∀ x : V, p.value Y x = 0) → ∀ v : V, ((Y.translate v).window 1).card ≤ N := by
  obtain ⟨c, hc, hl⟩ := hp.2
  obtain ⟨N, hN⟩ := exists_nat_ge (‖(1 / 2 : ℂ) * p.test 0‖ / c)
  refine ⟨N, fun Y C k hY hz v => ?_⟩
  have h := hp.count_le hl (p.summable_of_polynomial hY v) ((Y.translate v).window 1)
    (fun i hi => by
      have hi' : ‖Y.pos i + v‖ < 1 :=
        (Config.mem_window (X := Y.translate v) (i := i) (r := 1)).mp hi
      linarith)
  rw [hz, norm_zero, zero_add] at h
  exact_mod_cast ((le_div_iff₀ hc).mpr h).trans hN

theorem translationBounded_of_zero (hp : Anchor p) {C : ℝ} {k : ℕ}
    (hY : ∀ v : V, (((Y.translate v).window 1).card : ℝ) ≤ C * (1 + ‖v‖) ^ k)
    (hz : ∀ x : V, p.value Y x = 0) : Y.TranslationBounded := by
  obtain ⟨N, hb⟩ := hp.uniform_count_of_zero
  exact ⟨N, hb Y C k hY hz⟩

end Annular.Anchor
