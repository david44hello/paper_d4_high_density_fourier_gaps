-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Transfer
public import Annular.Foundation.Reference
public import Annular.Decay
public import Annular.PairBound

/-!
# Restoring rows of rapidly decreasing tests

The fraction of centers in a boundary strip of fixed thickness tends to zero.
Uniform bounds on the tails of the remaining rows then give the full row sum
in the vague limit.
-/

@[expose] public section
noncomputable section
namespace Annular
open FourierGaps MeasureTheory Filter
open scoped Classical Topology ENNReal

namespace Restoration

variable {X : Config} {σ : Measure V}

/-- Each ordered pair of labels contributes, including self-pairs and
coincident labels. -/
lemma integral_frame (X : Config) (r : ℝ) (g : V → ℂ) :
    (∫ x, g x ∂framePairs X r) =
      ((X.window r).card : ℝ)⁻¹ •
        ∑ i ∈ X.window r, ∑ j ∈ X.window r, g (X.pos j - X.pos i) := by
  rw [framePairs, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun _ _ => integrable_finsetSum_measure.mpr
      fun _ _ => integrable_dirac (by finiteness))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]
  simp only [integral_dirac]

private lemma average_bound {ι : Type} (u : ι → ℂ) (c : ℂ) {s t : Finset ι}
    (hst : s ⊆ t) (ht : (t.card : ℝ) ≠ 0) {B ε : ℝ}
    (houter : ∀ i ∈ t, ‖u i - c‖ ≤ B) (hinner : ∀ i ∈ s, ‖u i - c‖ ≤ ε) :
    ‖(t.card : ℝ)⁻¹ • (∑ i ∈ t, u i) - c‖ ≤
      (1 - (s.card : ℝ) / t.card) * B + ((s.card : ℝ) / t.card) * ε := by
  have he : (t.card : ℝ)⁻¹ • (∑ i ∈ t, u i) - c =
      (t.card : ℝ)⁻¹ • ∑ i ∈ t, (u i - c) := by
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ ht]
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (t.card : ℝ)⁻¹ * (∑ i ∈ t, ‖u i - c‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (t.card : ℝ)⁻¹ * (∑ _ ∈ t \ s, B + ∑ _ ∈ s, ε) := by
      rw [← Finset.sum_sdiff hst]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (Finset.sum_le_sum fun i hi => houter i (Finset.mem_sdiff.mp hi).1)
        (Finset.sum_le_sum hinner)) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.sum_const, Finset.card_sdiff_of_subset hst,
        nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (Finset.card_le_card hst)]
      field_simp

/-- A fixed-width strip may have a larger row error, provided that error is
bounded independently of the frame. -/
theorem integral_sub_le_of_rows {r : ℕ → ℝ} {g : V → ℂ}
    (hr : Tendsto r atTop atTop) (hd : X.HalfDensity)
    (hv : Tendsto (fun n => ∫ x, g x ∂framePairs X (r n)) atTop (𝓝 (∫ x, g x ∂σ)))
    {R B ε : ℝ} (hR : 0 ≤ R) (c : ℂ)
    (houter : ∀ t : ℝ, ∀ i ∈ X.window t,
      ‖(∑ j ∈ X.window t, g (X.pos j - X.pos i)) - c‖ ≤ B)
    (hinner : ∀ t : ℝ, ∀ i ∈ X.window (t - R),
      ‖(∑ j ∈ X.window t, g (X.pos j - X.pos i)) - c‖ ≤ ε) :
    ‖(∫ x, g x ∂σ) - c‖ ≤ ε := by
  have hratio := (hd.count_ratio R).comp hr
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub hratio).mul_const B).add
    (hratio.mul_const ε)
  rw [sub_self, zero_mul, one_mul, zero_add] at hlim
  refine le_of_tendsto_of_tendsto (hv.sub_const c).norm hlim ?_
  filter_upwards [hratio.eventually (lt_mem_nhds zero_lt_one)] with n hn
  change 0 < ((X.window (r n - R)).card : ℝ) / (X.window (r n)).card at hn
  have hn' : ((X.window (r n)).card : ℝ) ≠ 0 := by
    intro h
    simp [h] at hn
  rw [integral_frame]
  exact average_bound (fun i => ∑ j ∈ X.window (r n), g (X.pos j - X.pos i)) c
    (s := X.window (r n - R))
    (fun _ hi => Config.mem_window.mpr
      ((Config.mem_window.mp hi).trans_le (sub_le_self _ hR))) hn' (houter _) (hinner _)

/-- The same local bound works for the displacements from any center and
any finite subfamily, with labels retained. -/
lemma finite_row_ball_le (hb : X.TranslationBounded) :
    ∃ C : ℝ, ∀ (z : V) (s : Finset X.Site) (y : V),
      (∑ j ∈ s, Measure.dirac (X.pos j - z)) (Metric.ball y 1) ≤ ENNReal.ofReal C := by
  obtain ⟨N, hN⟩ := hb
  refine ⟨N, fun z s y => ?_⟩
  simp only [sum_apply, Measure.dirac_apply, Set.indicator, Pi.one_apply,
    Finset.sum_boole, ENNReal.ofReal_natCast]
  apply Nat.cast_le.mpr
  refine (Finset.card_le_card ?_).trans (hN (-(z + y)))
  intro j hj
  have h := Metric.mem_ball.mp (Finset.mem_filter.mp hj).2
  rw [dist_eq_norm_sub] at h
  apply (Config.mem_window (X := X.translate (-(z + y))) (i := j) (r := 1)).mpr
  change ‖X.pos j + -(z + y)‖ < 1
  rwa [← sub_eq_add_neg, sub_add_eq_sub_sub]

/-- Uniform control over all finite omitted sets. -/
lemma finite_row_tail (hb : X.TranslationBounded) {g : V → ℂ} (hg : Rapid g) :
    ∃ B : ℝ, ∀ (z : V) (s : Finset X.Site) (R : ℝ), 0 ≤ R →
      (∀ j ∈ s, R ≤ ‖X.pos j - z‖) →
      ‖∑ j ∈ s, g (X.pos j - z)‖ ≤ B / (1 + R) := by
  obtain ⟨C, hC⟩ := finite_row_ball_le hb
  obtain ⟨B, _, hB⟩ := hg.tail_bound C
  refine ⟨B, fun z s R hR hs => ?_⟩
  have h := (hB _ (hC z s)).2 R hR
  rw [← integral_indicator measurableSet_ball.compl,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))] at h
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) h)
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_dirac, Set.indicator_of_mem]
  simpa using hs j hj

/-- Restoring the second endpoint costs little for centers at least `R`
inside the frame. At `R = 0` the same estimate bounds the boundary rows. -/
lemma row_error (hb : X.TranslationBounded) {g : V → ℂ} (hg : Rapid g)
    {c : ℂ} (hrow : ∀ i : X.Site, HasSum (fun j => g (X.pos j - X.pos i)) c) :
    ∃ B : ℝ, ∀ R : ℝ, 0 ≤ R → ∀ t : ℝ, ∀ i ∈ X.window (t - R),
      ‖(∑ j ∈ X.window t, g (X.pos j - X.pos i)) - c‖ ≤ B / (1 + R) := by
  obtain ⟨B, hB⟩ := finite_row_tail hb hg
  refine ⟨B, fun R hR t i hi => ?_⟩
  have ht : Tendsto (fun s : Finset X.Site => ∑ j ∈ s, g (X.pos j - X.pos i))
      atTop (𝓝 c) := hrow i
  rw [norm_sub_rev]
  refine le_of_tendsto (ht.sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop (X.window t)] with s hs
  rw [← Finset.sum_sdiff_eq_sub hs]
  refine hB _ _ _ hR fun j hj => ?_
  have hj' := not_lt.mp (mt Config.mem_window.mpr (Finset.mem_sdiff.mp hj).2)
  have he := norm_add_le (X.pos j - X.pos i) (X.pos i)
  rw [sub_add_cancel] at he
  linarith [Config.mem_window.mp hi]

/-- The per-site integral of a test with a constant absolutely summable row
equals that constant. No energy assumption on the sequence is needed. -/
theorem integral_eq_of_rows [IsLocallyFiniteMeasure σ] {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hv : VagueLimit (fun n => framePairs X (r n)) σ)
    (hb : X.TranslationBounded) (hd : X.HalfDensity) {g : V → ℂ} (hg : Rapid g)
    {c : ℂ} (hrow : ∀ i : X.Site, HasSum (fun j => g (X.pos j - X.pos i)) c) :
    (∫ x, g x ∂σ) = c := by
  obtain ⟨C, hC⟩ := framePairs_ball_le_of_translationBounded hb
  have ht := hv.tendsto_integral_rapid (fun n => hC (r n)) hg
  obtain ⟨B, hB⟩ := row_error hb hg hrow
  have hlim : Tendsto (fun R : ℝ => B / (1 + R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  refine integral_sub_le_of_rows hr hd ht hR c (B := B) ?_ (hB R hR)
  simpa using hB 0 le_rfl

end Restoration
end Annular
