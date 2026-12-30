-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Cost
public import Annular.Foundation.Row
public import Annular.Foundation.Counting

/-!
# Transfer of the periodic estimate
Version 1.00. The same constants pass to each minimizing pair limit. The
translation bound enters only in locating the support of the limiting diffraction.
-/

@[expose] public section
noncomputable section
namespace Annular
open FourierGaps D4GaussianOptimality MeasureTheory Real Filter
open scoped ENNReal Topology Classical

theorem reference_energy (a : ℝ) (ha : 0 < a) : checkerboard.energy a = reference a :=
  checkerboard_energy_of_ratio a ha checkerboard_density.count_ratio

lemma reference_finite (a : ℝ) (ha : 0 < a) : checkerboard.energy a ≠ ∞ := by
  rw [reference_energy a ha]
  exact ENNReal.ofReal_ne_top

lemma scale_pos {a : ℝ} (ha : 0 < a) : 0 < scale a := by unfold scale; positivity

lemma factor_pos {a : ℝ} (ha : 0 < a) : 0 < factor a := by
  have := scale_pos ha
  unfold factor
  positivity

lemma compare_of_delta {X : Config} {a : ℝ} (ha : 0 < a) (hfin : X.energy a ≠ ∞)
    (hd : 0 ≤ delta X a) : checkerboard.energy a ≤ X.energy a := by
  rw [← ENNReal.toReal_le_toReal (reference_finite a ha) hfin]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hd (factor_pos ha))

theorem bad_nonneg {X : Config} (P : Presentation X) (θ : ℝ) : 0 ≤ P.badMass θ := by
  refine mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg ?_)
  intro t
  change 0 ≤ (X.translate t).defect θ
  unfold Config.defect
  split <;> positivity

theorem strain_nonneg {X : Config} (P : Presentation X) (θ : ℝ) : 0 ≤ P.strain θ := by
  refine mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg ?_)
  intro t
  change 0 ≤ (X.translate t).strain θ
  unfold Config.strain
  split
  · refine mul_nonneg (by norm_num) (tsum_nonneg fun i => ?_)
    split
    · apply Real.sSup_nonneg
      rintro s ⟨F, _, rfl⟩
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
  · exact le_rfl

lemma penalty_nonneg {g : Profiles} (hg : Magic g) {σ : Measure V}
    (hd : Measure.dirac 0 ≤ σ) (hi : Integrable (fun x => g.dual (‖x‖ ^ 2)) σ) :
    0 ≤ penalty g σ := by
  have h := integral_mono_measure hd
    (Eventually.of_forall fun x => hg.dual_sign (‖x‖ ^ 2) (sq_nonneg _)) hi
  rw [integral_dirac, norm_zero, zero_pow (by decide : 2 ≠ 0), hg.norm.2] at h
  exact sub_nonneg.mpr h

theorem spectrum_closed (X : Config) : IsClosed (spectrum X) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  unfold spectrum at hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx
  obtain ⟨U, hu, hx, ht⟩ := hx
  exact ⟨U, fun y hy h => h ⟨U, hu, hy, ht⟩, hu, hx⟩

lemma annulus_open (β : ℝ) : IsOpen (annulus β) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

def OnSpectrum (X : Config) (η : Measure V) : Prop := η (spectrum X)ᶜ = 0

lemma spectrum_carries {X : Config} {η : Measure V} (hs : OnSpectrum X η) (β : ℝ) :
    η (annulus β \ (spectrum X ∩ annulus β)) = 0 :=
  measure_mono_null (by intro x hx hx'; exact hx.2 ⟨hx', hx.1⟩) hs

/-- Periodization is needed at the level of measures and energy, before optimizing the weight. -/
structure Approximates (g : Profiles) (X : Config) (a : ℝ) (σ η : Measure V)
    (Y : ℕ → Config) (P : ∀ j, Presentation (Y j)) : Prop where
  density : ∀ j, (Y j).HalfDensity
  energy : Tendsto (fun j => (Y j).energy a) atTop (𝓝 (X.energy a))
  physical : Tendsto (fun j => penalty g (rows (P j))) atTop (𝓝 (penalty g σ))
  freq : VagueLimit (fun j => diffraction (P j)) η

def Periodization (g : Profiles) : Prop :=
  ∀ (X : Config) (a : ℝ), 0 < a → X.HalfDensity → X.energy a ≠ ∞ →
    ∀ σ η, PairLimit X a σ η →
      ∃ (Y : ℕ → Config) (P : ∀ j, Presentation (Y j)), Approximates g X a σ η Y P

def PairExistence : Prop :=
  ∀ (X : Config) (a : ℝ), 0 < a → X.HalfDensity → X.energy a ≠ ∞ →
    ∃ σ η, PairLimit X a σ η

def Restoring : Prop :=
  ∀ (X : Config) (a : ℝ), 0 < a → X.TranslationBounded → X.HalfDensity → X.energy a ≠ ∞ →
    ∀ σ η, PairLimit X a σ η → OnSpectrum X η

def CellSupport : Prop :=
  ∀ (X : Config) (P : Presentation X), X.HalfDensity →
    IsLocallyFiniteMeasure (diffraction P) ∧ OnSpectrum X (diffraction P)

def RowPositive (g : Profiles) : Prop :=
  ∀ (X : Config) (P : Presentation X), X.HalfDensity → 0 ≤ penalty g (rows P)

variable {g : Profiles} {θ β : ℝ} {K : Constants β} {a : ℝ} {X : Config}
  {σ η : Measure V}

theorem limit_bound (he : PeriodicEstimate g θ β K) (ha : 0 < a)
    (ht : K.T₀ ≤ scale a) (hf : X.energy a ≠ ∞)
    {Y : ℕ → Config} {P : ∀ j, Presentation (Y j)} (hap : Approximates g X a σ η Y P) :
    K.c * penalty g σ - K.C * leastCost K.w η ≤ delta X a := by
  apply lower_by_leastCost K.hw η K.hC
  intro h hh
  obtain ⟨hc, hk⟩ := K.hw.product hh
  have hcost : Tendsto (fun j => cost K.w h (diffraction (P j))) atTop
      (𝓝 (cost K.w h η)) := hap.freq _ hc hk
  have hdel : Tendsto (fun j => delta (Y j) a) atTop (𝓝 (delta X a)) :=
    (((ENNReal.tendsto_toReal hf).comp hap.energy).sub_const
      (checkerboard.energy a).toReal).const_mul (factor a)
  refine le_of_tendsto_of_tendsto ((hap.physical.const_mul K.c).sub
    (hcost.const_mul K.C)) hdel (Eventually.of_forall fun j => ?_)
  have hi := (he a ha ht (Y j) (P j) (hap.density j)).2.1 h (hh.limitWeight _)
  apply le_trans _ hi
  apply sub_le_sub <;> try exact le_rfl
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (add_nonneg (bad_nonneg (P j) θ) (strain_nonneg (P j) θ))) K.hc.le

theorem transfer (he : PeriodicEstimate g θ β K) (hex : PairExistence)
    (hp : Periodization g) : LimitEstimate g β K := by
  intro a ha ht X hd hf
  refine ⟨hex X a ha hd hf, fun σ η hl => ?_⟩
  obtain ⟨Y, P, hap⟩ := hp X a ha hd hf σ η hl
  exact limit_bound he ha ht hf hap

theorem limit_penalty (hr : RowPositive g) (hp : Periodization g) (ha : 0 < a)
    (hd : X.HalfDensity) (hf : X.energy a ≠ ∞) (hl : PairLimit X a σ η) :
    0 ≤ penalty g σ := by
  obtain ⟨Y, P, hap⟩ := hp X a ha hd hf σ η hl
  exact ge_of_tendsto hap.physical (Eventually.of_forall fun j => hr _ (P j) (hap.density j))

theorem criterion_at (he : LimitEstimate g β K) (hr : RowPositive g) (hp : Periodization g)
    (ha : 0 < a) (ht : K.T₀ ≤ scale a) (hd : X.HalfDensity) (hf : X.energy a ≠ ∞)
    (hl : PairLimit X a σ η) {A : Set V} (hv : Colorable A) (hs : η (annulus β \ A) = 0) :
    checkerboard.energy a ≤ X.energy a := by
  let := hl.localFreq
  have h := (he a ha ht X hd hf).2 σ η hl
  rw [leastCost_zero K.hw hv hs, mul_zero, sub_zero] at h
  exact compare_of_delta ha hf ((mul_nonneg K.hc.le (limit_penalty hr hp ha hd hf hl)).trans h)

theorem rigidity_of_equality (he : PeriodicEstimate g θ β K) (hr : RowPositive g)
    (hc : CellSupport) (ha : 0 < a) (ht : K.T₀ ≤ scale a)
    (hd : X.HalfDensity) (hv : Colorable (spectrum X ∩ annulus β)) (hper : X.Periodic)
    (heq : X.energy a = checkerboard.energy a) : X.Rigid := by
  obtain ⟨P⟩ := (periodic_iff X).mp hper
  obtain ⟨hl, hs⟩ := hc X P hd
  let := hl
  obtain ⟨_, hbound, hrig⟩ := he a ha ht X P hd
  have h := lower_by_leastCost K.hw (diffraction P) K.hC (fun h hh => hbound h (hh.limitWeight _))
  rw [leastCost_zero K.hw hv (spectrum_carries hs β), mul_zero, sub_zero, delta, heq,
    sub_self, mul_zero] at h
  have hn := nonpos_of_mul_nonpos_right h K.hc
  have hb := bad_nonneg P θ
  have hS := strain_nonneg P θ
  have hP := hr X P hd
  exact hrig (by linarith) (by linarith)

theorem comparison_at (he : PeriodicEstimate g θ β K) (hl : LimitEstimate g β K)
    (hr : RowPositive g) (hp : Periodization g) (hs : Restoring) (hc : CellSupport)
    (ha : 0 < a) (ht : K.T₀ ≤ scale a) (hb : X.TranslationBounded)
    (hd : X.HalfDensity) (hv : Colorable (spectrum X ∩ annulus β)) : Comparison X a := by
  have href := reference_energy a ha
  refine ⟨href, ?_, fun hper heq => rigidity_of_equality he hr hc ha ht hd hv hper (heq.trans href.symm)⟩
  rw [← href]
  by_cases hf : X.energy a = ∞
  · rw [hf]; exact le_top
  obtain ⟨σ, η, hpair⟩ := (hl a ha ht X hd hf).1
  exact criterion_at hl hr hp ha ht hd hf hpair hv
    (spectrum_carries (hs X a ha hb hd hf σ η hpair) β)

theorem threshold (K : Constants β) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → K.T₀ ≤ scale a := by
  refine ⟨π ^ 2 / K.T₀, div_pos (by positivity) K.hT, fun a ha h => ?_⟩
  rw [scale, le_div_iff₀ ha, mul_comm]
  exact (le_div_iff₀ K.hT).mp h

/-- The threshold is chosen before the configuration. No bound on the
cardinality or separation of the annular spectrum enters. -/
theorem comparison_of_periodic
    (he : ∀ β : ℝ, 0 < β → β < 1 → ∃ K : Constants β, PeriodicEstimate g θ β K)
    (hr : RowPositive g) (hp : Periodization g) (hex : PairExistence)
    (hs : Restoring) (hc : CellSupport) : HighDensity ∧ PairCriterion := by
  constructor
  · intro β hβ hβ'
    obtain ⟨K, hk⟩ := he β hβ hβ'
    obtain ⟨a₀, ha₀, ht⟩ := threshold K
    exact ⟨a₀, ha₀, fun a ha hb _ =>
      comparison_at hk (transfer hk hex hp) hr hp hs hc ha (ht a ha hb)⟩
  · intro β hβ hβ'
    obtain ⟨K, hk⟩ := he β hβ hβ'
    obtain ⟨a₀, ha₀, ht⟩ := threshold K
    exact ⟨a₀, ha₀, fun a ha hb _ hd hf _ _ hl _ _ hv =>
      criterion_at (transfer hk hex hp) hr hp ha (ht a ha hb) hd hf hl hv⟩

end Annular
