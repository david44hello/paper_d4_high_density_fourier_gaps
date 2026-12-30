-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.RowFacts
public import Annular.DualLimit
public import Annular.GapDensityBounds
public import Annular.FiniteFourier

/-!
# Existence and energy of limiting pair measures
Version 1.00. A finite lower energy alone controls differences uniformly along
the realizing balls. Local count bounds on the configuration are unnecessary.
-/

@[expose] public section
noncomputable section
namespace Annular
open MeasureTheory Filter Real FourierGaps D4GaussianOptimality
open scoped Classical Topology ENNReal

theorem pair_existence : PairExistence := by
  intro X a ha hd hf
  obtain ⟨r, hlim, hr⟩ := exists_seq_tendsto_liminf
    (f := atTop) (u := fun r : ℝ => ENNReal.ofReal (X.finiteEnergy a r))
  have hb := framePairs_uniform_bound ha hd hr hlim hf
  obtain ⟨n, σ, hn, hσ, hv⟩ := exists_vagueLimit_subseq (fun j => framePairs X (r j)) hb
  have hi := hr.comp hn.tendsto_atTop
  have he := hlim.comp hn.tendsto_atTop
  choose ν hν using fun j => framePairs_fourier X (r (n j))
  obtain ⟨η, hη, hp, _⟩ := hv.exists_fourierPair hν (framePairs_uniform_bound ha hd hi he hf)
  exact ⟨σ, η, ⟨r ∘ n, hi, he, hv⟩, hσ, hη, hp⟩

variable {X : Config} {a : ℝ} {σ η : Measure V}

theorem PairLimit.bounded (hl : PairLimit X a σ η) (ha : 0 < a) (hf : X.energy a ≠ ∞) :
    PhysicalBound σ := by
  let := hl.localMass
  obtain ⟨r, _, he, hv⟩ := hl.realization
  obtain ⟨_, hb⟩ := framePairs_ball_le_of_tendsto ha he hf
  exact hv.physicalBound hb

theorem nonempty_windows (hd : X.HalfDensity) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    ∀ᶠ j in atTop, (X.window (r j)).Nonempty := by
  filter_upwards [hr.eventually hd.eventually_window_card_ge_25] with j hj
  exact Finset.card_pos.mp (by omega)

theorem PairLimit.diagonal (hl : PairLimit X a σ η) (hd : X.HalfDensity) :
    Measure.dirac 0 ≤ σ := by
  let := hl.localMass
  obtain ⟨r, hr, _, hv⟩ := hl.realization
  have h0 : 1 ≤ σ {0} := by
    rw [Set.measure_eq_iInf_isOpen]
    refine le_iInf fun U => le_iInf fun hU => le_iInf fun ho => ?_
    obtain ⟨f, h1, hz, hc, hb⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_singleton (x := (0 : V))) ho.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hU)
    have hlim := hv f f.continuous hc
    have hle : 1 ≤ ∫ x, f x ∂σ := by
      apply ge_of_tendsto hlim
      filter_upwards [nonempty_windows hd hr] with j hj
      have hi := integral_mono_measure (dirac_le_framePairs hj)
        (Eventually.of_forall fun x => (hb x).1)
        (FiniteFourier.integrable_framePairs X (r j) f)
      rwa [integral_dirac, h1 (Set.mem_singleton _)] at hi
    exact le_trans (by simpa using ENNReal.ofReal_le_ofReal hle)
      (integral_le_measure (fun x _ => (hb x).2) (fun _ hx => (hz hx).le))
  refine Measure.le_iff'.mpr fun s => ?_
  by_cases hs : (0 : V) ∈ s
  · rw [Measure.dirac_apply_of_mem hs]
    exact h0.trans (measure_mono (Set.singleton_subset_iff.mpr hs))
  · simp [Measure.dirac_apply, hs]

theorem PairLimit.energy (hl : PairLimit X a σ η) (ha : 0 < a)
    (hd : X.HalfDensity) (hf : X.energy a ≠ ∞) :
    (∫ x, Real.exp (-a * ‖x‖^2) ∂σ) = 1 + (X.energy a).toReal := by
  let := hl.localMass
  obtain ⟨r, hr, he, hv⟩ := hl.realization
  obtain ⟨_, hb⟩ := framePairs_ball_le_of_tendsto ha he hf
  have ht := hv.tendsto_integral_rapid hb (rapid_gaussian ha)
  have he' : Tendsto (fun j => X.finiteEnergy a (r j)) atTop (𝓝 (X.energy a).toReal) := by
    refine ((ENNReal.tendsto_toReal hf).comp he).congr' (Eventually.of_forall fun j => ?_)
    exact ENNReal.toReal_ofReal (by unfold Config.finiteEnergy; positivity)
  refine tendsto_nhds_unique ht ((he'.const_add 1).congr' ?_)
  filter_upwards [nonempty_windows hd hr] with j hj
  rw [FiniteFourier.integral_framePairs, smul_eq_mul, gaussian_sum_eq_one_add_finiteEnergy hj]

theorem gap_extraction_of_density
    (hden : ∀ X : Config, X.TranslationBounded → X.UnitGap → X.HalfDensity)
    (hfin : ∀ X : Config, X.TranslationBounded → X.energy 1 ≠ ∞) : GapExtraction := by
  intro X ht hu
  have hd := hden X ht hu
  have hf := hfin X ht
  obtain ⟨σ, η, hl⟩ := pair_existence X 1 one_pos hd hf
  obtain ⟨h0, hp⟩ := hl.unitGap ht hd hu
  obtain ⟨r, hr, _, hv⟩ := hl.realization
  exact ⟨σ, η, ⟨hl.bounded one_pos hf, hl.diagonal hd, hl.fourier, h0⟩, hp,
    restoring X 1 one_pos ht hd hf σ η hl, r, hr, hv⟩

/-- For the limiting comparison, a periodic approximation of just the physical
measure suffices, with a common local bound and exact density. -/
def PhysicalApproximation : Prop :=
  ∀ (X : Config) (a : ℝ), 0 < a → X.HalfDensity → X.energy a ≠ ∞ →
    ∀ σ η, PairLimit X a σ η →
      ∃ (Y : ℕ → Config) (P : ∀ j, Presentation (Y j)), (∀ j, (Y j).HalfDensity) ∧
        (∃ C : ℝ, ∀ j y, rows (P j) (Metric.ball y 1) ≤ ENNReal.ofReal C) ∧
        VagueLimit (fun j => rows (P j)) σ

theorem periodize_of_physical {g : Profiles} (hg : Magic g) (h : PhysicalApproximation) :
    Periodization g := by
  intro X a ha hd hf σ η hl
  let := hl.localMass
  obtain ⟨Y, P, hy, ⟨C, hb⟩, hv⟩ := h X a ha hd hf σ η hl
  refine ⟨Y, P, hy, ?_, (hv.tendsto_integral_rapid hb (magic_rapid hg)).sub_const 1,
    hl.fourier.vagueLimit_right (fun j => (periodic_pair _ (hy j)).transform) ⟨C, hb⟩ hv⟩
  have hlim := hv.tendsto_integral_rapid hb (rapid_gaussian ha)
  rw [hl.energy ha hd hf] at hlim
  have ht := ENNReal.tendsto_ofReal (hlim.sub_const 1)
  rw [add_sub_cancel_left, ENNReal.ofReal_toReal hf] at ht
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  exact (periodic_energy_eq (P j) (hy j) ha).symm

end Annular
