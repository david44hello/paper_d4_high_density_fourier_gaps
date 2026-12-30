-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Lift
public import Annular.Recovery

/-!
# The zero-penalty argument at the unit gap
Version 1.00. On the unit sphere the edge condition is used in full, including
possible atoms. The limit of the weights is needed only on the short shifts.
-/

@[expose] public section
noncomputable section
namespace Annular
open D4GaussianOptimality FourierGaps Real Filter MeasureTheory
open scoped ENNReal Topology Classical

def NoShort (η : Measure V) : Prop := η {x | 0 < ‖x‖ ∧ ‖x‖ < 1} = 0

lemma away_ge_one {η : Measure V} (hs : NoShort η) :
    ∀ᵐ x ∂away η, 1 ≤ ‖x‖ := by
  unfold away
  rw [ae_restrict_iff' (measurableSet_singleton _).compl]
  have h : ∀ᵐ x ∂η, x ∉ {x : V | 0 < ‖x‖ ∧ ‖x‖ < 1} := compl_mem_ae_iff.mpr hs
  filter_upwards [h] with x hx hx0
  exact le_of_not_gt fun hlt => hx ⟨norm_pos_iff.mpr hx0, hlt⟩

lemma away_onSpectrum {X : Config} {η : Measure V} (hs : OnSpectrum X η) :
    ∀ᵐ x ∂away η, x ∈ spectrum X := by
  have he : ∀ᵐ x ∂η, x ∈ spectrum X := by
    rw [ae_iff]
    exact hs
  exact ae_restrict_of_ae he

/-- At lengths at least one the only positive term can come from the first family. -/
lemma mix_le_pos {g : Profiles} (hg : Magic g) {h : V → ℝ} (hh : Admissible h)
    {x : V} (hx : 1 ≤ ‖x‖) :
    mix g h x ≤ h x * max (F g (‖x‖ ^ 2)) 0 := by
  have hj := J_nonpos hg (show 1 ≤ ‖x‖ ^ 2 by nlinarith)
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hh.bounds x).2) hj)).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (hh.bounds x).1)

/-- Vanishing of the weights on the short annular part suffices for zero penalty. -/
theorem zero_penalty {X : Config} {g : Profiles} {σ η : Measure V}
    (hg : Magic g) (hz : VanishesOnShells g) (hp : Pair σ η) (hs : SliceFormulas g σ η)
    (hu : NoShort η) (hx : OnSpectrum X η) (hc : Colorable (unitShifts X)) :
    penalty g σ = 0 := by
  have hn := penalty_nonneg hg hp.diagonal (dual_integrable hg hs)
  obtain ⟨h, hh, ht⟩ := colorable_vanishing hc
  let f (x : V) := max (F g (‖x‖ ^ 2)) 0
  have hf : Integrable f (away η) :=
    (hs.f_int.norm.mono' (f := f)
      (hs.f_int.aestronglyMeasurable.sup aestronglyMeasurable_const)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (show 0 ≤ f x from le_max_right _ _), Real.norm_eq_abs]
        exact max_le (le_abs_self _) (abs_nonneg _))).mono_measure Measure.restrict_le_self
  have hfn (x : V) : 0 ≤ f x := le_max_right _ _
  have hi (n : ℕ) : Integrable (fun x => h n x * f x) (away η) :=
    hf.bdd_mul (c := 1) (hh n).cont.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg ((hh n).bounds x).1]
      exact ((hh n).bounds x).2)
  have ht' : ∀ᵐ x ∂away η, Tendsto (fun n => h n x * f x) atTop (𝓝 0) := by
    filter_upwards [away_ge_one hu, away_onSpectrum hx] with x hx' hx''
    by_cases hsmall : ‖x‖ < √2
    · simpa using (ht x ⟨hx'', hx', hsmall⟩).mul_const (f x)
    · have hr := le_of_not_gt hsmall
      have h2 : 2 ≤ ‖x‖ ^ 2 := (Real.sqrt_le_iff.mp hr).2
      have hzero : f x = 0 := max_eq_right (F_nonpos hg h2)
      simp [hzero]
  have hlim : Tendsto (fun n => ∫ x, h n x * f x ∂away η) atTop (𝓝 0) := by
    have ht0 := tendsto_integral_of_dominated_convergence
      (F := fun n x => h n x * f x) (f := fun _ => (0 : ℝ)) f
      (fun n => (hi n).aestronglyMeasurable) hf (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg ((hh n).bounds x).1 (hfn x))]
        exact mul_le_of_le_one_left (hfn x) ((hh n).bounds x).2) ht'
    simpa using ht0
  apply le_antisymm _ hn
  refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  refine (lift hg hz hp hs (hh n)).trans (integral_mono_ae
    ((mix_int hs (hh n)).mono_measure Measure.restrict_le_self) (hi n) ?_)
  filter_upwards [away_ge_one hu] with x h1
  exact mix_le_pos hg (hh n) h1

/-- Extract a pair limit with inherited Fourier support on the original configuration. -/
def GapExtraction : Prop :=
  ∀ X : Config, X.TranslationBounded → X.UnitGap →
    ∃ σ η, Pair σ η ∧ NoShort η ∧ OnSpectrum X η ∧
      ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ VagueLimit (fun n => framePairs X (r n)) σ

def Recenter (g : Profiles) : Prop :=
  ∀ (X : Config), X.TranslationBounded → X.UnitGap →
    ∀ σ : Measure V, PhysicalBound σ → penalty g σ = 0 →
    ∀ r : ℕ → ℝ, Tendsto r atTop atTop → VagueLimit (fun n => framePairs X (r n)) σ →
      ∃ (Y : Config) (t : ℕ → V), Config.Vague (fun n => X.translate (t n)) Y ∧
        Y.TranslationBounded ∧ Y.UnitGap ∧
        ∀ i j : Y.Site, i ≠ j → Shell (‖Y.pos i - Y.pos j‖ ^ 2)

def EvenRigidity : Prop :=
  ∀ Y : Config, Y.TranslationBounded → Y.UnitGap →
    (∀ i j : Y.Site, i ≠ j → Shell (‖Y.pos i - Y.pos j‖ ^ 2)) → Y.Rigid

/-- Rigidity from the pair limit, the two Poisson identities, the recentered
even-distance observation and the one-ball theorem. -/
theorem rigidity_from_limits {g : Profiles} (hg : Magic g) (hz : VanishesOnShells g)
    (hl : SliceSummation g) (he : GapExtraction) (hr : Recenter g) (hv : EvenRigidity)
    (hb : OneBall) : Rigidity := by
  intro X hX hgap hc
  obtain ⟨σ, η, hp, hu, hx, r, ht, hs⟩ := he X hX hgap
  have h0 := zero_penalty hg hz hp (hl σ η hp) hu hx hc
  obtain ⟨Y, t, hyt, hy, hyg, hev⟩ := hr X hX hgap σ hp.bd h0 r ht hs
  exact recover hb hX hgap t hyt (hv Y hy hyg hev)

end Annular
