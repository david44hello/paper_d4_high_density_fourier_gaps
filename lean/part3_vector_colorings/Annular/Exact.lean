-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.PairLimits
public import Annular.Recenter
public import Annular.ConfigLimit
public import Annular.GapDensity
public import Annular.Slice

/-!
# Rigidity from the exact gap
Version 1.00. Translate small-cost windows, keep all labels in the limit,
then invoke the lattice theorem and the one-ball theorem.
-/

@[expose] public section
noncomputable section
namespace Annular
open Filter FourierGaps MeasureTheory FourierTransform
open scoped Topology ENNReal SchwartzMap Classical

theorem gap_extraction : GapExtraction :=
  gap_extraction_of_density (fun _ => gap_density)
    (fun _ hb => energy_ne_top_of_translationBounded hb 1 one_pos)

variable {X Y : Config} {t : ℕ → V} {g : Profiles}

theorem limit_bounded (ht : X.TranslationBounded)
    (hm : FiniteMatching (fun n => X.translate (t n)) Y) : Y.TranslationBounded := by
  obtain ⟨N, hn⟩ := ht
  refine ⟨N, fun y => ?_⟩
  obtain ⟨j, hj⟩ := (hm.eventually_card_le y 1).exists
  apply hj.trans
  let f : ((X.translate (t j)).translate y).Site → X.Site := id
  apply le_trans _ (hn (t j + y))
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    have h : ‖X.pos i + t j + y‖ < 1 := (Config.mem_window (X := (X.translate (t j)).translate y) (r := 1) (i := i)).mp hi
    rw [add_assoc] at h
    exact (Config.mem_window (X := X.translate (t j + y)) (i := f i)).mpr h
  · exact Function.injective_id.injOn

lemma counting_vague (ht : X.TranslationBounded) (hy : Y.TranslationBounded)
    (hv : Config.Vague (fun n => X.translate (t n)) Y) :
    VagueLimit (fun n => translatedOccurrences X (t n)) (translatedOccurrences Y 0) := by
  intro f hc hk
  have hi (Z : Config) (hz : Z.TranslationBounded) (v : V) :
      (∫ x, f x ∂translatedOccurrences Z v) = ∑' i : Z.Site, f (Z.pos i + v) := by
    let := (translatedOccurrences_physicalBound hz v).isLocallyFiniteMeasure
    have hi : Integrable f (translatedOccurrences Z v) := hc.integrable_of_hasCompactSupport hk
    unfold translatedOccurrences at *
    rw [integral_sum_measure hi]
    simp only [integral_dirac]
  simp_rw [hi X ht, hi Y hy, add_zero]
  exact hv f hc hk

theorem limit_gap (ht : X.TranslationBounded) (hu : X.UnitGap)
    (hy : Y.TranslationBounded) (hv : Config.Vague (fun n => X.translate (t n)) Y) :
    Y.UnitGap := by
  have hy0 := translatedOccurrences_physicalBound hy 0
  let := hy0.isLocallyFiniteMeasure
  have hc := counting_vague ht hy hv
  obtain ⟨N, hn⟩ := ht
  intro f hf hs
  have hlim := hc.tendsto_integral_schwartz
    (fun n => translatedOccurrences_ball_le hn (t n)) (𝓕 f)
  have hsum (Z : Config) (v : V) (h : PhysicalBound (translatedOccurrences Z v)) :
      HasSum (fun i : Z.Site => (𝓕 f) (Z.pos i + v))
        (∫ x, (𝓕 f) x ∂translatedOccurrences Z v) := by
    have hi := h.integrable_schwartz (𝓕 f)
    unfold translatedOccurrences at *
    simpa only [integral_dirac] using hasSum_integral_measure hi
  have he (n : ℕ) : (∫ x, (𝓕 f) x ∂translatedOccurrences X (t n)) = (1 / 2 : ℂ) * f 0 :=
    (hsum X _ ⟨N, translatedOccurrences_ball_le hn (t n)⟩).unique
      (EvenReduction.gap_shift hu hf hs (t n))
  simp_rw [he] at hlim
  have eq := tendsto_nhds_unique hlim tendsto_const_nhds
  simpa only [add_zero, eq] using hsum Y 0 hy0

/-- An off-shell pair would persist in all large windows with a positive cost. -/
theorem even_of_cost (hg : Magic g) {Z : ℕ → Config} (hm : FiniteMatching Z Y)
    {R : ℕ → ℝ} (hr : Tendsto R atTop atTop)
    (hlim : Tendsto (fun j => localCost g (Z j) (R j)) atTop (𝓝 0)) : EvenDistances Y := by
  intro i k hik
  by_contra h
  have hp := hg.off _ (sq_nonneg _) h
  let f (p : V × V) := g.dual (‖p.1 - p.2‖ ^ 2)
  have hf : Continuous f := (magic_rapid hg).1.comp (continuous_fst.sub continuous_snd)
  let b := f (Y.pos i, Y.pos k) / 2
  have h0 : 0 < f (Y.pos i, Y.pos k) := lt_of_le_of_ne (hg.dual_sign _ (sq_nonneg _)) hp.2.symm
  have hb : 0 < b := half_pos h0
  let r := max ‖Y.pos i‖ ‖Y.pos k‖ + 1
  have hU : {p : V × V | b < f p ∧ ‖p.1‖ < r ∧ ‖p.2‖ < r} ∈ 𝓝 (Y.pos i, Y.pos k) := by
    have ho : IsOpen {p : V × V | b < f p ∧ ‖p.1‖ < r ∧ ‖p.2‖ < r} :=
      (isOpen_lt continuous_const hf).inter ((isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const))
    exact ho.mem_nhds ⟨half_lt_self h0, (le_max_left _ _).trans_lt (lt_add_one _),
      (le_max_right _ _).trans_lt (lt_add_one _)⟩
  obtain ⟨j, ⟨p, q, hpq, hval, hpi, hqi⟩, hrj, hcost⟩ :=
    ((hm.eventually_pair hik hU).and
      ((hr.eventually (eventually_ge_atTop r)).and (hlim.eventually (gt_mem_nhds hb)))).exists
  have hle := pair_cost_le_localCost (X := Z j) hg (Config.mem_window.mpr (hpi.trans_le hrj))
    (Config.mem_window.mpr (hqi.trans_le hrj)) hpq
  exact (lt_irrefl b) ((hval.trans_le hle).trans hcost)

theorem recenter (hg : Magic g) : Recenter g := by
  intro X ht hu σ hσ h0 r hr hv
  obtain ⟨t, hs⟩ := exists_translate_tendsto_localCost hg ht (gap_density ht hu) hσ h0 hr hv
  have hN (R : ℝ) : ∃ N : ℕ, ∀ j, ((X.translate (t j)).window R).card ≤ N := by
    obtain ⟨N, hn⟩ := exists_translated_window_bound ht R
    exact ⟨N, fun j => hn _⟩
  obtain ⟨n, Y, hn, hyv, hm⟩ := exists_configLimit_subseq (fun j => X.translate (t j)) hN
  have hb := limit_bounded (t := t ∘ n) ht hm
  exact ⟨Y, t ∘ n, hyv, hb, limit_gap ht hu hb hyv, even_of_cost hg hm
    (tendsto_natCast_atTop_atTop.comp hn.tendsto_atTop) (hs.comp hn.tendsto_atTop)⟩

/-- The two companion results enter only after passing to the translated limit. -/
theorem unit_rigidity {g : Profiles} (hg : Magic g) (hz : VanishesOnShells g)
    (hl : SliceSummation g) (hG : HermiteFour) (hH : OneBall) : Rigidity :=
  rigidity_from_limits hg hz hl gap_extraction (recenter hg) (even_reduction hG) hH

end Annular
