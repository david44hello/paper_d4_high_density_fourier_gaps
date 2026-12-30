-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.GapLimit
public import BallRigidity.NearReduction
public import BallRigidity.Recurrence

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

/-!
# Part IV. Separation in one ball

Pass to a globally separated limit using expanding balls and vanishing
tolerances. A fixed positive margin then gives the near-gap assertion.
-/

private theorem recenter_failure {X : Config} {x : E4} {δ b R e r : ℝ}
    (hg : Gap X δ) (hs : SepWindow X b R x) (hw : ¬ Window X e r x) :
    ∃ Z : Config, Gap Z δ ∧ SepWindow Z b R 0 ∧ ¬ Window Z e r 0 := by
  refine ⟨X.translate (-x), hg.translate (-x), ?_, ?_⟩
  · simpa only [add_neg_cancel] using
      (SepWindow.translate_iff X (-x) b R x).mpr hs
  · intro h
    apply hw
    apply (Window.translate_iff X (-x) e r x).mp
    simpa only [add_neg_cancel] using h

private theorem separated_of_growing_windows {X : ℕ → Config} {Y : Config}
    (hv : Config.Vague X Y) {b R : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
    (hw : ∀ n, SepWindow (X n) (b n) (R n) 0) :
    Separated Y 0 := by
  have hlim (r c : ℝ) (hc : 0 < c) : SepWindow Y c r 0 := by
    refine sep_limit hv (b := c / 2) (half_lt_self hc) ?_
    have hsmall : ∀ᶠ n in atTop, b n < c / 2 :=
      hb.eventually (gt_mem_nhds (half_pos hc))
    have hlarge : ∀ᶠ n in atTop, r + 1 / 2 ≤ R n :=
      hR.eventually (eventually_ge_atTop _)
    filter_upwards [hsmall, hlarge] with n hn hr
    exact (hw n).weaken hn.le (by simpa only [dist_self, zero_add] using hr)
  intro i j hij
  let r := max (dist (Y.pos i) 0) (dist (Y.pos j) 0) + 1
  have hi : dist (Y.pos i) 0 < r :=
    lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ zero_lt_one)
  have hj : dist (Y.pos j) 0 < r :=
    lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right _ zero_lt_one)
  rw [sub_zero]
  by_contra! hlt
  have hd := hlim r _ (half_pos (sub_pos.mpr hlt)) i j hij hi hj
  linarith only [hlt, hd]

private theorem one_sep_of_global {e r : ℝ} (he : 0 < e) (hball : OneBall e r)
    (h : ∀ X : Config, X.TranslationBounded → X.UnitGap → Separated X 0 → X.Rigid) :
    ∃ b R : ℝ, 0 < b ∧ b < 1 ∧ 0 < R ∧ OneSep b R := by
  by_contra hf
  have bad (n : ℕ) : ∃ Z : Config, Gap Z 0 ∧
      SepWindow Z (step (n + 1)) ((n : ℝ) + 1) 0 ∧ ¬ Window Z e r 0 := by
    have hlt : step (n + 1) < 1 := by
      unfold step
      exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_left _ (by positivity))
    have hfail : ¬ OneSep (step (n + 1)) ((n : ℝ) + 1) :=
      fun hone => hf ⟨step (n + 1), (n : ℝ) + 1, step_pos _, hlt, by positivity, hone⟩
    unfold OneSep at hfail
    push Not at hfail
    obtain ⟨X, htb, hu, ⟨x, hs⟩, hnr⟩ := hfail
    refine recenter_failure ((gap_zero X).mpr hu) hs ?_
    exact fun hw => hnr (hball X htb hu ⟨x, hw⟩)
  choose Z hg hw hbad using bad
  obtain ⟨s, Y, hs, hv, htb, hu⟩ :=
    gap_limit (X := Z) (δ := fun _ => 0) hg tendsto_const_nhds
  have hb : Tendsto (fun n : ℕ => step (n + 1)) atTop (𝓝 0) :=
    step_zero.comp (tendsto_add_atTop_nat 1)
  have hR : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hsep : Separated Y 0 :=
    separated_of_growing_windows hv (hb.comp hs.tendsto_atTop)
      (hR.comp hs.tendsto_atTop) (fun n => hw (s n))
  obtain ⟨n, hn⟩ := (rigid_window hv (h Y htb hu hsep) he r).exists
  exact hbad (s n) hn

private theorem near_half_of_one_sep {e b R : ℝ} (he : 0 < e) (hl : LocalLaw e)
    (hb : 0 < b) (hone : OneSep b R) :
    Near (fun X => Separated X (b / 2)) := by
  refine near_of_eventual hl ?_
  intro X δ ht hsep hg
  by_contra hf
  have bad (n : ℕ) : ∃ Z : Config, Gap Z (δ n) ∧
      SepWindow Z (b / 2) (R + 1 / 2) 0 ∧ ¬ Window Z e 1 0 := by
    have hn : ¬ Regular (X n) e := fun hr => hf ⟨n, hr⟩
    unfold Regular at hn
    obtain ⟨i, hi⟩ := not_forall.mp hn
    have hw : SepWindow (X n) (b / 2) (R + 1 / 2) ((X n).pos i) :=
      fun j k hjk _ _ => hsep n j k hjk
    refine recenter_failure (hg n) hw ?_
    intro hwin
    exact hi (hwin i (by simp))
  choose Z hgap hw hbad using bad
  obtain ⟨s, Y, _, hv, htb, hu⟩ := gap_limit hgap ht
  have hlim : SepWindow Y b R 0 :=
    sep_limit hv (b := b / 2) (half_lt_self hb)
      (Eventually.of_forall fun n => hw (s n))
  have hr := hone Y htb hu ⟨0, hlim⟩
  obtain ⟨n, hn⟩ := (rigid_window hv hr he 1).exists
  exact hbad (s n) hn

theorem separation_of_global {e r : ℝ} (he : 0 < e) (hl : LocalLaw e) (hball : OneBall e r)
    (h : ∀ X : Config, X.TranslationBounded → X.UnitGap → Separated X 0 → X.Rigid) :
    ∃ b R : ℝ, 0 < b ∧ b < 1 ∧ 0 < R ∧ SeparationLaw b R := by
  obtain ⟨b, R, hb, hb1, hR, hone⟩ := one_sep_of_global he hball h
  have hb' : 0 < b / 2 := half_pos hb
  have hb1' : b / 2 < 1 := (half_lt_self hb).trans hb1
  have hone' : OneSep (b / 2) R := by
    rintro X htb hu ⟨x, hw⟩
    refine hone X htb hu ⟨x, hw.weaken (half_lt_self hb).le ?_⟩
    simp
  exact ⟨b / 2, R, hb', hb1', hR, hone',
    near_half_of_one_sep he hl hb hone, sharp_sep hb' hb1'.le hl,
    recurring_of_one_sep hb' hone'⟩

end BallRigidity

end

end
