-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Character
public import Projected.Label3

/-!
# The line comparison through density one with a positive margin
Version 1.00. The character criterion also covers the first two shells directly.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line
open scoped InnerProductSpace Matrix Classical

theorem BoxGap₃.character {A : Triple → ℂ} {a b c : E4} {R : ℝ}
    (h : BoxGap₃ A a b c R) (ha : a ≠ 0) (hb : shadow a b ≠ 0)
    (hA : ∀ z, ‖A z‖ = 1)
    (hr : Width₃ (‖a‖^2) (‖shadow a b‖^2) (‖orthThird a b c‖^2) < R) :
    Character₃ A := by
  obtain ⟨h₀,h₁⟩ := width₃_split hr
  have hlayer (n : ℤ) : Character₂ (fun z => A (n,z)) :=
    (h.slice ha n).character hb (fun _ => hA _) h₀
  choose s t hs ht he using fun n => (hlayer n).normalized
  refine Character₃.of_layer_characters hA hs ht he ?_
  intro u hu w hw
  obtain ⟨d,hd⟩ := lift_arc₃ ha hb h₁ u w
  exact ⟨d,fun r hW => hd r (label_wave₃ h hA (fun n => (s n,t n))
    (fun n => ⟨hs n,ht n⟩) he (u,w) ⟨hu,hw⟩ r hW)⟩

variable {X : Config} {a b c v p : E4}

/-- All squared widths here are calculated in the chosen successive-minima basis. -/
theorem wide_phase (hi : LinearIndependent ℝ ![a,b,c])
    (hm : MinLength (Set.range (shift ![a,b,c])) 1)
    (ha : MinLength (Set.range (shift ![a,b,c])) ‖a‖)
    (hb : shadow a b ≠ 0)
    (hs : ∀ w ∈ Set.range (shift ![a,b,c]), shadow a w ≠ 0 → ‖shadow a b‖ ≤ ‖shadow a w‖)
    (hu : covol ![a,b,c] ≤ threshold)
    (hcase : covol ![a,b,c] ≤ 1 ∨ 47/50 ≤ ‖a‖^2 * ‖shadow a b‖^2) :
    PhaseCriterion ![a,b,c] (1 / (2 * covol ![a,b,c])) := by
  apply criterion_of_character
  intro A hA h
  exact h.character (norm_pos_iff.mp ha.1) hb hA (frame_width hi hm ha hb hs hu hcase)

theorem select_lines {B : ℝ} (hg : X.UnitGap) (hl : Lines B X) :
    ∃ a b c v p : E4, NormalFrame v ![a,b,c] ∧ covol ![a,b,c] ≤ B ∧
      (∀ i j, ∃ n : ℤ, ⟪(![a,b,c] : Frame) j, X.pos i - p⟫_ℝ = (n:ℝ)) ∧
      MinLength (Set.range (shift ![a,b,c])) 1 ∧
      MinLength (Set.range (shift ![a,b,c])) ‖a‖ ∧ shadow a b ≠ 0 ∧
      ∀ w ∈ Set.range (shift ![a,b,c]), shadow a w ≠ 0 → ‖shadow a b‖ ≤ ‖shadow a w‖ := by
  obtain ⟨d,hi,hc,hf⟩ := hl
  obtain ⟨v,hn⟩ := normal_exists hi
  have hm := transverse_min hg hf
  obtain ⟨a,b,c,he,ha,hb,hs⟩ := shortest_basis hi hm
  obtain ⟨i⟩ := gap_site hg
  refine ⟨a,b,c,v,X.pos i,normal_same hn he,he.1.trans_le hc,?_,?_⟩
  · intro x j
    have hmem := LayerFrame.mem ![a,b,c] j
    rw [he.2] at hmem
    obtain ⟨n,heq⟩ := hmem
    rw [← heq]
    exact IntegralOn.shift hf n x i
  · rw [he.2]
    exact ⟨hm,ha,hb,hs⟩

/-- Exact classification of translation-bounded unit-gap configurations
on parallel lines of indexing density at most one. -/
theorem small_lines_single (hg : X.UnitGap) (ht : X.TranslationBounded) (hl : Lines 1 X) :
    Single X := by
  obtain ⟨a,b,c,v,p,hn,hc,hf,hm,ha,hb,hs⟩ := select_lines hg hl
  have hp := LayerFrame.covol_pos hn.2.1
  exact single_of_combs hg hn hf (by positivity : 0 < 1 / (2 * covol ![a,b,c]))
    (by field_simp) (small_line_combs hg ht hn hc hf)
    (wide_phase hn.2.1 hm ha hb hs (hc.trans one_le_threshold) (Or.inl hc))

theorem small_lines_rigid (hg : X.UnitGap) (ht : X.TranslationBounded) (hl : Lines 1 X) :
    X.Rigid :=
  (small_lines_single hg ht hl).rigid hg

/-- Part I. Absolute displacement, temperature and indexing-density margins.
The higher limiting density of Part V is a separate assertion. -/
theorem first_range :
    ∃ σ : ℝ, 0 < σ ∧ Stable (competitors (Lines (1+σ))) := by
  have h := (lines_limiting 1).gap (fun _ ht hg hl => small_lines_rigid hg ht hl)
  obtain ⟨k,hk⟩ := stable_at_some_step h
  exact ⟨step k,step_pos k,hk⟩

/-- In the enlarged plane comparison any reduction to a lattice of lines
of density at most one can now be discharged unconditionally. -/
theorem comparison_three_of_extension (ext : ExtendedStep) : MainThree := by
  have h := Limiting.gap ext (by
    intro Z ht hg hx
    exact hx.elim (fun h => h.rigid hg) (small_lines_rigid hg ht))
  obtain ⟨k,hk⟩ := stable_at_some_step h
  exact ⟨step k,step_pos k,hk⟩

end Projected
