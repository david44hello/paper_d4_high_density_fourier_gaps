-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Induction
public import Projected.LiftArc
public import Projected.LabelArc
public import Projected.Label2
public import Projected.PhaseLift

/-!
# The successive projection criterion
Version 1.00. One label survives on every layer when the squared gap exceeds the width bound.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality FourierGaps.Line
open scoped InnerProductSpace Classical Matrix

theorem BoxGap₂.character {A : Label → ℂ} {a b : E4} {R : ℝ}
    (h : BoxGap₂ A a b R) (ha : a ≠ 0) (hA : ∀ z, ‖A z‖ = 1)
    (hr : Width₂ (‖a‖^2) (‖shadow a b‖^2) < R) : Character₂ A := by
  obtain ⟨h₀,h₁⟩ := width₂_split hr
  choose s hs he using h.row_character ha hA h₀
  refine Character₂.of_layer_characters hA hs he ?_
  intro u hu
  obtain ⟨c,hc⟩ := lift_arc₂ ha h₁ u
  exact ⟨c,fun t hw => hc t (label_wave₂ h hA s hs he u hu t hw)⟩

/-- On a fixed basis the second harmonic is unnecessary when (10) holds. -/
theorem criterion_of_character {a b c : E4} {q : ℝ}
    (h : ∀ A : Triple → ℂ, (∀ z, ‖A z‖ = 1) →
      BoxGap₃ A a b c (1-q^2) → Character₃ A) : PhaseCriterion ![a,b,c] q :=
  fun A hA hgap _ => h A hA hgap

theorem frame_width {a b c : E4} (hi : LinearIndependent ℝ ![a,b,c])
    (hm : MinLength (Set.range (shift ![a,b,c])) 1)
    (ha : MinLength (Set.range (shift ![a,b,c])) ‖a‖)
    (hb : shadow a b ≠ 0)
    (hs : ∀ w ∈ Set.range (shift ![a,b,c]), shadow a w ≠ 0 → ‖shadow a b‖ ≤ ‖shadow a w‖)
    (hu : covol ![a,b,c] ≤ threshold)
    (hcase : covol ![a,b,c] ≤ 1 ∨ 47/50 ≤ ‖a‖^2 * ‖shadow a b‖^2) :
    Width₃ (‖a‖^2) (‖shadow a b‖^2) (‖orthThird a b c‖^2) <
      1 - (1 / (2 * covol ![a,b,c]))^2 := by
  have hne := norm_pos_iff.mp ha.1
  have hx : 1 ≤ ‖a‖ := hm.2 _ (LayerFrame.mem ![a,b,c] 0) hne
  obtain ⟨hy,hz⟩ := lengths_bounds hi ha hb hs
  have hprod := lengths_product hi hne hb
  have hc : (‖a‖^2)^3 ≤ 2 * covol ![a,b,c]^2 := by
    rw [← pow_mul]; exact hermite_three hi ha
  have hlo : 1/2 ≤ covol ![a,b,c]^2 := by linarith [hermite_three hi hm]
  have hpos := LayerFrame.covol_pos hi
  have hhi : covol ![a,b,c]^2 ≤ 1 + Real.sqrt 3 / 2 := by
    refine (pow_le_pow_left₀ hpos.le hu 2).trans ?_
    unfold threshold
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hcase' := hcase.imp_left fun h => pow_le_one₀ hpos.le h (n := 2)
  rw [div_pow, one_pow, mul_pow, show (2:ℝ)^2 = 4 by norm_num]
  exact wide_width (one_le_pow₀ hx) hy hz hprod hc hlo hhi hcase'

end Projected
