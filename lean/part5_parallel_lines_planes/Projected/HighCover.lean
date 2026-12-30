-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.HighPhase
public import Projected.MiddleArea
public import Projected.Deep

/-!
# Strict and critical covering
Version 1.00. The sole unresolved case of strict covering has prescribed Gram-Schmidt lengths.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace Matrix

variable {a b c v : E4}

def Critical (a b c : E4) : Prop :=
  ‖a‖^2 = 1 ∧ ‖shadow a b‖^2 = 1 ∧ covol ![a,b,c]^2 = maximumD

namespace Reduced

variable (h : Reduced a b c v)
include h

theorem along_first (m : ℤ) : ‖a‖^2 ≤ ‖b + (m:ℝ) • a‖^2 := by
  have hmem : b + (m:ℝ) • a ∈ Set.range (shift ![a,b,c]) :=
    ⟨![m,1,0], by simp [shift, Fin.sum_univ_three, add_comm]⟩
  have hn : b + (m:ℝ) • a ≠ 0 := by
    intro he
    have hh := congrArg (shadow a) he
    simp [shadow_add, shadow_smul, shadow_self, shadow_zero, h.second] at hh
  exact pow_le_pow_left₀ (norm_nonneg _) (h.shortest.2 _ hmem hn) 2

theorem strong_of_plane {R : ℝ}
    (hc : ∀ s t : ℝ, ∃ i j : ℤ, ‖(s-i) • a + (t-j) • b‖^2 ≤ R)
    (hr : R + (covol ![a,b,c]^2 / (‖a‖^2 * ‖shadow a b‖^2))/4 +
      1/(16*covol ![a,b,c]^2) < 1) :
    StrongCover ![a,b,c] v := by
  rw [← h.third_eq] at hr
  refine ⟨_,hr,fun w => ?_⟩
  rw [← add_assoc]
  exact exists_shift_rounding_of_planar h.normal hc w

theorem cover_cases : StrongCover ![a,b,c] v ∨ Critical a b c := by
  let u := ‖a‖^2 * ‖shadow a b‖^2
  let D := covol ![a,b,c]^2
  have hD : 1 < D := h.determinant_bounds.1
  have hmax : D ≤ maximumD := h.determinant_bounds.2
  obtain ⟨hr,he⟩ := rectangle_bound hD.le hmax
  have hr' : 1/(16*D) = (1/(4*D))/4 := by ring
  rcases lt_trichotomy u 1 with hu | hu | hu
  · exact Or.inl (h.strict_small hu)
  · rcases middle_area_strict_or_eq h.x_lower h.lifts.1 h.along_first hu with
      ⟨R,hR,hcov⟩ | ⟨hx,hy⟩
    · left
      apply h.strong_of_plane hcov
      change R + D / u / 4 + 1/(16*D) < 1
      rw [hu,div_one,hr']
      linarith
    rcases hmax.eq_or_lt with hd|hd
    · exact Or.inr ⟨hx,hy,hd⟩
    left
    apply h.strong_of_plane (exists_middle_area_rounding h.x_lower h.lifts.1 h.along_first hu.ge)
    change (1+u)/4 + D / u / 4 + 1/(16*D) < 1
    rw [hu,div_one,hr']
    exact (by linarith only [hr.lt_of_ne (mt he hd.ne)])
  · left
    rcases lt_trichotomy u D with hlt | heq | hgt
    · exact h.strong_of_plane (exists_middle_area_rounding h.x_lower h.lifts.1 h.along_first hu.le)
        (middle_area_strict hu hlt hmax)
    · rcases hmax.eq_or_lt with hd|hd
      · exact h.strict_equal heq hd
      apply h.strong_of_plane (exists_middle_area_rounding h.x_lower h.lifts.1 h.along_first hu.le)
      change (1+u)/4 + D / u / 4 + 1/(16*D) < 1
      rw [heq, div_self (by linarith : D ≠ 0), hr']
      linarith only [hr.lt_of_ne (mt he hd.ne)]
    · exact h.strict_tall hgt

theorem critical_data (hc : Critical a b c) :
    let W := (1/(2*covol ![a,b,c]))/2
    StripCovered ![a,b,c] v W ∧
      1-W^2 = 1/2 + ‖orthThird a b c‖^2/4 ∧
      0 < ‖orthThird a b c‖^2 ∧ 4*W < 1 := by
  intro W
  obtain ⟨hx,hy,hd⟩ := hc
  have hz := h.third_eq
  rw [hx,hy,one_mul,div_one] at hz
  have hbound := (small_area_covering_eq_iff (u := 1) (by norm_num) le_rfl
    h.determinant_bounds.1.le h.determinant_bounds.2).mpr ⟨rfl,hd⟩
  simp only [sub_self, Real.sqrt_zero, add_zero, mul_one] at hbound
  have hw : W^2 = 1/(16*covol ![a,b,c]^2) := by unfold W; ring
  have he : 1-W^2 = 1/2 + ‖orthThird a b c‖^2/4 := by
    rw [hw,hz]; linarith
  refine ⟨stripCovered_of_sq (D := 1/2 + ‖orthThird a b c‖^2/4) (by linarith) ?_,
    he, hz.symm ▸ zero_lt_one.trans h.determinant_bounds.1, ?_⟩
  · intro w
    obtain ⟨n,hn⟩ := shortest_rounding h.normal h.shortest h.second w
    rw [hx,hy] at hn
    exact ⟨n,by linarith only [hn]⟩
  · have hp := h.low
    unfold W
    have hpos : 0 < covol ![a,b,c] := zero_lt_one.trans hp
    field_simp
    linarith

end Reduced
end Projected
