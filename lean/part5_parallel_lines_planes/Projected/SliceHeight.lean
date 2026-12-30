-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Gram
public import Projected.ReducedCover

/-!
# Rounding in parallel plane sections
Version 1.00. Part V, Sections 2–3. Keep the layer index fixed for spectral
estimates, then choose the nearest layer for the covering bound.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace Matrix

set_option autoImplicit false

private theorem inner_shadow_eq_zero (x y : E4) : ⟪x, shadow x y⟫_ℝ = 0 := by
  by_cases hx : x = 0
  · rw [hx, inner_zero_left]
  rw [shadow, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), sub_self]

theorem orthThird_perp (a b c : E4) :
    ⟪a, orthThird a b c⟫_ℝ = 0 ∧ ⟪b, orthThird a b c⟫_ℝ = 0 := by
  have ha : ⟪a, orthThird a b c⟫_ℝ = 0 := by
    rw [orthThird, shadow, inner_sub_right, real_inner_smul_right,
      inner_shadow_eq_zero, inner_shadow_eq_zero, mul_zero, sub_zero]
  have hb : ⟪shadow a b, orthThird a b c⟫_ℝ = 0 :=
    inner_shadow_eq_zero (shadow a b) (shadow a c)
  rw [shadow, inner_sub_left, real_inner_smul_left, ha, mul_zero, sub_zero] at hb
  exact ⟨ha, hb⟩

variable {a b c v : E4} {R : ℝ}

/-- Round in layer `j` after absorbing the planar part of `(r - j) • c` into
the first two coefficients. Only the perpendicular height contributes extra error. -/
theorem exists_slice_rounding
    (hR : ∀ x y : ℝ, ∃ i l : ℤ, ‖(x - i) • a + (y - l) • b‖ ^ 2 ≤ R)
    (s t r : ℝ) (j : ℤ) :
    ∃ i l : ℤ, ‖(s - i) • a + (t - l) • b + (r - j) • c‖ ^ 2 ≤
      R + (r - j) ^ 2 * ‖orthThird a b c‖ ^ 2 := by
  let β := ⟪shadow a b, shadow a c⟫_ℝ / ‖shadow a b‖ ^ 2
  let α := ⟪a, c⟫_ℝ / ‖a‖ ^ 2 - β * (⟪a, b⟫_ℝ / ‖a‖ ^ 2)
  let x := s + (r - j) * α
  let y := t + (r - j) * β
  obtain ⟨i, l, hil⟩ := hR x y
  have herr : (s - i) • a + (t - l) • b + (r - j) • c =
      (x - i) • a + (y - l) • b + (r - j) • orthThird a b c := by
    dsimp only [x, y, α, β, orthThird, shadow]
    module
  obtain ⟨ha, hb⟩ := orthThird_perp a b c
  have hperp : ⟪(x - i) • a + (y - l) • b, (r - j) • orthThird a b c⟫_ℝ = 0 := by
    simp [inner_add_left, real_inner_smul_left, real_inner_smul_right, ha, hb]
  refine ⟨i, l, ?_⟩
  rw [herr, norm_add_sq_real, hperp, mul_zero, add_zero, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  exact add_le_add hil le_rfl

/-- Rounding the third coefficient to the nearest integer adds at most
one quarter of the squared spacing between adjacent planes. -/
theorem exists_shift_rounding_of_planar (hn : NormalFrame v ![a,b,c])
    (hR : ∀ x y : ℝ, ∃ i l : ℤ, ‖(x - i) • a + (y - l) • b‖ ^ 2 ≤ R) (w : E4) :
    ∃ m : Fin 3 → ℤ, ‖w - shift ![a,b,c] m‖ ^ 2 ≤
      ⟪v, w⟫_ℝ ^ 2 + R + ‖orthThird a b c‖ ^ 2 / 4 := by
  have hmem : shadow v w ∈ Submodule.span ℝ (Set.range ![a,b,c]) :=
    (Set.ext_iff.mp (frame_span_eq_of_normal hn.2.1 hn.1 hn.2.2) _).mpr
      (inner_shadow_eq_zero v w)
  obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  let j := round (p 2)
  obtain ⟨i, l, hil⟩ := exists_slice_rounding (c := c) hR (p 0) (p 1) (p 2) j
  let m : Fin 3 → ℤ := ![i,l,j]
  have hperp : ⟪v, shift ![a,b,c] m⟫_ℝ = 0 := by
    simp [shift, inner_sum, real_inner_smul_right, hn.2.2]
  have herr : shadow v (w - shift ![a,b,c] m) =
      (p 0 - i) • a + (p 1 - l) • b + (p 2 - j) • c := by
    have hfix : shadow v (shift ![a,b,c] m) = shift ![a,b,c] m := by
      rw [shadow, hperp, zero_div, zero_smul, sub_zero]
    rw [shadow_sub, hfix, ← hp, shift, Fin.sum_univ_three, Fin.sum_univ_three]
    change p 0 • a + p 1 • b + p 2 • c - ((i : ℝ) • a + (l : ℝ) • b + (j : ℝ) • c) = _
    module
  have hg := shadow_gram v (w - shift ![a,b,c] m)
  rw [hn.1, one_pow, one_mul, one_mul, inner_sub_right, hperp, sub_zero, herr] at hg
  refine ⟨m, ?_⟩
  rw [add_assoc, ← sub_le_iff_le_add', ← hg]
  refine hil.trans (add_le_add le_rfl ?_)
  have hj := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round (p 2)) 2
  rw [sq_abs] at hj
  exact (mul_le_mul_of_nonneg_right hj (sq_nonneg ‖orthThird a b c‖)).trans_eq (by ring)

/-- The first two columns inherit the minimum bound. The planar estimate
therefore applies in their original coordinates, even before reduction. -/
theorem exists_frame_pair_rounding (hi : LinearIndependent ℝ ![a,b,c])
    (hm : MinLength (Set.range (shift ![a,b,c])) 1)
    (hu : ‖a‖ ^ 2 * ‖shadow a b‖ ^ 2 ≤ 1) (x y : ℝ) :
    ∃ i l : ℤ, ‖(x - i) • a + (y - l) • b‖ ^ 2 ≤
      1 / (2 * (1 + Real.sqrt (1 - ‖a‖ ^ 2 * ‖shadow a b‖ ^ 2))) := by
  have hi₂ : LinearIndependent ℝ ![a,b] := by
    have he : ![a,b] = ![a,b,c] ∘ Fin.castSucc := by
      funext k
      fin_cases k <;> rfl
    rw [he]
    exact hi.comp _ (Fin.castSucc_injective 2)
  have hs (m : Label) (hne : m ≠ 0) : 1 ≤ ‖shift₂ ![a,b] m‖ := by
    refine hm.2 _ ⟨![m.1,m.2,0], ?_⟩ (shift₂_ne_zero hi₂ hne)
    simp [shift, Fin.sum_univ_three, shift₂]
  have he : area ![a,b] = Real.sqrt (‖a‖ ^ 2 * ‖shadow a b‖ ^ 2) := by
    rw [shadow_gram]
    rfl
  have harea : area ![a,b] ≤ 1 := he.trans_le ((Real.sqrt_le_sqrt hu).trans_eq Real.sqrt_one)
  have h := exists_pair_rounding hi₂ harea hs x y
  rw [he, Real.sq_sqrt (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at h
  exact h

/-- Part V, Section 2. The normal component, planar covering bound and
nearest-layer error contribute separately to the squared distance. -/
theorem exists_slice_height (hn : NormalFrame v ![a,b,c])
    (hm : MinLength (Set.range (shift ![a,b,c])) 1)
    (hu : ‖a‖ ^ 2 * ‖shadow a b‖ ^ 2 ≤ 1) (w : E4) :
    ∃ m : Fin 3 → ℤ, ‖w - shift ![a,b,c] m‖ ^ 2 ≤
      ⟪v, w⟫_ℝ ^ 2 + 1 / (2 * (1 + Real.sqrt (1 - ‖a‖ ^ 2 * ‖shadow a b‖ ^ 2))) +
        ‖orthThird a b c‖ ^ 2 / 4 :=
  exists_shift_rounding_of_planar hn (exists_frame_pair_rounding hn.2.1 hm hu) w

end Projected
