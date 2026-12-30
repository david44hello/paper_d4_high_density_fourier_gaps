-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.PlaneCompact
public import Projected.Triangle
public import Projected.Circum

/-!
# Covering by a plane lattice of minimum at least one
Version 1.00. Part II, (1). Round in an ordered reduced basis and transfer
the estimate to the original coordinates using equality of the two lattices.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality
open scoped InnerProductSpace

set_option autoImplicit false

private theorem rounding_nonneg_inner {a b : E4} {D : ℝ}
    (hU : 1 ≤ ‖a‖ ^ 2) (hUW : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2)
    (hL : 0 ≤ ⟪a, b⟫_ℝ) (hred : ⟪a, b⟫_ℝ ≤ ‖a‖ ^ 2 / 2)
    (hdet : ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 = D) (hD : 0 < D) (hD₁ : D ≤ 1)
    (x y : ℝ) :
    ∃ i j : ℤ, ‖(x - (i : ℝ)) • a + (y - (j : ℝ)) • b‖ ^ 2 ≤
      1 / (2 * (1 + Real.sqrt (1 - D))) := by
  have hU₀ := zero_lt_one.trans_le hU
  let p := ⟪a, b⟫_ℝ / ‖a‖ ^ 2
  let Q := ‖b‖ ^ 2 - p ^ 2 * ‖a‖ ^ 2
  have hp : 0 ≤ p := div_nonneg hL hU₀.le
  have hp' : p ≤ 1 / 2 := (div_le_iff₀ hU₀).mpr (by linarith only [hred])
  have hLp : ⟪a, b⟫_ℝ = p * ‖a‖ ^ 2 := (div_mul_cancel₀ _ hU₀.ne').symm
  have hW : ‖b‖ ^ 2 = Q + p ^ 2 * ‖a‖ ^ 2 := (sub_add_cancel _ _).symm
  have hQ : D = ‖a‖ ^ 2 * Q := by
    rw [← hdet, hLp, hW]
    ring
  obtain ⟨i, j, hij⟩ := exists_triangle_rounding (hdet.symm ▸ hD) x y
  refine ⟨i, j, hij.trans ?_⟩
  change triangleRadiusSq a b ≤ _
  rw [triangleRadiusSq_eq hU₀ hLp hW]
  exact circum_le hU hp hp' hQ hD₁ hW hUW

/-- The ordered estimate in Gram coordinates. Reversing the second generator
also negates its input coefficient and the corresponding integer output. -/
theorem exists_reduced_rounding_of_det {a b : E4} {D : ℝ}
    (hU : 1 ≤ ‖a‖ ^ 2) (hUW : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2)
    (hred : |⟪a, b⟫_ℝ| ≤ ‖a‖ ^ 2 / 2)
    (hdet : ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 = D) (hD : 0 < D) (hD₁ : D ≤ 1)
    (x y : ℝ) :
    ∃ i j : ℤ, ‖(x - (i : ℝ)) • a + (y - (j : ℝ)) • b‖ ^ 2 ≤
      1 / (2 * (1 + Real.sqrt (1 - D))) := by
  rcases le_total 0 ⟪a, b⟫_ℝ with h | h
  · exact rounding_nonneg_inner hU hUW h ((le_abs_self _).trans hred) hdet hD hD₁ x y
  · obtain ⟨i, j, hij⟩ := rounding_nonneg_inner (b := -b) hU (by simpa using hUW)
      (by rw [inner_neg_right]; exact neg_nonneg.mpr h)
      (by rw [inner_neg_right, ← abs_of_nonpos h]; exact hred)
      (by rw [norm_neg, inner_neg_right, neg_sq]; exact hdet) hD hD₁ x (-y)
    refine ⟨i, -j, ?_⟩
    rw [Int.cast_neg, sub_neg_eq_add]
    rwa [smul_neg, ← neg_smul, neg_sub, sub_neg_eq_add, add_comm (j : ℝ)] at hij

private theorem det_eq_area_sq {a : Pair} (h : 0 < area a ^ 2) :
    ‖a 0‖ ^ 2 * ‖a 1‖ ^ 2 - ⟪a 0, a 1⟫_ℝ ^ 2 = area a ^ 2 := by
  have ha : 0 < area a := lt_of_le_of_ne (Real.sqrt_nonneg _) (sq_pos_iff.mp h).symm
  exact (Real.sq_sqrt (Real.sqrt_pos.mp ha).le).symm

/-- Part II, (1) for an already ordered pair. The shear may have either sign. -/
theorem exists_reduced_rounding {a : Pair} (ha : area a ≤ 1)
    (hU : 1 ≤ ‖a 0‖ ^ 2) (hUW : ‖a 0‖ ^ 2 ≤ ‖a 1‖ ^ 2)
    (hp : |⟪a 0, a 1⟫_ℝ / ‖a 0‖ ^ 2| ≤ 1 / 2) (x y : ℝ) :
    ∃ i j : ℤ, ‖(x - (i : ℝ)) • a 0 + (y - (j : ℝ)) • a 1‖ ^ 2 ≤
      1 / (2 * (1 + Real.sqrt (1 - area a ^ 2))) := by
  have hU₀ := zero_lt_one.trans_le hU
  have hW₀ := hU₀.trans_le hUW
  rw [abs_div, abs_of_pos hU₀, div_le_iff₀ hU₀] at hp
  have hred : |⟪a 0, a 1⟫_ℝ| ≤ ‖a 0‖ ^ 2 / 2 := by linarith only [hp]
  have hD : 0 < area a ^ 2 :=
    lt_of_lt_of_le (by positivity) (area_sq_of_reduced hred (by linarith only [hred, hUW]))
  exact exists_reduced_rounding_of_det hU hUW hred (det_eq_area_sq hD) hD
    (pow_le_one₀ (Real.sqrt_nonneg _) ha) x y

/-- An arbitrary rounding bound transfers across equality of the integer
ranges. Expand each original generator in the new basis, then bring the
rounded lattice point back to the original basis. -/
theorem rounding_of_range_eq {a b : Pair} {R : ℝ}
    (hr : Set.range (shift₂ b) = Set.range (shift₂ a))
    (hb : ∀ x y : ℝ, ∃ i j : ℤ, ‖(x - (i : ℝ)) • b 0 + (y - (j : ℝ)) • b 1‖ ^ 2 ≤ R)
    (x y : ℝ) :
    ∃ i j : ℤ, ‖(x - (i : ℝ)) • a 0 + (y - (j : ℝ)) • a 1‖ ^ 2 ≤ R := by
  have hmem (k : Fin 2) : a k ∈ Set.range (shift₂ b) := hr.symm ▸ mem_range_shift₂ a k
  obtain ⟨m, hm⟩ := hmem 0
  obtain ⟨n, hn⟩ := hmem 1
  obtain ⟨i, j, hij⟩ := hb (x * m.1 + y * n.1) (x * m.2 + y * n.2)
  have hback : shift₂ b (i, j) ∈ Set.range (shift₂ a) := hr ▸ Set.mem_range_self _
  obtain ⟨⟨s, t⟩, hst⟩ := hback
  refine ⟨s, t, le_trans (le_of_eq ?_) hij⟩
  change (s : ℝ) • a 0 + (t : ℝ) • a 1 = (i : ℝ) • b 0 + (j : ℝ) • b 1 at hst
  rw [sub_smul x, sub_smul y, ← add_sub_add_comm, hst, ← hm, ← hn]
  simp only [shift₂]
  congr 2
  module

/-- Part II, (1) in the original lattice coordinates, without any assumption
on the order or signs of the generators. -/
theorem exists_pair_rounding {a : Pair} (hi : LinearIndependent ℝ a) (ha : area a ≤ 1)
    (hs : ∀ m : Label, m ≠ 0 → 1 ≤ ‖shift₂ a m‖) (x y : ℝ) :
    ∃ i j : ℤ, ‖(x - (i : ℝ)) • a 0 + (y - (j : ℝ)) • a 1‖ ^ 2 ≤
      1 / (2 * (1 + Real.sqrt (1 - area a ^ 2))) := by
  obtain ⟨b, he, hr, hl, h₀, h₁⟩ := exists_reduced_pair hi zero_lt_one hs
  have hD : 0 < area a ^ 2 := lt_of_lt_of_le (by norm_num) (area_sq_lower hi hs)
  have hD₁ : area a ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) ha
  have hdet : ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - ⟪b 0, b 1⟫_ℝ ^ 2 = area a ^ 2 := by
    rw [← he]
    exact det_eq_area_sq (by rwa [he])
  refine rounding_of_range_eq hr ?_ x y
  intro u v
  rcases le_total (‖b 0‖ ^ 2) (‖b 1‖ ^ 2) with h | h
  · exact exists_reduced_rounding_of_det (one_le_pow₀ (hl 0)) h h₀ hdet hD hD₁ u v
  · rw [real_inner_comm] at h₁
    rw [mul_comm, real_inner_comm] at hdet
    obtain ⟨j, i, hij⟩ :=
      exists_reduced_rounding_of_det (one_le_pow₀ (hl 1)) h h₁ hdet hD hD₁ v u
    exact ⟨i, j, by rw [add_comm]; exact hij⟩

end Projected
