-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Definitions

/-!
# Covering a plane by the two triangles of a lattice cell
Version 1.00. Part II, (1). Bound the barycentric mean of the squared
distances to the three vertices by the squared circumradius.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality
open scoped InnerProductSpace

set_option autoImplicit false

/-- Squared circumradius of the triangle with vertices `0, a, b` when the
Gram determinant is positive. -/
def triangleRadiusSq (a b : E4) : ℝ :=
  let U := ‖a‖ ^ 2
  let W := ‖b‖ ^ 2
  let L := ⟪a, b⟫_ℝ
  U * W * (U + W - 2 * L) / (4 * (U * W - L ^ 2))

/-- The same radius in the shear and perpendicular coordinates of Part II, §2. -/
theorem triangleRadiusSq_eq {a b : E4} {p Q : ℝ} (hU : 0 < ‖a‖ ^ 2)
    (hL : ⟪a, b⟫_ℝ = p * ‖a‖ ^ 2) (hW : ‖b‖ ^ 2 = Q + p ^ 2 * ‖a‖ ^ 2) :
    triangleRadiusSq a b = ‖b‖ ^ 2 * (Q + (1 - p) ^ 2 * ‖a‖ ^ 2) / (4 * Q) := by
  dsimp only [triangleRadiusSq]
  calc
    _ = (‖a‖ ^ 2 * (‖b‖ ^ 2 * (Q + (1 - p) ^ 2 * ‖a‖ ^ 2))) /
        (‖a‖ ^ 2 * (4 * Q)) := by
      rw [hL, hW]
      congr 1 <;> ring
    _ = _ := mul_div_mul_left _ _ hU.ne'

-- Complete the squares about the circumcenter, clearing the denominators.
private theorem mean_le_radius {U W L : ℝ} (hW : 0 ≤ W) (hD : 0 < U * W - L ^ 2)
    (x y : ℝ) :
    x * U + y * W - (x ^ 2 * U + 2 * x * y * L + y ^ 2 * W) ≤
      U * W * (U + W - 2 * L) / (4 * (U * W - L ^ 2)) := by
  have hU : 0 < U := by
    by_contra! h
    linarith only [hD, sq_nonneg L, mul_nonpos_of_nonpos_of_nonneg h hW]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hU
  rw [← sub_nonneg]
  calc
    0 ≤ (U * W - L ^ 2) * (2 * (U * x + L * y) - U) ^ 2 +
        (2 * (U * W - L ^ 2) * y - U * (W - L)) ^ 2 :=
      add_nonneg (mul_nonneg hD.le (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

private theorem min_le_mean (A B C : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ≤ 1) :
    min A (min B C) ≤ (1 - (x + y)) * A + x * B + y * C := by
  let m := min A (min B C)
  calc
    m = (1 - (x + y)) * m + x * m + y * m := by ring
    _ ≤ _ := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hxy))
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hx))
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hy)

variable {a b : E4} (hD : 0 < ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2)

include hD in
-- In the lower triangle the barycentric weights are 1 - x - y, x, y.
-- The weighted residuals sum to zero, so a common offset costs just ‖p‖².
private theorem triangle_vertex (p : E4) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ≤ 1) :
    ∃ i j : ℤ, ‖p + ((x - (i : ℝ)) • a + (y - (j : ℝ)) • b)‖ ^ 2 ≤
      ‖p‖ ^ 2 + triangleRadiusSq a b := by
  let F (s t : ℝ) := ‖p + (s • a + t • b)‖ ^ 2
  have h : min (F x y) (min (F (x - 1) y) (F x (y - 1))) ≤
      ‖p‖ ^ 2 + triangleRadiusSq a b := by
    refine (min_le_mean _ _ _ hx hy hxy).trans ?_
    refine le_trans ?_ (add_le_add le_rfl (mean_le_radius (sq_nonneg _) hD x y))
    apply le_of_eq
    simp only [F, norm_add_sq_real, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp only [min_le_iff] at h
  rcases h with h | h | h
  · exact ⟨0, 0, by simpa only [Int.cast_zero, sub_zero] using h⟩
  · exact ⟨1, 0, by simpa only [Int.cast_one, Int.cast_zero, sub_zero] using h⟩
  · exact ⟨0, 1, by simpa only [Int.cast_one, Int.cast_zero, sub_zero] using h⟩

include hD in
/-- Round both coefficients in a lattice cell, allowing a fixed offset.
Reflect the upper triangle through the center of the cell. -/
theorem exists_triangle_rounding_add (p : E4) (x y : ℝ) :
    ∃ i j : ℤ, ‖p + ((x - (i : ℝ)) • a + (y - (j : ℝ)) • b)‖ ^ 2 ≤
      ‖p‖ ^ 2 + triangleRadiusSq a b := by
  by_cases h : Int.fract x + Int.fract y ≤ 1
  · obtain ⟨i, j, hij⟩ := triangle_vertex hD p (Int.fract_nonneg x) (Int.fract_nonneg y) h
    refine ⟨⌊x⌋ + i, ⌊y⌋ + j, ?_⟩
    rw [Int.cast_add, Int.cast_add, sub_add_eq_sub_sub, sub_add_eq_sub_sub]
    exact hij
  · obtain ⟨i, j, hij⟩ := triangle_vertex hD (-p)
      (sub_nonneg.mpr (Int.fract_lt_one x).le) (sub_nonneg.mpr (Int.fract_lt_one y).le)
      (by linarith only [h])
    refine ⟨⌊x⌋ + 1 - i, ⌊y⌋ + 1 - j, ?_⟩
    rw [norm_neg p] at hij
    refine le_trans (le_of_eq ?_) hij
    rw [← norm_neg (p + _), Int.cast_sub, Int.cast_sub, Int.cast_add, Int.cast_add,
      Int.cast_one, Int.fract, Int.fract]
    congr 2
    module

include hD in
/-- The geometric covering bound in Part II, (1), in basis coordinates. -/
theorem exists_triangle_rounding (x y : ℝ) :
    ∃ i j : ℤ, ‖(x - (i : ℝ)) • a + (y - (j : ℝ)) • b‖ ^ 2 ≤
      ‖a‖ ^ 2 * ‖b‖ ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * ⟪a, b⟫_ℝ) /
        (4 * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2)) := by
  simpa [triangleRadiusSq] using exists_triangle_rounding_add hD 0 x y

/-- Every transverse frequency has a representative modulo the reciprocal
lattice with squared norm at most the squared circumradius. -/
theorem exists_shift₂_triangle {v : Pair}
    (hdet : 0 < ‖v 0‖ ^ 2 * ‖v 1‖ ^ 2 - ⟪v 0, v 1⟫_ℝ ^ 2)
    {ξ : E4} (hξ : ξ ∈ Submodule.span ℝ (Set.range v)) :
    ∃ z : Label, ‖ξ - shift₂ v z‖ ^ 2 ≤ triangleRadiusSq (v 0) (v 1) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hξ
  obtain ⟨i, j, hij⟩ := exists_triangle_rounding hdet (c 0) (c 1)
  refine ⟨(i, j), ?_⟩
  rw [← hc, Fin.sum_univ_two, shift₂, add_sub_add_comm, ← sub_smul, ← sub_smul]
  exact hij

end Projected
