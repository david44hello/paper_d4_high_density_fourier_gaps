-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.PlaneCompact
public import FourierGaps.FullBasis

/-!
# Orthogonal planar bases in four dimensions
Version 1.00. The Gram determinant factors into two planar determinants.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace Matrix

set_option autoImplicit false

/-- The transverse pair followed by the horizontal pair. -/
def pairFrame (a b : Pair) : FourierGaps.Basis4 := ![a 0, a 1, b 0, b 1]

private theorem pairFrame_det_gram {a b : Pair} (hor : ∀ i, horizontal a (b i)) :
    (Matrix.gram ℝ (pairFrame a b)).det = (Matrix.gram ℝ a).det * (Matrix.gram ℝ b).det := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have hl (i : Fin 2) : pairFrame a b (e (.inl i)) = a i := by fin_cases i <;> rfl
  have hr (i : Fin 2) : pairFrame a b (e (.inr i)) = b i := by fin_cases i <;> rfl
  have hblocks : (Matrix.gram ℝ (pairFrame a b)).submatrix e e =
      Matrix.fromBlocks (Matrix.gram ℝ a) 0 0 (Matrix.gram ℝ b) := by
    ext i j
    cases i <;> cases j <;> simp only [Matrix.submatrix_apply, Matrix.gram_apply, hl, hr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    · exact hor _ _
    · rw [real_inner_comm]
      exact hor _ _
  rw [← Matrix.det_submatrix_equiv_self e, hblocks, Matrix.det_fromBlocks_zero₂₁]

private theorem vol4_eq_sqrt_gram (c : Basis4) :
    vol4 c = Real.sqrt (Matrix.gram ℝ c).det := by
  have hm : Matrix.gram ℝ c = (latticeMatrix c)ᵀ * latticeMatrix c := by
    ext i j
    rw [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Matrix.mul_apply, latticeMatrix, dotProduct, mul_comm]
  rw [hm, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs, vol4]

/-- Independent bases of mutually orthogonal planes give a full basis whose
volume is the product of the planar areas. -/
theorem pair_volume {a b : Pair} (ha : LinearIndependent ℝ a) (hb : LinearIndependent ℝ b)
    (hor : ∀ i, horizontal a (b i)) :
    LinearIndependent ℝ (pairFrame a b) ∧ vol4 (pairFrame a b) = area a * area b := by
  have harea (p : Pair) : Real.sqrt (Matrix.gram ℝ p).det = area p := by
    rw [Matrix.det_fin_two]
    simp [area, real_inner_comm (p 0) (p 1), pow_two]
  have hd (p : Pair) (hp : LinearIndependent ℝ p) : 0 < (Matrix.gram ℝ p).det := by
    rw [← Real.sqrt_pos, harea, area_pos_iff]
    exact hp
  constructor
  · apply Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ)
    rw [pairFrame_det_gram hor]
    exact (mul_pos (hd a ha) (hd b hb)).ne'
  · rw [vol4_eq_sqrt_gram, pairFrame_det_gram hor, Real.sqrt_mul (hd a ha).le, harea, harea]

/-- The horizontal vectors are exactly the real span of the second pair. -/
theorem horizontal_span {a b : Pair} (ha : LinearIndependent ℝ a) (hb : LinearIndependent ℝ b)
    (hor : ∀ i, horizontal a (b i)) :
    ∀ v : E4, horizontal a v ↔ v ∈ Submodule.span ℝ (Set.range b) := by
  have hm (v : E4) : horizontal a v ↔ v ∈ (Submodule.span ℝ (Set.range a)).orthogonal := by
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hv u hu
      have hle : Submodule.span ℝ (Set.range a) ≤
          (Submodule.span ℝ ({v} : Set E4)).orthogonal := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hv i)
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hu)
    · exact fun h i => h _ (Submodule.subset_span (Set.mem_range_self i))
  have heq : Submodule.span ℝ (Set.range b) = (Submodule.span ℝ (Set.range a)).orthogonal := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (hm _).mp (hor i)
    · symm
      apply Submodule.finrank_add_finrank_orthogonal'
      rw [finrank_span_eq_card ha, finrank_span_eq_card hb, Fintype.card_fin,
        finrank_euclideanSpace_fin]
  intro v
  rw [heq, hm]

end Projected
