-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Horizontal

/-!
# Coordinates in the horizontal plane
Version 1.00. Horizontal vectors pair with arbitrary ambient frequencies through two coordinates.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality
open scoped InnerProductSpace Matrix

set_option autoImplicit false

variable {a u b : Pair} {x : E4}

theorem Axes.eq_sum_hcoords (hu : Axes a u) (ha : LinearIndependent ℝ a)
    (hx : horizontal a x) : x = ∑ i, hcoords u x i • u i := by
  have hmem := (horizontal_span ha hu.1.linearIndependent hu.2 x).mp hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  simp only [hcoords, hu.1.inner_right_fintype]

theorem Axes.hcoords_injOn (hu : Axes a u) (ha : LinearIndependent ℝ a) :
    Set.InjOn (hcoords u) {x | horizontal a x} := by
  intro x hx y hy hxy
  rw [hu.eq_sum_hcoords ha hx, hxy, ← hu.eq_sum_hcoords ha hy]

/-- Only the first vector needs to lie in the plane. -/
theorem Axes.inner_eq_sum_hcoords (hu : Axes a u) (ha : LinearIndependent ℝ a)
    (hx : horizontal a x) (y : E4) :
    ⟪x, y⟫_ℝ = ∑ i, hcoords u x i * hcoords u y i := by
  conv_lhs => rw [hu.eq_sum_hcoords ha hx]
  simp only [sum_inner, real_inner_smul_left, hcoords]

theorem Axes.sum_sq_hcoords (hu : Axes a u) (ha : LinearIndependent ℝ a)
    (hx : horizontal a x) : ∑ i, (hcoords u x i) ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hu.inner_eq_sum_hcoords ha hx x]
  simp only [sq]

/-- The Gram matrix factors through the coordinate matrix even for a dependent pair. -/
theorem Axes.abs_det_planeMatrix (hu : Axes a u) (ha : LinearIndependent ℝ a)
    (hb : ∀ i, horizontal a (b i)) : |(planeMatrix u b).det| = area b := by
  have hgram : Matrix.gram ℝ b = (planeMatrix u b)ᵀ * planeMatrix u b := by
    ext i j
    rw [Matrix.gram_apply, Matrix.mul_apply]
    exact hu.inner_eq_sum_hcoords ha (hb i) (b j)
  calc
    _ = Real.sqrt (Matrix.gram ℝ b).det := by
      rw [hgram, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]
    _ = area b := by
      rw [Matrix.det_fin_two]
      simp [area, real_inner_comm (b 0) (b 1), sq]

theorem Axes.det_planeMatrix_ne_zero (hu : Axes a u) (ha : LinearIndependent ℝ a)
    (hb : InPlane a b) : (planeMatrix u b).det ≠ 0 := by
  rw [← abs_pos, hu.abs_det_planeMatrix ha hb.2, area_pos_iff]
  exact hb.1

theorem hcoords_shift₂ (u b : Pair) (m : Label) :
    hcoords u (shift₂ b m) = (planeMatrix u b).mulVec ![(m.1 : ℝ), (m.2 : ℝ)] := by
  funext i
  simp [hcoords, shift₂, inner_add_right, real_inner_smul_right, planeMatrix,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

end Projected
