-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.SharpDisk

/-!
# Exact covering radius of a reduced plane lattice
Version 1.00. Part IV, §8. The circumcenter attains the triangle rounding bound.
The two shear inequalities in `PlanePair.Reduced` allow either order of the lengths.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality
open scoped InnerProductSpace

set_option autoImplicit false

variable {a : Pair}

/-- Solve the two perpendicular bisector equations in the basis of the plane. -/
def triangleCenter (a : Pair) : E4 :=
  let U := ‖a 0‖ ^ 2
  let W := ‖a 1‖ ^ 2
  let L := ⟪a 0, a 1⟫_ℝ
  let D := U * W - L ^ 2
  (W * (U - L) / (2 * D)) • a 0 + (U * (W - L) / (2 * D)) • a 1

theorem triangleCenter_mem_span (a : Pair) :
    triangleCenter a ∈ Submodule.span ℝ (Set.range a) :=
  Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))

private theorem gram_det_pos (ha : LinearIndependent ℝ a) :
    0 < ‖a 0‖ ^ 2 * ‖a 1‖ ^ 2 - ⟪a 0, a 1⟫_ℝ ^ 2 :=
  Real.sqrt_pos.mp (area_pos_iff.mpr ha)

theorem triangleCenter_inner (ha : LinearIndependent ℝ a) (i : Fin 2) :
    ⟪triangleCenter a, a i⟫_ℝ = ‖a i‖ ^ 2 / 2 := by
  have hD := (gram_det_pos ha).ne'
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    simp only [triangleCenter, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm (a 0) (a 1)] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff (mul_ne_zero two_ne_zero hD)] <;> ring

theorem norm_sq_triangleCenter (ha : LinearIndependent ℝ a) :
    ‖triangleCenter a‖ ^ 2 = triangleRadiusSq (a 0) (a 1) := by
  have hD := gram_det_pos ha
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rhs; unfold triangleCenter
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    triangleCenter_inner ha, triangleCenter_inner ha]
  dsimp only [triangleRadiusSq]
  field_simp
  ring

/-- All three vertices are exactly one circumradius from the center. -/
theorem triangleCenter_dist_vertices (ha : LinearIndependent ℝ a) :
    let R := Real.sqrt (triangleRadiusSq (a 0) (a 1))
    dist (triangleCenter a) 0 = R ∧ ∀ i, dist (triangleCenter a) (a i) = R := by
  rw [← norm_sq_triangleCenter ha, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨dist_zero_right _, fun i => ?_⟩
  rw [dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, triangleCenter_inner ha]
  ring

private theorem int_mul_pred_nonneg (m : ℤ) : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
  suffices h : 0 ≤ m * (m - 1) by exact_mod_cast h
  rcases le_or_gt m 0 with hm | hm
  · exact mul_nonneg_of_nonpos_of_nonpos hm (by omega)
  · exact mul_nonneg hm.le (by omega)

/-- The open circumdisk contains no lattice point. For T(k) = k(k-1), the
excess squared distance is (U-L) T(m) + (W-L) T(n) + L T(m+n). -/
theorem triangleCenter_dist_shift₂_ge (ha : LinearIndependent ℝ a) (hr : PlanePair.Reduced a)
    (hL : 0 ≤ ⟪a 0, a 1⟫_ℝ) (z : Label) :
    Real.sqrt (triangleRadiusSq (a 0) (a 1)) ≤ dist (triangleCenter a) (shift₂ a z) := by
  rw [dist_eq_norm, ← norm_sq_triangleCenter ha, Real.sqrt_sq (norm_nonneg _)]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← sub_nonneg]
  have h (i : Fin 2) : 0 ≤ ‖a i‖ ^ 2 - ⟪a 0, a 1⟫_ℝ := by
    linarith only [hL, (le_abs_self _).trans (hr i)]
  refine le_trans (add_nonneg (add_nonneg
    (mul_nonneg (h 0) (int_mul_pred_nonneg z.1))
    (mul_nonneg (h 1) (int_mul_pred_nonneg z.2)))
    (mul_nonneg hL (int_mul_pred_nonneg (z.1 + z.2)))) (le_of_eq ?_)
  simp only [Int.cast_add, shift₂, norm_sub_sq_real, norm_add_sq_real, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, triangleCenter_inner ha, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The circumradius is the least radius of closed disks centered at lattice
points that cover the real span of the pair. -/
theorem isLeast_plane_covering_radius (ha : LinearIndependent ℝ a) (hr : PlanePair.Reduced a)
    (hL : 0 ≤ ⟪a 0, a 1⟫_ℝ) :
    IsLeast {R : ℝ | ∀ v ∈ Submodule.span ℝ (Set.range a), ∃ z, dist v (shift₂ a z) ≤ R}
      (Real.sqrt (triangleRadiusSq (a 0) (a 1))) := by
  constructor
  · intro v hv
    obtain ⟨z, hz⟩ := exists_shift₂_triangle (gram_det_pos ha) hv
    exact ⟨z, by rw [dist_eq_norm]; exact Real.le_sqrt_of_sq_le hz⟩
  · intro R hR
    obtain ⟨z, hz⟩ := hR _ (triangleCenter_mem_span a)
    exact (triangleCenter_dist_shift₂_ge ha hr hL z).trans hz

/-- The same covering radius in the horizontal-plane convention of `Covers`. -/
theorem isLeast_covers {b : Pair} (hb : LinearIndependent ℝ b) (ha : LinearIndependent ℝ a)
    (hor : ∀ i, horizontal b (a i)) (hr : PlanePair.Reduced a) (hL : 0 ≤ ⟪a 0, a 1⟫_ℝ) :
    IsLeast {R : ℝ | Covers b a R} (Real.sqrt (triangleRadiusSq (a 0) (a 1))) := by
  simp only [Covers, horizontal_span hb ha hor]
  exact isLeast_plane_covering_radius ha hr hL

end Projected
