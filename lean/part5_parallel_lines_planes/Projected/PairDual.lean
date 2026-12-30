-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Horizontal
public import Projected.PlaneCompact

/-!
# Dual bases in a horizontal plane
Version 1.00. Inverting the Gram matrix gives the reciprocal area and the dual lattice.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality
open scoped InnerProductSpace Matrix

set_option autoImplicit false

variable {a b d : Pair}

private theorem eq_of_horizontal_inner_eq (ha : LinearIndependent ℝ a) (hb : InPlane a b)
    {x y : E4} (hx : horizontal a x) (hy : horizontal a y)
    (h : ∀ j, ⟪x, b j⟫_ℝ = ⟪y, b j⟫_ℝ) : x = y := by
  have hm := (horizontal_span ha hb.1 hb.2 (x - y)).mp
    (fun i => by rw [inner_sub_right, hx i, hy i, sub_zero])
  have ho : Submodule.span ℝ (Set.range b) ≤
      (Submodule.span ℝ ({x - y} : Set E4)).orthogonal := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [real_inner_comm, inner_sub_left, h j, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (ho hm)))

/-- Pairing with the original basis recovers both integer coordinates. -/
theorem range_shift₂_eq_planeDual_of_pairing (ha : LinearIndependent ℝ a)
    (hb : InPlane a b) (hd : InPlane a d)
    (h : ∀ i j, ⟪d i, b j⟫_ℝ = if i = j then 1 else 0) :
    Set.range (shift₂ d) = planeDual a b := by
  have hor (z : Label) : horizontal a (shift₂ d z) := by
    intro i
    simp [shift₂, inner_add_right, real_inner_smul_right, hd.2 0 i, hd.2 1 i]
  have hcoord (m : Fin 2 → ℤ) (j : Fin 2) :
      ⟪shift₂ d (m 0, m 1), b j⟫_ℝ = (m j : ℝ) := by
    fin_cases j <;> simp [shift₂, inner_add_left, real_inner_smul_left, h]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨hor z, fun j => ⟨_, hcoord ![z.1, z.2] j⟩⟩
  · rintro ⟨hx, hi⟩
    choose m hm using hi
    exact ⟨(m 0, m 1), eq_of_horizontal_inner_eq ha hb (hor _) hx
      (fun j => (hcoord m j).trans (hm j).symm)⟩

/-- A horizontal basis has a dual basis of reciprocal area in the same plane. -/
theorem exists_pair_dual (ha : LinearIndependent ℝ a) (hb : InPlane a b) :
    ∃ d : Pair, InPlane a d ∧ area d * area b = 1 ∧
      (∀ i j, ⟪d i, b j⟫_ℝ = if i = j then 1 else 0) ∧
      Set.range (shift₂ d) = planeDual a b := by
  let M := (Matrix.gram ℝ b)⁻¹
  have hpos : 0 < (Matrix.gram ℝ b).det :=
    (Matrix.posDef_gram_iff_linearIndependent.mpr hb.1).det_pos
  have hM : M * Matrix.gram ℝ b = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.ne')
  let d : Pair := fun i => ∑ k, M i k • b k
  have hp (i j : Fin 2) : ⟪d i, b j⟫_ℝ = if i = j then 1 else 0 := by
    simpa only [d, sum_inner, real_inner_smul_left, Matrix.mul_apply, Matrix.gram_apply,
      Matrix.one_apply] using congrArg (fun A => A i j) hM
  have hgram : Matrix.gram ℝ d = M := by
    ext i j
    rw [Matrix.gram_apply, real_inner_comm]
    change ⟪d j, ∑ k, M i k • b k⟫_ℝ = M i j
    simp only [inner_sum, real_inner_smul_right, hp, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have harea : area d * area b = 1 := by
    have hs (p : Pair) : area p = Real.sqrt (Matrix.gram ℝ p).det := by
      rw [Matrix.det_fin_two]
      simp [area, real_inner_comm (p 0) (p 1), pow_two]
    rw [hs, hs, mul_comm, ← Real.sqrt_mul hpos.le, mul_comm, ← Matrix.det_mul, hgram,
      hM, Matrix.det_one, Real.sqrt_one]
  have hd : InPlane a d := by
    constructor
    · apply area_pos_iff.mp
      exact pos_of_mul_pos_left (by rw [harea]; exact one_pos) (area_pos_iff.mpr hb.1).le
    · intro i j
      simp only [d, inner_sum, real_inner_smul_right, fun k => hb.2 k j, mul_zero,
        Finset.sum_const_zero]
  exact ⟨d, hd, harea, hp, range_shift₂_eq_planeDual_of_pairing ha hb hd hp⟩

private theorem mem_planeDual_iff_range {x : E4} :
    x ∈ planeDual a b ↔ horizontal a x ∧
      ∀ y ∈ Set.range (shift₂ b), ∃ n : ℤ, ⟪x, y⟫_ℝ = (n : ℝ) := by
  constructor
  · rintro ⟨hx, hi⟩
    refine ⟨hx, ?_⟩
    rintro _ ⟨z, rfl⟩
    obtain ⟨m, hm⟩ := hi 0
    obtain ⟨n, hn⟩ := hi 1
    exact ⟨z.1 * m + z.2 * n, by
      simp [shift₂, inner_add_right, real_inner_smul_right, hm, hn]⟩
  · exact fun ⟨hx, hi⟩ => ⟨hx, fun j => hi _ (mem_range_shift₂ b j)⟩

/-- Any generators of the reciprocal lattice have the original lattice as their dual. -/
theorem range_shift₂_eq_planeDual_symm (ha : LinearIndependent ℝ a) (hb : InPlane a b)
    (h : Set.range (shift₂ d) = planeDual a b) :
    Set.range (shift₂ b) = planeDual a d := by
  obtain ⟨c, hc, _, hp, hr⟩ := exists_pair_dual ha hb
  have he : planeDual a c = planeDual a d := by
    ext x
    rw [mem_planeDual_iff_range, mem_planeDual_iff_range, hr, h]
  rw [← he]
  apply range_shift₂_eq_planeDual_of_pairing ha hc hb
  intro i j
  rw [real_inner_comm, hp]
  simp only [eq_comm]

theorem range_shift₂_eq_planeDual_iff (ha : LinearIndependent ℝ a) (hb : InPlane a b)
    (hd : InPlane a d) :
    Set.range (shift₂ d) = planeDual a b ↔ Set.range (shift₂ b) = planeDual a d :=
  ⟨range_shift₂_eq_planeDual_symm ha hb, range_shift₂_eq_planeDual_symm ha hd⟩

end Projected
