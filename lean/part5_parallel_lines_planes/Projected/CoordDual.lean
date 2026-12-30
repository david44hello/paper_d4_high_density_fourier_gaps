-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Coordinates
public import Projected.PlanePoisson

/-!
# Horizontal coordinates of the dual lattice
Version 1.00. Identify the frequencies in planar Poisson summation with the
ambient horizontal dual, preserving the phase of any translation.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality
open scoped InnerProductSpace Matrix

set_option autoImplicit false

variable {a u b : Pair}

/-- Realize a vector in plane coordinates along the two ambient axes. -/
def horizontalPoint (u : Pair) (x : E₂) : E4 := ∑ k, x k • u k

theorem horizontalPoint_horizontal (hu : Axes a u) (x : E₂) :
    horizontal a (horizontalPoint u x) := by
  intro j
  simp only [horizontalPoint, inner_sum, real_inner_smul_right, fun k => hu.2 k j,
    mul_zero, Finset.sum_const_zero]

theorem hcoords_horizontalPoint (hu : Axes a u) (x : E₂) :
    hcoords u (horizontalPoint u x) = x.ofLp :=
  funext (hu.1.inner_right_fintype x.ofLp)

/-- The translation in the Poisson phase may be any ambient point. -/
theorem inner_hcoords (u : Pair) (p : E4) (x : E₂) :
    ⟪(WithLp.toLp 2 (hcoords u p) : E₂), x⟫_ℝ = ⟪p, horizontalPoint u x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, real_inner_comm,
    horizontalPoint, sum_inner]
  change ∑ k, x k * ⟪u k, p⟫_ℝ = _
  simp only [real_inner_smul_left]

private theorem transpose_mulVec_hcoords (hu : Axes a u) (ha : LinearIndependent ℝ a)
    (hb : InPlane a b) (y : E4) (k : Fin 2) :
    ((planeMatrix u b)ᵀ *ᵥ hcoords u y) k = ⟪y, b k⟫_ℝ := by
  rw [real_inner_comm, hu.inner_eq_sum_hcoords ha (hb.2 k)]
  rfl

/-- Pairing the lifted frequency with the original generators recovers its label. -/
theorem inner_horizontalPoint_planeDualPoint (hu : Axes a u) (ha : LinearIndependent ℝ a)
    (hb : InPlane a b) (m : Label) (k : Fin 2) :
    ⟪horizontalPoint u (planeDualPoint (planeMatrix u b) m), b k⟫_ℝ = planeInt m k := by
  rw [← transpose_mulVec_hcoords hu ha hb, hcoords_horizontalPoint hu]
  exact congrArg (fun x : E₂ => x k) (planeDual_transpose _ (hu.det_planeMatrix_ne_zero ha hb) m)

theorem horizontalPoint_planeDualPoint_mem (hu : Axes a u) (ha : LinearIndependent ℝ a)
    (hb : InPlane a b) (m : Label) :
    horizontalPoint u (planeDualPoint (planeMatrix u b) m) ∈ planeDual a b := by
  refine ⟨horizontalPoint_horizontal hu _, fun k => ?_⟩
  rw [inner_horizontalPoint_planeDualPoint hu ha hb]
  fin_cases k
  · exact ⟨m.1, rfl⟩
  · exact ⟨m.2, rfl⟩

theorem existsUnique_planeDualPoint (hu : Axes a u) (ha : LinearIndependent ℝ a)
    (hb : InPlane a b) {y : E4} (hy : y ∈ planeDual a b) :
    ∃! m : Label, horizontalPoint u (planeDualPoint (planeMatrix u b) m) = y := by
  obtain ⟨i, hi⟩ := hy.2 0
  obtain ⟨j, hj⟩ := hy.2 1
  refine ⟨(i, j), ?_, ?_⟩
  · have ht : (planeMatrix u b)ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact hu.det_planeMatrix_ne_zero ha hb
    apply hu.hcoords_injOn ha (horizontalPoint_horizontal hu _) hy.1
    apply Matrix.mulVec_injective_of_det_ne_zero ht
    funext k
    rw [transpose_mulVec_hcoords hu ha hb, transpose_mulVec_hcoords hu ha hb,
      inner_horizontalPoint_planeDualPoint hu ha hb]
    fin_cases k
    · exact hi.symm
    · exact hj.symm
  · intro m hm
    have h := inner_horizontalPoint_planeDualPoint hu ha hb m
    rw [hm] at h
    exact Prod.ext (Int.cast_injective (α := ℝ) ((h 0).symm.trans hi))
      (Int.cast_injective (α := ℝ) ((h 1).symm.trans hj))

/-- Reindex planar Poisson sums by the actual ambient dual frequencies. -/
def planeDualEquiv (hu : Axes a u) (ha : LinearIndependent ℝ a) (hb : InPlane a b) :
    Label ≃ planeDual a b :=
  Equiv.ofBijective (fun m => ⟨_, horizontalPoint_planeDualPoint_mem hu ha hb m⟩) (by
    rw [Function.bijective_iff_existsUnique]
    intro y
    exact (existsUnique_congr fun _ => Subtype.ext_iff).mpr
      (existsUnique_planeDualPoint hu ha hb y.property))

@[simp] theorem planeDualEquiv_apply (hu : Axes a u) (ha : LinearIndependent ℝ a)
    (hb : InPlane a b) (m : Label) :
    (planeDualEquiv hu ha hb m).val = horizontalPoint u (planeDualPoint (planeMatrix u b) m) :=
  rfl

end Projected
