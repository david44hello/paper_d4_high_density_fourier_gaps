-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Witness

/-!
# Part V. Projection along the checkerboard period (2,1,1,0)
Version 1.00. Explicit dual bases and a lift of every transverse integer label.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace Matrix

namespace SixExample

def axis : E4 := WithLp.toLp 2 ![2, 1, 1, 0]

theorem axis_sq : ‖axis‖ ^ 2 = 6 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
  norm_num [axis]

/-- The second coordinate detects exactly the integer multiples of the period. -/
theorem primitive (t : ℝ) : IsPeriod checkerboard (t • axis) ↔ ∃ n : ℤ, t = n := by
  constructor
  · rintro ⟨e, he⟩
    let o : D4 := ⟨0, d4_zero_mem⟩
    obtain ⟨z, hz, _⟩ := (e o : D4).property
    rw [show (e o : D4).val = 0 + t • axis from he o, zero_add] at hz
    exact ⟨z 1, by simpa [axis] using hz 1⟩
  · rintro ⟨n, rfl⟩
    apply checkerboard_period
    refine ⟨![2 * n, n, n, 0], ?_, 2 * n, by simp [Fin.sum_univ_four]; ring⟩
    intro i
    fin_cases i <;> simp [axis, mul_comm]

theorem period : IsPeriod checkerboard axis := by
  simpa using (primitive 1).mpr ⟨1, by simp⟩

def reciprocal : Frame :=
  ![WithLp.toLp 2 ![0, 1, -1, 0], WithLp.toLp 2 ![-1/2, 1/2, 1/2, 1/2],
    WithLp.toLp 2 ![0, 0, 0, 1]]

def direct : Frame :=
  ![WithLp.toLp 2 ![0, 1/2, -1/2, 0], WithLp.toLp 2 ![-2/3, 2/3, 2/3, 0],
    WithLp.toLp 2 ![1/3, -1/3, -1/3, 1]]

theorem orthogonal (i : Fin 3) : ⟪reciprocal i, axis⟫_ℝ = 0 := by
  fin_cases i <;> norm_num [reciprocal, axis, PiLp.inner_apply, Fin.sum_univ_four]

theorem duality (i j : Fin 3) : ⟪reciprocal i, direct j⟫_ℝ = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [reciprocal, direct, PiLp.inner_apply, Fin.sum_univ_four]

theorem independent : LinearIndependent ℝ reciprocal ∧ LinearIndependent ℝ direct := by
  constructor <;> apply Fintype.linearIndependent_iff.mpr <;> intro a ha i
  · simpa [sum_inner, real_inner_smul_left, duality] using
      congrArg (fun x => ⟪x, direct i⟫_ℝ) ha
  · simpa [inner_sum, real_inner_smul_right, duality] using
      congrArg (fun x => ⟪reciprocal i, x⟫_ℝ) ha

theorem reciprocal_covol : covol reciprocal = Real.sqrt 6 / 2 := by
  rw [covol, Matrix.det_fin_three, ← Real.sqrt_sq (show 0 ≤ Real.sqrt 6 / 2 by positivity),
    div_pow, Real.sq_sqrt (by norm_num)]
  norm_num [reciprocal, PiLp.inner_apply, Fin.sum_univ_four]

theorem direct_covol : covol direct = 2 / Real.sqrt 6 := by
  rw [covol, Matrix.det_fin_three, ← Real.sqrt_sq (show 0 ≤ 2 / Real.sqrt 6 by positivity),
    div_pow, Real.sq_sqrt (by norm_num)]
  norm_num [direct, PiLp.inner_apply, Fin.sum_univ_four]

theorem labels (x : D4) : ∃ n : Fin 3 → ℤ, ∀ i, ⟪reciprocal i, x.val⟫_ℝ = n i := by
  obtain ⟨z, hz, m, hm⟩ := x.property
  rw [Fin.sum_univ_four] at hm
  have h : (z 0 : ℝ) + z 1 + z 2 + z 3 = m + (m : ℝ) := by exact_mod_cast hm
  refine ⟨![z 1 - z 2, m - z 0, z 3], ?_⟩
  intro i
  fin_cases i <;> simp [reciprocal, PiLp.inner_apply, Fin.sum_univ_four, hz] <;> linarith

theorem integral (i : Fin 3) : IntegralOn checkerboard (reciprocal i) := by
  intro x y
  obtain ⟨n, hn⟩ := labels ⟨_, d4_sub_mem (x : D4).property (y : D4).property⟩
  exact ⟨n i, hn i⟩

/-- Fix the third coordinate to zero to select one site on each line. -/
theorem all_labels (n : Fin 3 → ℤ) : ∃ x : D4, ∀ i, ⟪reciprocal i, x.val⟫_ℝ = n i := by
  let z := ![n 0 + n 2 - 2 * n 1, n 0, 0, n 2]
  refine ⟨⟨intVec z, z, fun _ => rfl, n 0 + n 2 - n 1, by simp [z, Fin.sum_univ_four]; ring⟩, ?_⟩
  intro i
  fin_cases i <;> simp [reciprocal, intVec, z, PiLp.inner_apply, Fin.sum_univ_four]
  ring

private theorem project_eq (x : D4) (n : Fin 3 → ℤ)
    (h : ∀ i, ⟪reciprocal i, x.val⟫_ℝ = n i) :
    (ℝ ∙ axis)ᗮ.starProjection x.val = shift direct n := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton, axis_sq]
  ext i
  fin_cases i <;> simp [shift, Fin.sum_univ_three, ← h, axis, reciprocal, direct,
    PiLp.inner_apply, Fin.sum_univ_four] <;> ring

/-- The orthogonal projection is the full rank-three lattice of covolume 2/√6. -/
theorem projection : (ℝ ∙ axis)ᗮ.starProjection '' D4 = Set.range (shift direct) ∧
    LinearIndependent ℝ direct ∧ covol direct = 2 / Real.sqrt 6 := by
  refine ⟨Set.Subset.antisymm ?_ ?_, independent.2, direct_covol⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := labels ⟨x, hx⟩
    exact ⟨n, (project_eq ⟨x, hx⟩ n hn).symm⟩
  · rintro _ ⟨n, rfl⟩
    obtain ⟨x, hx⟩ := all_labels n
    exact ⟨x.val, x.property, project_eq x n hx⟩

theorem density_lt_threshold : Real.sqrt 6 / 2 < threshold := by
  unfold threshold
  gcongr
  apply (Real.sqrt_lt' (by positivity)).mpr
  have h : 1 < Real.sqrt 3 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end SixExample

open SixExample in
theorem checkerboard_lines_six : Lines (Real.sqrt 6 / 2) checkerboard :=
  ⟨reciprocal, independent.1, reciprocal_covol.le, integral⟩

end Projected
