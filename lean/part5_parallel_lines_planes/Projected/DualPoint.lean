-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Definitions
public import FourierGaps.ExtendLattice
public import D4GaussianOptimality.Proofs.LatticeD4

/-!
# One reciprocal point gives a lattice
Version 1.00. Part I, §3. The first two adjacent layers use the spectral
distance bound. All more distant layers have axial length at least one.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace

set_option autoImplicit false

variable {b : Frame} {v α : E4} {q : ℝ}

private theorem dualPoint_height (hn : NormalFrame v b) (ha : ⟪v, α⟫_ℝ = 0) (q : ℝ) :
    ⟪v, α + q • v⟫_ℝ = q := by
  simp [inner_add_right, real_inner_smul_right, ha, hn.1]

/-- The lift is a basis of covolume one half, independently of the horizontal offset. -/
theorem dualPoint_volume (hn : NormalFrame v b) (hq : 0 < q)
    (hd : q * covol b = 1 / 2) (ha : ⟪v, α⟫_ℝ = 0) :
    LinearIndependent ℝ (extend4 (α + q • v) b) ∧ vol4 (extend4 (α + q • v) b) = 1 / 2 := by
  have he := dualPoint_height hn ha q
  obtain ⟨hi, hv⟩ := extend_basis hn (he.trans_ne hq.ne')
  rw [he, abs_of_pos hq, hd] at hv
  exact ⟨hi, hv⟩

/-- A spectral point at height `q` excludes short vectors in both adjacent layers. -/
private theorem dualPoint_first (hn : NormalFrame v b) (ha : ⟪v, α⟫_ℝ = 0)
    (hs : ∀ m, 1 - q ^ 2 ≤ ‖α - shift b m‖ ^ 2) (m : Fin 3 → ℤ) :
    1 ≤ ‖α + q • v - shift b m‖ := by
  have hp : ⟪v, α - shift b m⟫_ℝ = 0 := by
    simp [shift, inner_sub_right, inner_sum, real_inner_smul_right, ha, hn.2.2]
  apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
  rw [one_pow, add_sub_right_comm, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    hn.1, mul_one, sq_abs, real_inner_smul_right, real_inner_comm v, hp]
  linarith only [hs m]

/-- At the closed endpoint `q = 1/2` the second layer may attain the minimum. -/
theorem dualPoint_minimum (hn : NormalFrame v b) (hm : MinLength (Set.range (shift b)) 1)
    (hhalf : 1 / 2 ≤ q) (ha : ⟪v, α⟫_ℝ = 0)
    (hs : ∀ m, 1 - q ^ 2 ≤ ‖α - shift b m‖ ^ 2) :
    MinLength (orbit4 (extend4 (α + q • v) b)) 1 := by
  refine ⟨one_pos, ?_⟩
  intro x hx hx0
  obtain ⟨n, m, rfl⟩ := (extend_orbit _ _ _).mp hx
  have cases_n : n = 0 ∨ n = 1 ∨ n = -1 ∨ 2 ≤ |n| := by
    rw [le_abs]
    omega
  rcases cases_n with rfl | rfl | rfl | hn2
  · simp only [Int.cast_zero, zero_smul, zero_add] at hx0 ⊢
    exact hm.2 _ ⟨m, rfl⟩ hx0
  · rw [Int.cast_one, one_smul]
    simpa only [shift, Pi.neg_apply, Int.cast_neg, neg_smul, Finset.sum_neg_distrib,
      sub_neg_eq_add] using dualPoint_first hn ha hs (-m)
  · rw [Int.cast_neg, Int.cast_one, neg_smul, one_smul, ← norm_neg, neg_add, neg_neg,
      ← sub_eq_add_neg]
    exact dualPoint_first hn ha hs m
  · have hp : ⟪v, shift b m⟫_ℝ = 0 := by
      simp [shift, inner_sum, real_inner_smul_right, hn.2.2]
    have hq : 0 ≤ q := by linarith only [hhalf]
    have hnr : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn2
    have h := abs_real_inner_le_norm v ((n : ℝ) • (α + q • v) + shift b m)
    rw [inner_add_right, real_inner_smul_right, dualPoint_height hn ha q, hp, add_zero,
      abs_mul, abs_of_nonneg hq, hn.1, one_mul] at h
    exact le_trans (by linarith only [hhalf] : 1 ≤ 2 * q)
      ((mul_le_mul_of_nonneg_right hnr hq).trans h)

/-- The axial vector pairs to one with the lifted generator and to zero with the frame. -/
theorem dualPoint_mem (hn : NormalFrame v b) (hq : 0 < q) (ha : ⟪v, α⟫_ℝ = 0) :
    (1 / q) • v ∈ dual4 (extend4 (α + q • v) b) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    refine ⟨1, ?_⟩
    rw [extend4, Fin.cons_zero, real_inner_smul_left, dualPoint_height hn ha q,
      div_mul_cancel₀ _ hq.ne', Int.cast_one]
  | succ j =>
    refine ⟨0, ?_⟩
    rw [extend4, Fin.cons_succ, real_inner_smul_left, hn.2.2, mul_zero, Int.cast_zero]

variable (hn : NormalFrame v b) (hm : MinLength (Set.range (shift b)) 1)
    (hq : 0 < q) (hd : q * covol b = 1 / 2) (hhalf : 1 / 2 ≤ q)
    (ha : ⟪v, α⟫_ℝ = 0) (hs : ∀ m, 1 - q ^ 2 ≤ ‖α - shift b m‖ ^ 2)
include hn hm hq hd hhalf ha hs

/-- Hermite equality identifies the dual of the extended lattice with the checkerboard. -/
theorem dualPoint_isometry :
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, U '' dual4 (extend4 (α + q • v) b) = D4 := by
  obtain ⟨hi, hv⟩ := dualPoint_volume hn hq hd ha
  obtain ⟨_, U, hU⟩ := hermite_equality hi (dualPoint_minimum hn hm hhalf ha hs) hv.le
  refine ⟨U.symm, ?_⟩
  rw [hU, Set.image_image]
  simp

/-- The axial vector lies on the first or second shell of the checkerboard. -/
theorem dualPoint_sq : (1 / q) ^ 2 = 2 ∨ (1 / q) ^ 2 = 4 := by
  obtain ⟨U, hU⟩ := dualPoint_isometry hn hm hq hd hhalf ha hs
  have hy : U ((1 / q) • v) ∈ D4 := by
    rw [← hU]
    exact Set.mem_image_of_mem U (dualPoint_mem hn hq ha)
  obtain ⟨m, he⟩ := d4_norm_sq_even _ hy
  have hp : 0 < 1 / q := one_div_pos.mpr hq
  have hl : 1 / q ≤ 2 := (div_le_iff₀ hq).mpr (by linarith only [hhalf])
  rw [U.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hp, hn.1, mul_one] at he
  have hpos : (0 : ℝ) < m := by linarith only [he, pow_pos hp 2]
  have hle : (m : ℝ) ≤ 2 := by linarith only [he, pow_le_pow_left₀ hp.le hl 2]
  norm_cast at hpos hle
  rw [he]
  rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl <;> norm_num

/-- The two axial shells give the two possible transverse covolumes in Part I. -/
theorem dualPoint_covol : covol b = 1 / Real.sqrt 2 ∨ covol b = 1 := by
  have he : 1 / q = 2 * covol b := (div_eq_iff hq.ne').mpr (by linarith only [hd])
  have hc := LayerFrame.covol_pos hn.2.1
  have h := dualPoint_sq hn hm hq hd hhalf ha hs
  rw [he] at h
  rcases h with h | h
  · left
    apply (sq_eq_sq₀ hc.le (by positivity)).mp
    rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
    linarith only [h]
  · right
    apply (sq_eq_sq₀ hc.le zero_le_one).mp
    linarith only [h]

end Projected
