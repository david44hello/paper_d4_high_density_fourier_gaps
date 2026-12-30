-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Stretch

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical Matrix

theorem stretch_det {t : ℝ} (ht : 0 < t) : (stretch t).det = 1 := by
  have hs : (1 / Real.sqrt 2 : ℝ) ^ 4 = 1 / 4 := by
    rw [div_pow, one_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hQ : Q0Mat.det = 1 := by
    rw [Q0Mat, Matrix.det_smul, Fintype.card_fin, hs, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.submatrix, Matrix.det_fin_three, Fin.succAbove]
    norm_num
  rw [stretch, Matrix.det_mul, hQ, mul_one, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]
  field_simp [ht.ne']

theorem stretch_dual {t : ℝ} (ht : 0 < t) :
    ((stretch t)⁻¹)ᵀ * Q0Mat = dualStretch t := by
  have hQ := Q0Mat_orth
  rw [Matrix.mem_orthogonalGroup_iff, Q0Mat_symm] at hQ
  have hr : stretch t * (Q0Mat * dualStretch t) = 1 := by
    rw [stretch, Matrix.mul_assoc, ← Matrix.mul_assoc Q0Mat Q0Mat,
      hQ, Matrix.one_mul]
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0 <;>
        simp [dualStretch, hi] <;> field_simp [ht.ne']
    · simp [dualStretch, Matrix.diagonal, hij]
  have hunit : IsUnit (stretch t).det := by
    rw [stretch_det ht]
    exact isUnit_one
  have hinv : (stretch t)⁻¹ = Q0Mat * dualStretch t := by
    calc
      (stretch t)⁻¹ =
          (stretch t)⁻¹ * (stretch t * (Q0Mat * dualStretch t)) := by
            rw [hr, Matrix.mul_one]
      _ = Q0Mat * dualStretch t := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  rw [hinv, Matrix.transpose_mul, Q0Mat_symm, Matrix.mul_assoc, hQ, Matrix.mul_one]
  ext i j
  by_cases hij : i = j
  · subst j
    rfl
  · simp [dualStretch, Matrix.transpose_apply, Matrix.diagonal, hij, Ne.symm hij]

private theorem stretch_coord (t : ℝ) (x : E4) (i : Fin 4) :
    (stretch t).toEuclideanLin x i =
      (if i = 0 then t^3 else t⁻¹) * Q0Mat.toEuclideanLin x i := by
  simp only [stretch, toEuclideanLin_apply_coord, Matrix.diagonal_mul,
    Finset.mul_sum, mul_assoc]

theorem stretch_bounds {t : ℝ} (ht : 1 ≤ t) (x : E4) :
    (t⁻¹)^2 * ‖x‖^2 ≤ ‖(stretch t).toEuclideanLin x‖^2 ∧
      ‖(stretch t).toEuclideanLin x‖^2 ≤ t^6 * ‖x‖^2 := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hle : (t⁻¹)^2 ≤ t^6 := by
    calc
      (t⁻¹)^2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr ht0) (inv_le_one_of_one_le₀ ht)
      _ ≤ t^6 := one_le_pow₀ ht
  have hcoeff (i : Fin 4) :
      (t⁻¹)^2 ≤ (if i = 0 then t^3 else t⁻¹)^2 ∧
        (if i = 0 then t^3 else t⁻¹)^2 ≤ t^6 := by
    by_cases hi : i = 0
    · rw [ite_eq_left hi, ← pow_mul]
      exact ⟨hle, le_rfl⟩
    · rw [ite_eq_right hi]
      exact ⟨le_rfl, hle⟩
  rw [← Q0Mat_norm_sq_q x]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    stretch_coord, mul_pow, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hcoeff i).1 (sq_nonneg _)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hcoeff i).2 (sq_nonneg _)

theorem stretch_root (t : ℝ) : longRoot ∈ d4Shell 1 ∧
    ‖(stretch t).toEuclideanLin longRoot‖^2 = 2*t^6 := by
  have hnorm : ‖longRoot‖ ^ 2 = 2 := by
    norm_num [longRoot, intVec, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  have hstretch : (stretch t).toEuclideanLin longRoot =
      t^3 • Q0Mat.toEuclideanLin longRoot := by
    ext i
    rw [stretch_coord, PiLp.smul_apply, smul_eq_mul]
    rw [toEuclideanLin_apply_coord, Fin.sum_univ_four]
    fin_cases i <;> norm_num [Q0Mat, longRoot, intVec]
  constructor
  · rw [mem_d4Shell_iff]
    refine ⟨⟨![1, 1, 0, 0], fun _ => rfl, ⟨1, ?_⟩⟩, ?_⟩
    · norm_num [Fin.sum_univ_four]
    · simpa using hnorm
  · rw [hstretch, norm_smul, mul_pow, Q0Mat_norm_sq_q, hnorm,
      Real.norm_eq_abs, sq_abs]
    ring

end BallRigidity
