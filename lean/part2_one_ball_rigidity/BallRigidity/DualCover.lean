-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Periodize
public import D4GaussianOptimality.Proofs.MatchedCharts

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace Matrix

theorem exists_d4_dist_sq_le_one (x : E4) :
    ∃ w : D4, ‖x - w.val‖ ^ 2 ≤ 1 := by
  rcases delaunayCell_cover x with ⟨v, hv, t, hxt⟩
  let lam : Fin 4 → ℝ := fun i => ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ
  have hl1 : ∑ i : Fin 4, |lam i| ≤ 1 := hxt
  rcases Finset.exists_max_image (Finset.univ : Finset (Fin 4))
      (fun i => |lam i|) Finset.univ_nonempty with ⟨i₀, _, hi₀_max⟩
  let b : Bool := decide (0 ≤ lam i₀)
  refine ⟨⟨v + orbitVertex t i₀ b, d4_add_mem hv (orbitVertex_mem_D4 t i₀ b)⟩, ?_⟩
  change ‖x - (v + orbitVertex t i₀ b)‖ ^ 2 ≤ 1
  have hsub : x - (v + orbitVertex t i₀ b) =
      (x - (v + orbitCenter t)) - (if b then (1 : ℝ) else -1) • orbitAxis t i₀ := by
    rw [← orbitVertex_sub_center t i₀ b]
    abel
  rw [hsub, norm_sub_sq_real, norm_smul, (orbitAxis_orthonormal t).1 i₀, mul_one]
  have hs_sq : ‖(if b then (1 : ℝ) else -1)‖ ^ 2 = 1 := by
    cases b <;> norm_num
  rw [hs_sq, inner_smul_right]
  have hproj : (if b then (1 : ℝ) else -1) * lam i₀ = |lam i₀| := by
    dsimp [b]
    by_cases h : 0 ≤ lam i₀
    · simp [decide_eq_true h, abs_of_nonneg h]
    · simp [decide_eq_false h, abs_of_neg (lt_of_not_ge h)]
  change ‖x - (v + orbitCenter t)‖ ^ 2 -
    2 * ((if b then (1 : ℝ) else -1) * lam i₀) + 1 ≤ 1
  rw [hproj]
  have hnorm_sq : ‖x - (v + orbitCenter t)‖ ^ 2 = ∑ i : Fin 4, |lam i| ^ 2 := by
    have h1 := EuclideanSpace.norm_sq_eq (x - (v + orbitCenter t))
    let U := orbitAxisMat t
    have hU : (Uᵀ)ᵀ * Uᵀ = 1 := by
      rw [Matrix.transpose_transpose]
      exact (orbitAxisMat_orth t).2.1
    have h2 : ‖x - (v + orbitCenter t)‖ ^ 2 =
        dotProduct (Uᵀ *ᵥ (x - (v + orbitCenter t)).ofLp)
          (Uᵀ *ᵥ (x - (v + orbitCenter t)).ofLp) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU,
        Matrix.vecMul_one, dotProduct, h1]
      refine Finset.sum_congr rfl fun r _ => by
        simp [Real.norm_eq_abs, sq_abs, sq]
    rw [h2, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcoord : (Uᵀ *ᵥ (x - (v + orbitCenter t)).ofLp) i = lam i := by
      dsimp only [lam]
      rw [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [U, orbitAxisMat, Matrix.transpose_apply, mul_comm]
    rw [hcoord, sq_abs, sq]
  rw [hnorm_sq]
  have hsum_le : ∑ i : Fin 4, |lam i| ^ 2 ≤ |lam i₀| := by
    calc
      ∑ i : Fin 4, |lam i| ^ 2
          ≤ ∑ i : Fin 4, |lam i₀| * |lam i| := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_right
              (hi₀_max i (Finset.mem_univ i)) (abs_nonneg _)
      _ = |lam i₀| * ∑ i : Fin 4, |lam i| := by rw [← Finset.mul_sum]
      _ ≤ |lam i₀| * 1 := mul_le_mul_of_nonneg_left hl1 (abs_nonneg _)
      _ = |lam i₀| := mul_one _
  linarith only [hsum_le, abs_nonneg (lam i₀)]

theorem dual_cover (x : E4) : ∃ v : D4, ‖x - dualPt v‖ ≤ 71/100 := by
  obtain ⟨v, hdist⟩ := exists_d4_dist_sq_le_one (Real.sqrt 2 • Q0Mat.toEuclideanLin x)
  refine ⟨v, ?_⟩
  have hQ := Q0Mat_orth
  rw [Matrix.mem_orthogonalGroup_iff, Q0Mat_symm] at hQ
  have hinv : Q0Mat.toEuclideanLin (Q0Mat.toEuclideanLin v.val) = v.val := by
    ext i
    change (Q0Mat *ᵥ (Q0Mat *ᵥ v.val.ofLp)) i = v.val i
    rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hscale : Real.sqrt 2 • Q0Mat.toEuclideanLin (x - dualPt v) =
      Real.sqrt 2 • Q0Mat.toEuclideanLin x - v.val := by
    rw [dualPt, map_sub, map_smul, hinv, smul_sub, smul_smul,
      mul_one_div_cancel (by positivity), one_smul]
  rw [← hscale, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num), Q0Mat_norm_sq_q] at hdist
  refine le_of_sq_le_sq ?_ (by norm_num)
  linarith only [hdist]

end BallRigidity
