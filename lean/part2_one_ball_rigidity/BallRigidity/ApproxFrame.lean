-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CellFit
public import D4GaussianOptimality.Proofs.MatchedCharts

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace Matrix

private theorem frame_mul_apply (A B : Matrix (Fin 4) (Fin 4) ℝ) (x : E4) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp only [toEuclideanLin_apply_coord, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

private theorem frame_inner_transpose (A : Matrix (Fin 4) (Fin 4) ℝ) (x y : E4) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, (Aᵀ).toEuclideanLin y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    toEuclideanLin_apply_coord, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem frame_orthogonal_isometry (U : Matrix (Fin 4) (Fin 4) ℝ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ x : E4, O x = U.toEuclideanLin x := by
  have hleft : ∀ x : E4, (Uᵀ).toEuclideanLin (U.toEuclideanLin x) = x := by
    intro x
    rw [← frame_mul_apply, hUtU]
    simp
  have hright : ∀ x : E4, U.toEuclideanLin ((Uᵀ).toEuclideanLin x) = x := by
    intro x
    rw [← frame_mul_apply, hUUt]
    simp
  have hnorm : ∀ x : E4, ‖U.toEuclideanLin x‖ = ‖x‖ := by
    intro x
    have hsq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        frame_inner_transpose U x (U.toEuclideanLin x), hleft x]
    rw [← Real.sqrt_sq (norm_nonneg (U.toEuclideanLin x)), hsq,
      Real.sqrt_sq (norm_nonneg x)]
  let e : E4 ≃ₗ[ℝ] E4 :=
    { toLinearMap := U.toEuclideanLin
      invFun := (Uᵀ).toEuclideanLin
      left_inv := hleft
      right_inv := hright }
  let O : E4 ≃ₗᵢ[ℝ] E4 :=
    { toLinearEquiv := e
      norm_map' := hnorm }
  exact ⟨O, fun x => rfl⟩

private theorem frame_grid_inner (i : Fin 4) (v : E4) :
    ⟪gridBasis i, v⟫_ℝ = v i := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp [gridBasis]
  · intro j _ hji
    simp [gridBasis, Matrix.one_apply, hji]
  · simp

private theorem frame_grid_norm (i : Fin 4) : ‖gridBasis i‖ = 1 := by
  have hsq : ‖gridBasis i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, frame_grid_inner]
    simp [gridBasis, Matrix.one_apply]
  rw [← Real.sqrt_sq (norm_nonneg (gridBasis i)), hsq, Real.sqrt_one]

private theorem frame_axis_control (O : E4 ≃ₗᵢ[ℝ] E4) (x : E4)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i : Fin 4, |⟪O (gridBasis i), x⟫_ℝ| ≤ B) :
    ‖x‖ ≤ 2 * B := by
  have hcoord (i : Fin 4) : ‖(O.symm x) i‖ ≤ B := by
    have hi := O.inner_map_map (gridBasis i) (O.symm x)
    rw [O.apply_symm_apply, frame_grid_inner] at hi
    rw [Real.norm_eq_abs, ← hi]
    exact h i
  have hsq : ‖O.symm x‖ ^ 2 ≤ (2 * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      (∑ i : Fin 4, ‖(O.symm x) i‖ ^ 2) ≤ ∑ _i : Fin 4, B ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ = (2 * B) ^ 2 := by
        rw [Fin.sum_univ_four]
        ring
  rw [O.symm.norm_map] at hsq
  exact (sq_le_sq₀ (norm_nonneg x) (mul_nonneg (by norm_num) hb)).mp hsq

/-- Relative distance errors give uniform squared-distance errors
on pairs at distance at most two. -/
private theorem frame_sq_error {ε s t : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ht' : t ≤ 2)
    (h : |s - t| ≤ ε * t) :
    |s ^ 2 - t ^ 2| ≤ 12 * ε := by
  have hdiff : |s - t| ≤ ε * 2 :=
    h.trans (mul_le_mul_of_nonneg_left ht' he)
  have hsum : s + t ≤ 6 := by
    linarith only [(abs_le.mp hdiff).2, ht', he']
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hs ht)]
  calc
    _ ≤ 6 * (ε * 2) := mul_le_mul hsum hdiff (abs_nonneg _) (by norm_num)
    _ = 12 * ε := by ring

/-- Polarization controls all inner products on the closed unit ball. -/
private theorem frame_polarization (F : E4 → E4) {ε : ℝ}
    (he : 0 ≤ ε) (he' : ε ≤ 1) (h0 : F 0 = 0)
    (hd : ∀ x y, |‖F x - F y‖ - ‖x - y‖| ≤ ε * ‖x - y‖)
    (x y : E4) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |⟪F x, F y⟫_ℝ - ⟪x, y⟫_ℝ| ≤ 18 * ε := by
  have hs (u v : E4) (huv : ‖u - v‖ ≤ 2) :
      |‖F u - F v‖ ^ 2 - ‖u - v‖ ^ 2| ≤ 12 * ε :=
    frame_sq_error he he' (norm_nonneg _) (norm_nonneg _) huv (hd u v)
  have h1 := hs x 0 (by rw [sub_zero]; linarith only [hx])
  have h2 := hs y 0 (by rw [sub_zero]; linarith only [hy])
  have h3 := hs x y (by linarith only [norm_sub_le x y, hx, hy])
  simp only [h0, sub_zero] at h1 h2
  rw [norm_sub_sq_real, norm_sub_sq_real] at h3
  rw [abs_le] at h1 h2 h3 ⊢
  constructor
  · linarith only [h1.1, h2.1, h3.2]
  · linarith only [h1.2, h2.2, h3.1]

/-- Entrywise Gram errors control the Frobenius norm in dimension four. -/
private theorem frame_gram_bound (v : Fin 4 → E4) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i j : Fin 4,
      |⟪v i, v j⟫_ℝ - ⟪gridBasis i, gridBasis j⟫_ℝ| ≤ δ) :
    frobNorm ((latticeMatrix v)ᵀ * latticeMatrix v - 1) ≤ 4 * δ := by
  let M := latticeMatrix v
  have hmul (i j : Fin 4) : (Mᵀ * M) i j = ⟪v i, v j⟫_ℝ := by
    rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun k _ => by
      simp [M, latticeMatrix, mul_comm]
  have hentry (i j : Fin 4) : |(Mᵀ * M - 1) i j| ≤ δ := by
    rw [Matrix.sub_apply, hmul]
    have hij := h i j
    rw [frame_grid_inner] at hij
    exact hij
  change frobNorm (Mᵀ * M - 1) ≤ 4 * δ
  apply (sq_le_sq₀ (frobNorm_nonneg_q3 _) (by positivity : 0 ≤ 4 * δ)).mp
  rw [frobNorm_sq_q3]
  calc
    (∑ i : Fin 4, ∑ j : Fin 4, ((Mᵀ * M - 1) i j) ^ 2)
        ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, δ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
    _ = (4 * δ) ^ 2 := by
      simp only [Fin.sum_univ_four]
      ring

/-- Fit an orthogonal map to four approximately orthonormal columns. -/
private theorem frame_fit_columns (v : Fin 4 → E4) {δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : 4 * δ ≤ 0.003)
    (h : ∀ i j : Fin 4,
      |⟪v i, v j⟫_ℝ - ⟪gridBasis i, gridBasis j⟫_ℝ| ≤ δ) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ i : Fin 4,
      ‖v i - O (gridBasis i)‖ ≤ 4 * δ := by
  let M := latticeMatrix v
  have hG : frobNorm (Mᵀ * M - 1) ≤ 4 * δ :=
    frame_gram_bound v hδ h
  obtain ⟨U, H, hUtU, hUUt, _, hM, hH⟩ :=
    FourierGaps.polar_fit M (hG.trans hsmall)
  obtain ⟨O, hO⟩ := frame_orthogonal_isometry U hUtU hUUt
  refine ⟨O, ?_⟩
  intro i
  have hcol : M.toEuclideanLin (gridBasis i) = v i := by
    ext r
    rw [toEuclideanLin_apply_coord]
    change (∑ j : Fin 4, M r j * (1 : Matrix (Fin 4) (Fin 4) ℝ) j i) = M r i
    rw [← Matrix.mul_apply, Matrix.mul_one]
  have herr : v i - O (gridBasis i) = O (H.toEuclideanLin (gridBasis i)) := by
    rw [← hcol, hM, Matrix.mul_add, Matrix.mul_one]
    simp only [map_add, LinearMap.add_apply, frame_mul_apply, hO]
    abel
  rw [herr, O.norm_map]
  have hb := norm_toEuclideanLin_le_q3 H (gridBasis i)
  rw [frame_grid_norm, mul_one] at hb
  exact hb.trans (hH.trans hG)

/-- A single polar fit controls every point of the closed unit ball. -/
private theorem frame_unit (F : E4 → E4) {ε : ℝ}
    (he : 0 ≤ ε) (he' : ε ≤ 1 / 1000000) (h0 : F 0 = 0)
    (hd : ∀ x y, |‖F x - F y‖ - ‖x - y‖| ≤ ε * ‖x - y‖) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ x : E4, ‖x‖ ≤ 1 →
      ‖F x - O x‖ ≤ 324 * ε := by
  have hip := frame_polarization F he (by linarith only [he']) h0 hd
  have hb (i : Fin 4) : ‖gridBasis i‖ ≤ 1 := (frame_grid_norm i).le
  obtain ⟨O, hO⟩ := frame_fit_columns (fun i => F (gridBasis i))
    (show 0 ≤ 18 * ε by positivity)
    (by linarith only [he'])
    (fun i j => hip (gridBasis i) (gridBasis j) (hb i) (hb j))
  refine ⟨O, ?_⟩
  intro x hx
  have hFx : ‖F x‖ ≤ 2 := by
    have h := hd x 0
    simp only [h0, sub_zero] at h
    have hmul := mul_le_mul_of_nonneg_left hx he
    linarith only [(abs_le.mp h).2, hmul, hx, he']
  have hcoord (i : Fin 4) :
      |⟪O (gridBasis i), F x - O x⟫_ℝ| ≤ 162 * ε := by
    have h1 := hip (gridBasis i) x (hb i) hx
    have h2 : |⟪F (gridBasis i) - O (gridBasis i), F x⟫_ℝ| ≤
        4 * (18 * ε) * 2 := by
      calc
        _ ≤ ‖F (gridBasis i) - O (gridBasis i)‖ * ‖F x‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ 4 * (18 * ε) * 2 :=
          mul_le_mul (hO i) hFx (norm_nonneg _) (by positivity)
    rw [inner_sub_left] at h2
    rw [inner_sub_right, O.inner_map_map]
    rw [abs_le] at h1 h2 ⊢
    constructor
    · linarith only [h1.1, h2.2]
    · linarith only [h1.2, h2.1]
  exact (frame_axis_control O (F x - O x)
    (show 0 ≤ 162 * ε by positivity) hcoord).trans_eq (by ring)

private theorem frame_rescale_error {R ε s t : ℝ} (hR : 0 < R)
    (h : |s - R * t| ≤ ε * (R * t)) :
    |R⁻¹ * s - t| ≤ ε * t := by
  calc
    |R⁻¹ * s - t| = |R⁻¹ * (s - R * t)| := by
      rw [mul_sub, inv_mul_cancel_left₀ hR.ne']
    _ = R⁻¹ * |s - R * t| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hR)]
    _ ≤ R⁻¹ * (ε * (R * t)) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hR.le)
    _ = ε * t := by
      rw [mul_left_comm R⁻¹ ε, inv_mul_cancel_left₀ hR.ne']

/-- A map with small relative distance distortion admits a uniform
orthogonal approximation on each closed ball, anchored at its center. -/
theorem approximate_frame (Y : E4 → E4) {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1/1000000)
    (hd : ∀ x y, |‖Y x - Y y‖ - ‖x-y‖| ≤ ε * ‖x-y‖) :
    ∀ (a : E4) (R : ℝ), 0 < R →
      ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ x : E4, ‖x-a‖ ≤ R → ‖Y x - Y a - O (x-a)‖ ≤ 2000 * ε * R := by
  intro a R hR
  let F : E4 → E4 := fun u => R⁻¹ • (Y (a + R • u) - Y a)
  have h0 : F 0 = 0 := by
    simp [F]
  have hdist (u v : E4) :
      |‖F u - F v‖ - ‖u - v‖| ≤ ε * ‖u - v‖ := by
    have h := hd (a + R • u) (a + R • v)
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hR.le] at h
    dsimp only [F]
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact frame_rescale_error hR h
  obtain ⟨O, hO⟩ := frame_unit F he he' h0 hdist
  refine ⟨O, ?_⟩
  intro x hx
  have hu : ‖R⁻¹ • (x - a)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      inv_mul_le_iff₀ hR, mul_one]
    exact hx
  have hs : F (R⁻¹ • (x - a)) = R⁻¹ • (Y x - Y a) := by
    dsimp only [F]
    rw [smul_inv_smul₀ hR.ne', show a + (x - a) = x by abel]
  have h := (hO (R⁻¹ • (x - a)) hu).trans
    (show 324 * ε ≤ 2000 * ε by linarith only [he])
  rw [hs, map_smul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR] at h
  exact h.trans_eq (mul_comm R (2000 * ε))

end BallRigidity
