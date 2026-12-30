-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CellFit
public import D4GaussianOptimality.Proofs.MatchedCharts

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem cell_mean_fit (f : E4 → E4) (v : E4) (t : Fin 3)
    {e : ℝ} (he : 0 ≤ e) (O : E4 ≃ₗᵢ[ℝ] E4) (p : E4)
    (h : ∀ i (σ : Bool),
      ‖f (v + orbitVertex t i σ) - (p + (if σ then (1:ℝ) else -1) • O (gridBasis i))‖ ≤ 21 * e) :
    ∀ i (σ : Bool),
      ‖f (v + orbitVertex t i σ) - cellMean f v t -
        (if σ then (1:ℝ) else -1) • O (gridBasis i)‖ ≤ 42 * e := by
  let err (i : Fin 4) (σ : Bool) : E4 :=
    f (v + orbitVertex t i σ) - (p + (if σ then (1 : ℝ) else -1) • O (gridBasis i))
  have herr (i : Fin 4) (σ : Bool) : ‖err i σ‖ ≤ 21 * e := h i σ
  have hpair (i : Fin 4) :
      err i true + err i false =
        (f (v + orbitVertex t i true) + f (v + orbitVertex t i false)) - (p + p) := by
    simp [err] <;> abel
  have hp : (1 / 8 : ℝ) • (∑ _i : Fin 4, (p + p)) = p := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ext r
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  have hmean_eq : cellMean f v t - p =
      (1 / 8 : ℝ) • ∑ i : Fin 4, (err i true + err i false) := by
    simp_rw [hpair]
    rw [Finset.sum_sub_distrib, smul_sub, hp, cellMean]
  have hsum : ‖∑ i : Fin 4, (err i true + err i false)‖ ≤
      ∑ _i : Fin 4, (21 * e + 21 * e) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    exact (norm_add_le _ _).trans (add_le_add (herr i true) (herr i false))
  have hmean : ‖cellMean f v t - p‖ ≤ 21 * e := by
    rw [hmean_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc
      _ ≤ (1 / 8 : ℝ) * (∑ _i : Fin 4, (21 * e + 21 * e)) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = 21 * e := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  intro i σ
  have hsub : f (v + orbitVertex t i σ) - cellMean f v t -
      (if σ then (1 : ℝ) else -1) • O (gridBasis i) =
      err i σ - (cellMean f v t - p) := by
    dsimp only [err]
    abel
  rw [hsub]
  calc
    _ ≤ ‖err i σ‖ + ‖cellMean f v t - p‖ := norm_sub_le _ _
    _ ≤ 21 * e + 21 * e := add_le_add (herr i σ) hmean
    _ ≤ 42 * e := by linarith only [he]

theorem chart_interp {P : Set E4} {e η : ℝ} (ch : ConcreteChart e η P)
    (f : E4 → E4) (hmap : ch.map = interpD4 f) {v : E4} (hv : v ∈ D4) (t : Fin 3)
    {x : E4} (hx : x ∈ delaunayCell v t) :
    ch.map x = cellInterp ch.map v t x := by
  have hvertex (i : Fin 4) (σ : Bool) :
      interpD4 f (v + orbitVertex t i σ) = f (v + orbitVertex t i σ) :=
    interpD4_D4 f (d4_add_mem hv (orbitVertex_mem_D4 t i σ))
  rw [hmap, interpD4_eq_cellInterp f hv t hx]
  simp only [cellInterp, cellMean, hvertex]

end BallRigidity
