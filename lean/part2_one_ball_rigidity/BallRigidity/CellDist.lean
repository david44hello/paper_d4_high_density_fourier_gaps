-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.AxisExpansion

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped InnerProductSpace Topology Classical

private theorem cell_max_smul_sub {a b d r : ℝ} {u : E4}
    (hab : |a - b| ≤ d) (hu : ‖u‖ ≤ r) (hr : 0 ≤ r) :
    ‖max a 0 • u - max b 0 • u‖ ≤ r * d := by
  have hmax : |max a 0 - max b 0| ≤ d := by
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]
      exact (abs_nonneg _).trans hab
    · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
      linarith only [ha, (abs_le.mp hab).1]
    · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
      linarith only [hb, (abs_le.mp hab).2]
    · rw [max_eq_left ha, max_eq_left hb]
      exact hab
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul hu hmax (abs_nonneg _) hr

theorem cell_dist (f : E4 → E4) (v : E4) (t : Fin 3)
    {e : ℝ} (he : 0 ≤ e) (O : E4 ≃ₗᵢ[ℝ] E4)
    (h : ∀ i (σ : Bool),
      ‖f (v + orbitVertex t i σ) - cellMean f v t -
        (if σ then (1:ℝ) else -1) • O (gridBasis i)‖ ≤ 42 * e)
    (x y : E4) :
    |‖cellInterp f v t x - cellInterp f v t y‖ - ‖x-y‖| ≤ 336 * e * ‖x-y‖ := by
  let a (p : E4) (i : Fin 4) : ℝ :=
    ⟪p - (v + orbitCenter t), orbitAxis t i⟫_ℝ
  let A (p : E4) : E4 :=
    cellMean f v t + O (∑ i : Fin 4, a p i • gridBasis i)
  let u (i : Fin 4) : E4 :=
    f (v + orbitVertex t i true) - cellMean f v t - O (gridBasis i)
  let w (i : Fin 4) : E4 :=
    f (v + orbitVertex t i false) - cellMean f v t + O (gridBasis i)
  have hu (i : Fin 4) : ‖u i‖ ≤ 42 * e := by
    simpa [u] using h i true
  have hw (i : Fin 4) : ‖w i‖ ≤ 42 * e := by
    simpa [w, sub_neg_eq_add] using h i false
  have hr : 0 ≤ 42 * e := mul_nonneg (by norm_num) he
  have hsub (i : Fin 4) :
      a x i - a y i = ⟪x - y, orbitAxis t i⟫_ℝ := by
    dsimp only [a]
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  have ha (i : Fin 4) : |a x i - a y i| ≤ ‖x - y‖ := by
    rw [hsub i]
    simpa only [(orbitAxis_orthonormal t).1 i, mul_one] using
      abs_real_inner_le_norm (x - y) (orbitAxis t i)
  have hneg (i : Fin 4) : |(-a x i) - (-a y i)| ≤ ‖x - y‖ := by
    rw [show (-a x i) - (-a y i) = -(a x i - a y i) by ring, abs_neg]
    exact ha i
  have hA : ‖A x - A y‖ = ‖x - y‖ := by
    dsimp only [A]
    rw [add_sub_add_left_eq_sub, ← map_sub, O.norm_map,
      ← Finset.sum_sub_distrib]
    simp only [← sub_smul, hsub]
    exact axis_expansion t (x - y)
  have hd (p : E4) :
      cellInterp f v t p - A p =
        ∑ i : Fin 4, (max (a p i) 0 • u i + max (-a p i) 0 • w i) :=
    cell_decomp f v t p O
  have hrev := abs_norm_sub_norm_le
    (cellInterp f v t x - cellInterp f v t y) (A x - A y)
  rw [hA, sub_sub_sub_comm, hd x, hd y, ← Finset.sum_sub_distrib] at hrev
  refine hrev.trans ?_
  calc
    _ ≤ ∑ _i : Fin 4, (42 * e * ‖x - y‖ + 42 * e * ‖x - y‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [add_sub_add_comm]
      exact (norm_add_le _ _).trans (add_le_add
        (cell_max_smul_sub (ha i) (hu i) hr)
        (cell_max_smul_sub (hneg i) (hw i) hr))
    _ = 336 * e * ‖x - y‖ := by
      rw [Fin.sum_univ_four]
      ring

end BallRigidity
