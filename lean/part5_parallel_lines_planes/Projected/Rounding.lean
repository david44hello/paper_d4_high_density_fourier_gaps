-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ExtendLattice
public import Projected.Covering
public import Mathlib.Algebra.Order.Round

/-!
# Successive rounding in the transverse three-frame
Version 1.00. Part I, §1. Round from the last Gram-Schmidt direction to
the first, keeping the axial component of the error separate.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace

set_option autoImplicit false

private theorem round_smul_sq_le (t : ℝ) (p : E4) :
    ‖(t - (round t : ℝ)) • p‖ ^ 2 ≤ ‖p‖ ^ 2 / 4 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow]
  calc
    _ ≤ (1 / 2 : ℝ) ^ 2 * ‖p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round t) 2)
        (sq_nonneg _)
    _ = _ := by ring

variable {v : E4} {b u : Frame} {c10 c21 c20 x y z : ℝ}

private theorem shift_error_sq (h : NormalFrame v b) (w : E4) (m : Fin 3 → ℤ) :
    ‖w - shift b m‖ ^ 2 = ⟪v, w⟫_ℝ ^ 2 + ‖w - ⟪v, w⟫_ℝ • v - shift b m‖ ^ 2 := by
  have he : ⟪v, w - shift b m⟫_ℝ = ⟪v, w⟫_ℝ := by
    simp [shift, inner_sub_right, inner_sum, real_inner_smul_right, h.2.2]
  rw [sub_right_comm w, norm_sub_sq_real (w - shift b m), real_inner_smul_right,
    real_inner_comm v (w - shift b m), he, norm_smul, Real.norm_eq_abs, h.1, mul_one, sq_abs]
  ring

variable (h : NormalFrame v b)
    (h01 : ⟪u 0, u 1⟫_ℝ = 0) (h02 : ⟪u 0, u 2⟫_ℝ = 0) (h12 : ⟪u 1, u 2⟫_ℝ = 0)
    (hb0 : b 0 = u 0) (hb1 : b 1 = u 1 + c10 • u 0)
    (hb2 : b 2 = u 2 + c21 • u 1 + c20 • u 0)
    (hx : ‖u 0‖ ^ 2 = x) (hy : ‖u 1‖ ^ 2 = y) (hz : ‖u 2‖ ^ 2 = z)

include h h01 h02 h12 hb0 hb1 hb2 hx hy hz

/-- Rounding the last coefficient first lets each earlier coefficient absorb
the errors from the later lifts. Each orthogonal direction then contributes
at most one quarter of its squared length. -/
theorem exists_shift_rounding (w : E4) :
    ∃ m : Fin 3 → ℤ, ‖w - shift b m‖ ^ 2 ≤ ⟪v, w⟫_ℝ ^ 2 + (x + y + z) / 4 := by
  have hmem : w - ⟪v, w⟫_ℝ • v ∈ Submodule.span ℝ (Set.range b) := by
    apply (Set.ext_iff.mp (frame_span_eq_of_normal h.2.1 h.1 h.2.2) _).mpr
    change ⟪v, w - ⟪v, w⟫_ℝ • v⟫_ℝ = 0
    simp [inner_sub_right, real_inner_smul_right, h.1]
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  let t₂ := a 2
  let t₁ := a 1 + (a 2 - (round t₂ : ℝ)) * c21
  let t₀ := a 0 + (a 1 - (round t₁ : ℝ)) * c10 + (a 2 - (round t₂ : ℝ)) * c20
  let m : Fin 3 → ℤ := ![round t₀, round t₁, round t₂]
  have herr : w - ⟪v, w⟫_ℝ • v - shift b m =
      (t₀ - (round t₀ : ℝ)) • u 0 + (t₁ - (round t₁ : ℝ)) • u 1 +
        (t₂ - (round t₂ : ℝ)) • u 2 := by
    rw [← ha, shift, Fin.sum_univ_three, Fin.sum_univ_three, hb0, hb1, hb2]
    rw [show m 0 = round t₀ by rfl, show m 1 = round t₁ by rfl, show m 2 = round t₂ by rfl]
    dsimp only [t₀, t₁, t₂]
    module
  refine ⟨m, ?_⟩
  rw [shift_error_sq h, herr, ← hx, ← hy, ← hz, add_div, add_div]
  simp only [norm_add_sq_real, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    h01, h02, h12, mul_zero, add_zero]
  exact add_le_add le_rfl (add_le_add
    (add_le_add (round_smul_sq_le t₀ _) (round_smul_sq_le t₁ _)) (round_smul_sq_le t₂ _))

/-- The lift inequalities and the squared covolume bound give the uniform
transverse error in Part I, §1. -/
theorem exists_shift_rounding_le (hx₁ : 1 ≤ x) (hy₁ : 3 * x / 4 ≤ y)
    (hz₁ : 3 * y / 4 ≤ z) (hxyz : x * y * z ≤ 1) (w : E4) :
    ∃ m : Fin 3 → ℤ, ‖w - shift b m‖ ^ 2 ≤ ⟪v, w⟫_ℝ ^ 2 + 37 / 48 := by
  obtain ⟨m, hm⟩ := exists_shift_rounding h h01 h02 h12 hb0 hb1 hb2 hx hy hz w
  exact ⟨m, hm.trans (add_le_add le_rfl (Covering.projected_rounding_le hx₁ hy₁ hz₁ hxyz))⟩

end Projected
