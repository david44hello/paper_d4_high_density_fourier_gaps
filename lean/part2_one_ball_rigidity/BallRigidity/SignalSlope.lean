-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SignalData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

namespace Frame

variable {n : E4} (V : Frame n) (T : TimeProfile) (Q : Screen)

theorem slope_error :
    ∃ C : ℝ, 0 < C ∧ ∀ {P R : ℝ}, 1 ≤ P → ∀ x u : E4, coord n R x ≤ 1 →
    |∑ j, P⁻¹ * ((V.basis j u).re * (superpose T.A (coord n R x)).re * Q.partialK j (loc P R x))| ≤
      C * P⁻¹ * (1/(2-coord n R x)^301) * (Q.q (loc P R x))^299 * atten P R x * ‖u‖^2 := by
  choose B hB hTaylor using fun j => (V.basis_form j).taylor
  refine ⟨∑ j : Fin 4, B j * T.C * Q.D,
    Finset.sum_pos (fun j _ => mul_pos (mul_pos (hB j) T.pos) Q.pos)
      Finset.univ_nonempty, ?_⟩
  intro P R hP x u hx
  have hPinv : 0 ≤ P⁻¹ := inv_nonneg.mpr (zero_le_one.trans hP)
  have ht := T.small (coord n R x) hx
  have ht0 := (abs_nonneg _).trans ht
  simp only [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  have hk : |Q.partialK j (loc P R x)| ≤
      Q.D * (Q.q (loc P R x))^299 * atten P R x := by
    rw [Screen.partialK, ← Real.norm_eq_abs]
    have h := (fderiv ℝ Q.K (loc P R x)).le_opNorm (gridBasis j)
    rw [(grid_axes j).1.1, mul_one] at h
    exact h.trans (Q.slope (loc P R x))
  have hb := (hTaylor j u).1
  have hb0 := (abs_nonneg _).trans hb
  have hbt := mul_le_mul hb ht (abs_nonneg _) hb0
  have hprod := mul_le_mul hbt hk (abs_nonneg _) (mul_nonneg hb0 ht0)
  simp only [abs_mul, abs_of_nonneg hPinv]
  refine (mul_le_mul_of_nonneg_left hprod hPinv).trans_eq ?_
  simp only [div_eq_mul_inv, one_mul]
  ac_rfl

end Frame

end BallRigidity

end

end
