-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Escape

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

theorem half_interior {w : ℕ → E4} (h : Tendsto (fun n => ‖w n‖) atTop atTop) :
    ∃ (s : ℕ → ℕ) (v : E4), StrictMono s ∧ ‖v‖ = 1 ∧
      ∀ y : E4, 0 < ⟪y, v⟫_ℝ → ∃ a : ℝ, 0 < a ∧
        ∀ᶠ n in atTop, dist y (w (s n)) + a ≤ ‖w (s n)‖ := by
  let u (n : ℕ) : E4 := ‖w n‖⁻¹ • w n
  have hu (n : ℕ) (hn : 0 < ‖w n‖) : ‖u n‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have hunit : ∀ᶠ n in atTop, u n ∈ Metric.sphere (0 : E4) 1 := by
    filter_upwards [h.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    rw [Metric.mem_sphere, dist_zero_right]
    exact hu n hn
  obtain ⟨v, hv, s, hs, hlim⟩ :=
    (isCompact_sphere (0 : E4) 1).tendsto_subseq' hunit.frequently
  rw [Metric.mem_sphere, dist_zero_right] at hv
  refine ⟨s, v, hs, hv, ?_⟩
  intro y hy
  let a : ℝ := ⟪y, v⟫_ℝ / 4
  have ha : 0 < a := div_pos hy (by norm_num)
  have hcut : 2 * a < ⟪y, v⟫_ℝ := by
    dsimp only [a]
    linarith only [hy]
  refine ⟨a, ha, ?_⟩
  have hinner : Tendsto (fun n => ⟪y, u (s n)⟫_ℝ) atTop (𝓝 (⟪y, v⟫_ℝ)) :=
    (tendsto_const_nhds (x := y)).inner (𝕜 := ℝ) hlim
  have hnorm : Tendsto (fun n => ‖w (s n)‖) atTop atTop :=
    h.comp hs.tendsto_atTop
  filter_upwards [hinner.eventually (lt_mem_nhds hcut),
    hnorm.eventually (eventually_ge_atTop a),
    hnorm.eventually (eventually_ge_atTop (‖y‖ ^ 2 / (2 * a)))] with n hdir hna hny
  have hpos : 0 < ‖w (s n)‖ := ha.trans_le hna
  have hsize : ‖y‖ ^ 2 ≤ ‖w (s n)‖ * (2 * a) :=
    (div_le_iff₀ (by positivity : 0 < 2 * a)).mp hny
  change 2 * a < ⟪y, ‖w (s n)‖⁻¹ • w (s n)⟫_ℝ at hdir
  rw [real_inner_smul_right, ← div_eq_inv_mul] at hdir
  have hproj : 2 * a * ‖w (s n)‖ < ⟪y, w (s n)⟫_ℝ :=
    (lt_div_iff₀ hpos).mp hdir
  apply le_sub_iff_add_le.mp
  refine le_of_sq_le_sq ?_ (sub_nonneg.mpr hna)
  rw [dist_eq_norm, norm_sub_sq_real]
  nlinarith only [hsize, hproj, sq_nonneg a]

end BallRigidity
