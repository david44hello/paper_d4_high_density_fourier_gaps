-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PacketData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem tone_integral {A : ℝ → ℂ} (ha : rapid A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℂ) (M l h : ℝ), 0 ≤ M → 0 ≤ l → 0 < h →
      (∀ s, ‖f s‖ ≤ M) → (∀ s, l < s → s < h → f s = 0) →
      ‖∫ s in Set.Ioi (0:ℝ), A s * f s‖ ≤ C * M * (l^280 + 1/h^12) := by
  let u (s : ℝ) : ℝ := ‖A s‖ / s^280
  let v (s : ℝ) : ℝ := ‖A s‖ * s^12
  have hu : Integrable u (volume.restrict (Set.Ioi 0)) := ha.2.2.1
  have hv : Integrable v (volume.restrict (Set.Ioi 0)) := ha.2.2.2
  let U : ℝ := ∫ s in Set.Ioi (0 : ℝ), u s
  let V : ℝ := ∫ s in Set.Ioi (0 : ℝ), v s
  let C : ℝ := max 1 (max U V)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left 1 (max U V))
  have hU : U ≤ C := (le_max_left U V).trans (le_max_right 1 (max U V))
  have hV : V ≤ C := (le_max_right U V).trans (le_max_right 1 (max U V))
  refine ⟨C, hC, ?_⟩
  intro f M l h hM hl hh hf hzero
  have hl280 : 0 ≤ l^280 := pow_nonneg hl 280
  have hh12 : 0 < h^12 := pow_pos hh 12
  have hinv : 0 ≤ 1 / h^12 := div_nonneg zero_le_one hh12.le
  have hL := hu.const_mul (l^280)
  have hH := hv.const_mul (1 / h^12)
  calc
    ‖∫ s in Set.Ioi (0 : ℝ), A s * f s‖
        ≤ ∫ s in Set.Ioi (0 : ℝ), M * (l^280 * u s + (1 / h^12) * v s) := by
          refine norm_integral_le_of_norm_le ((hL.add hH).const_mul M) ?_
          refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
          intro s hs
          change 0 < s at hs
          change ‖A s * f s‖ ≤ M * (l^280 * u s + (1 / h^12) * v s)
          have hu0 : 0 ≤ u s :=
            div_nonneg (norm_nonneg _) (pow_nonneg hs.le 280)
          have hv0 : 0 ≤ v s :=
            mul_nonneg (norm_nonneg _) (pow_nonneg hs.le 12)
          by_cases hmid : l < s ∧ s < h
          · rw [hzero s hmid.1 hmid.2, mul_zero, norm_zero]
            exact mul_nonneg hM
              (add_nonneg (mul_nonneg hl280 hu0) (mul_nonneg hinv hv0))
          rw [norm_mul, mul_comm ‖A s‖]
          refine (mul_le_mul_of_nonneg_right (hf s) (norm_nonneg (A s))).trans
            (mul_le_mul_of_nonneg_left ?_ hM)
          rcases le_or_gt s l with hsl | hls
          · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hinv hv0))
            calc
              ‖A s‖ = u s * s^280 :=
                (div_mul_cancel₀ ‖A s‖ (pow_pos hs 280).ne').symm
              _ ≤ u s * l^280 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsl 280) hu0
              _ = l^280 * u s := mul_comm _ _
          · have hhs : h ≤ s := le_of_not_gt (fun hsh => hmid ⟨hls, hsh⟩)
            refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hl280 hu0))
            rw [one_div, le_inv_mul_iff₀ hh12, mul_comm (h^12)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hhs 12)
              (norm_nonneg (A s))
    _ = M * (l^280 * U + (1 / h^12) * V) := by
          rw [integral_const_mul, integral_add hL hH,
            integral_const_mul, integral_const_mul]
    _ ≤ M * (l^280 * C + (1 / h^12) * C) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hU hl280)
              (mul_le_mul_of_nonneg_left hV hinv)) hM
    _ = C * M * (l^280 + 1 / h^12) := by
          rw [← add_mul, mul_comm (l^280 + 1 / h^12) C, ← mul_assoc, mul_comm M C]

end BallRigidity

end

end
