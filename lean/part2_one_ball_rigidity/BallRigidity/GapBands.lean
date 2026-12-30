-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Bands
public import BallRigidity.GapShift

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

theorem inward_support {a δ S : ℝ} (ha : 0 < a) (hs : 1 ≤ S) (hδ : 0 ≤ δ)
    (hd : δ*S < a/300) {v : E4} {θ : Probe4} (hb : InBand a v θ)
    {k : E4} (hk : S • k ∈ tsupport θ) :
    ‖k‖ < 1-δ ∧ ‖v+k‖ < 1-δ := by
  have hS : 0 ≤ S := zero_le_one.trans hs
  have hn : ‖S • k‖ = S * ‖k‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hS]
  obtain ⟨hlo, hhi⟩ := hb.2.1.2 _ hk
  rw [hn] at hlo hhi
  have hkpos : 0 < ‖k‖ :=
    pos_of_mul_pos_right (ha.trans_le hlo) hS
  have hupper : ‖k‖ ≤ 73 / 100 :=
    (le_mul_of_one_le_left hkpos.le hs).trans hhi
  have hmargin : 300 * δ < ‖k‖ := by
    refine lt_of_mul_lt_mul_left ?_ hS
    calc
      S * (300 * δ) = δ * S * 300 := by ring
      _ < a := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 300)).mp hd
      _ ≤ S * ‖k‖ := hlo
  have hshort : ‖k‖ < 1 - δ := by
    linarith only [hupper, hmargin]
  have hdir : ⟪S • k, v⟫_ℝ < -(37 / 100) * ‖S • k‖ :=
    (hb.2.2 _ hk).2
  rw [real_inner_smul_left, real_inner_comm, hn,
    mul_left_comm (-(37 / 100 : ℝ)) S] at hdir
  have hinner : ⟪v, k⟫_ℝ < -(37 / 100) * ‖k‖ :=
    lt_of_mul_lt_mul_left hdir hS
  have hcross : 2 * ⟪v, k⟫_ℝ < -(74 / 100) * ‖k‖ := by
    linarith only [hinner]
  have hk2 : ‖k‖ ^ 2 ≤ 73 / 100 * ‖k‖ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hupper hkpos.le
  refine ⟨hshort, ?_⟩
  apply (sq_lt_sq₀ (norm_nonneg (v + k)) (hkpos.trans hshort).le).mp
  rw [norm_add_sq_real, hb.1.1, sub_sq, one_pow]
  linarith only [hcross, hk2, hmargin, hδ, sq_nonneg δ]

theorem phase_integral {v : E4} (hv : frequency v) (x : D4) :
    phase v x.val = 1 := by
  obtain ⟨n, hn⟩ := hv.2 x
  have harg :
      ((-2 * π * ⟪v, x.val⟫_ℝ : ℝ) : ℂ) * Complex.I =
        ((-n : ℤ) : ℂ) * (2 * π * Complex.I) := by
    rw [hn]
    push_cast
    ring
  rw [phase, waveFactor, harg, Complex.exp_int_mul_two_pi_mul_I]

theorem phase_add (v x y : E4) :
    phase v (x+y) = phase v x * phase v y := by
  unfold phase waveFactor
  rw [inner_add_right, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

end BallRigidity

end

end
