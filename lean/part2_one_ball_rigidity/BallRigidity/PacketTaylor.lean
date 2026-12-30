-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PacketData
public import BallRigidity.ScreenTaylor

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

private theorem packet_product_taylor {a b a' : ℂ} {k l d h s A B : ℝ}
    (hs : s ≤ 1) (hh : |h| ≤ s)
    (hb : ‖b‖ ≤ A) (ha' : ‖a'‖ ≤ A)
    (ht : ‖b - a + (h : ℂ) * a'‖ ≤ A * h^2)
    (hk : |k| ≤ B) (hd : |d| ≤ B * s)
    (hK : |l - k + d| ≤ 4096 * B * s^2) :
    ‖(h : ℂ) * a' * (k : ℂ) + a * (d : ℂ) -
      (a * (k : ℂ) - b * (l : ℂ))‖ ≤ 4099 * A * B * s^2 := by
  have hA : 0 ≤ A := (norm_nonneg b).trans hb
  have hs0 : 0 ≤ s := (abs_nonneg h).trans hh
  have ht' : ‖b - a + (h : ℂ) * a'‖ ≤ A * s^2 := by
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ hA)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg h) hh 2
  -- The time increment controls the mixed term.
  have hdiff : ‖b - a‖ ≤ 2 * A * s := by
    have hlin : ‖(h : ℂ) * a'‖ ≤ s * A := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hh ha' (norm_nonneg _) hs0
    have hsq : s^2 ≤ s := by
      rw [sq]
      exact mul_le_of_le_one_right hs0 hs
    have htri := norm_sub_le (b - a + (h : ℂ) * a') ((h : ℂ) * a')
    rw [add_sub_cancel_right] at htri
    refine htri.trans ((add_le_add
      (ht'.trans (mul_le_mul_of_nonneg_left hsq hA)) hlin).trans_eq ?_)
    ring
  have hsplit :
      (h : ℂ) * a' * (k : ℂ) + a * (d : ℂ) -
        (a * (k : ℂ) - b * (l : ℂ)) =
      (b - a + (h : ℂ) * a') * (k : ℂ) +
        b * ((l - k + d : ℝ) : ℂ) - (b - a) * (d : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_sub]
    ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (add_le_add
    (add_le_add
      (mul_le_mul ht' hk (abs_nonneg _) (by positivity))
      (mul_le_mul hb hK (abs_nonneg _) hA))
    (mul_le_mul hdiff hd (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem packet_taylor {n : E4} (hn : ‖n‖ = 1) (T : TimeProfile) (Q : Screen) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P R : ℝ}, 1 ≤ P → 1 ≤ R → ∀ x u : E4, ‖u‖ ≤ 1 →
      ‖packetGrad n T.A Q.K P R x u - (R:ℂ)*(packet n T.A Q.K P R x - packet n T.A Q.K P R (x-u))‖ ≤
        C*‖u‖^2*atten P R x := by
  have hT := T.pos
  have hQ := Q.pos
  refine ⟨4099 * T.C * Q.D, by positivity, ?_⟩
  intro P R hP hR x u hu
  have hp : 0 < P := zero_lt_one.trans_le hP
  have hr : 0 < R := zero_lt_one.trans_le hR
  let t := coord n R x
  let z := loc P R x
  let h := ⟪n,u⟫_ℝ / R
  let v := loc P R u
  let s := ‖u‖ / R
  have hs : s ≤ 1 := (div_le_self (norm_nonneg u) hR).trans hu
  have hh : |h| ≤ s := by
    dsimp only [h, s]
    rw [abs_div, abs_of_pos hr]
    apply div_le_div_of_nonneg_right _ hr.le
    simpa only [hn, one_mul] using abs_real_inner_le_norm n u
  have hv : ‖v‖ ≤ s := by
    dsimp only [v, loc, s]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hp hr).le),
      ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (norm_nonneg u) hr
      (le_mul_of_one_le_left hr.le hP)
  obtain ⟨hk, hdk, _⟩ := Q.decay.2 z
  simp only [one_pow, div_one] at hk hdk
  have hB : 0 ≤ Q.D * decay 1 z 12 := (abs_nonneg _).trans hk
  have hd : |fderiv ℝ Q.K z v| ≤ Q.D * decay 1 z 12 * s := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ Q.K z).le_opNorm v).trans
      (mul_le_mul hdk hv (norm_nonneg v) hB)
  have hspace :
      |Q.K (z-v) - Q.K z + fderiv ℝ Q.K z v| ≤
        4096 * (Q.D * decay 1 z 12) * s^2 := by
    refine (Q.remainder (x := z) (hv.trans hs)).trans ?_
    rw [mul_assoc (4096 : ℝ) Q.D]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg v) hv 2)
      (mul_nonneg (by norm_num) hB)
  have hprod := packet_product_taylor
    (a := superpose T.A t) (l := Q.K (z-v))
    hs hh (T.value (t-h)) (T.slope t) (T.remainder t h) hk hd hspace
  have hcoord : coord n R (x-u) = t-h := by
    dsimp only [t, h, coord]
    rw [inner_sub_right, sub_div]
  have hloc : loc P R (x-u) = z-v := by
    dsimp only [z, v, loc]
    rw [smul_sub]
  have hnormal : ⟪n,u⟫_ℝ = R * h := by
    dsimp only [h]
    rw [div_eq_inv_mul, mul_inv_cancel_left₀ hr.ne']
  have hspatial :
      P⁻¹ * fderiv ℝ Q.K z u = R * fderiv ℝ Q.K z v := by
    dsimp only [v, loc]
    rw [map_smul, smul_eq_mul, mul_inv_rev, mul_assoc,
      mul_inv_cancel_left₀ hr.ne']
  have hgrad :
      packetGrad n T.A Q.K P R x u =
        (R : ℂ) * ((h : ℂ) * superpose (amplDeriv T.A) t * (Q.K z : ℂ) +
          superpose T.A t * (fderiv ℝ Q.K z v : ℂ)) := by
    change superpose (amplDeriv T.A) t * (Q.K z : ℂ) * (⟪n,u⟫_ℝ : ℂ) +
      superpose T.A t * ((P⁻¹ * fderiv ℝ Q.K z u : ℝ) : ℂ) = _
    rw [hnormal, hspatial, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  have hscale : R * s^2 ≤ ‖u‖^2 := by
    have hrs : R * s = ‖u‖ := by
      dsimp only [s]
      rw [div_eq_inv_mul, mul_inv_cancel_left₀ hr.ne']
    rw [sq, ← mul_assoc, hrs, sq]
    exact mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg u) hR)
      (norm_nonneg u)
  rw [hgrad, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  simp only [packet, hcoord, hloc]
  refine (mul_le_mul_of_nonneg_left hprod hr.le).trans ?_
  rw [mul_left_comm R]
  refine (mul_le_mul_of_nonneg_left hscale
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4099) hT.le) hB)).trans_eq ?_
  dsimp only [z, atten]
  ring

end BallRigidity

end

end
