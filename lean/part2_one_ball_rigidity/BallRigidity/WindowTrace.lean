-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.WindowData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

namespace MatchedWindow

variable {X : Config} {c : E4} {R η C S D : ℝ}

set_option maxHeartbeats 600000 in
theorem divergence_bound (W : MatchedWindow X c R η) (hu : X.UnitGap)
    (hc : 0 < C) (hw : W.Bounded C) (he : η ≤ 1) (hr : 1 ≤ R)
    (hs : 10 ≤ S) (hd : 0 < D) {φ θ : Probe4}
    (ht : scaledTest φ θ S) (hp : ProbeAt S⁻¹ θ) (hK : SmoothDecay S D (kernel θ))
    (y : E4) (hy : dist y c ≤ 5*R/8) :
    |W.divergence θ y| ≤ (10^7 * C * D) * strainScale R η S := by
  have h1 : 1 ≤ S := by linarith only [hs]
  have hS : 0 < S := zero_lt_one.trans_le h1
  let T := D*C*(S/R)^8
  let M := ∑ x ∈ W.labels, kernel θ (W.z x - y)
  let L := ∑ x ∈ W.labels, kernel θ (x.val - y)
  let G := ∑ x ∈ W.labels, grad θ (W.z x - y) (W.u x)
  -- Restrict the translated probe identity to the indicated finite labels.
  have hcut (Y : Config) (hY : Y.UnitGap) (p : D4 → Y.Site)
      (htail : ∀ (f : Y.Site → ℂ) (A : ℝ), 0 ≤ A →
        (∀ i, ‖f i‖ ≤ A * spatialWeight S (Y.pos i - y)) →
        Summable f ∧
          ‖(∑' i, f i) - ∑ x ∈ W.labels, f (p x)‖ ≤ A*C*(S/R)^8) :
      |1/2 - ∑ x ∈ W.labels, kernel θ (Y.pos (p x) - y)| ≤ T := by
    have hsum : HasSum (fun i : Y.Site => kernel θ (Y.pos i - y)) (1/2) := by
      simp only [sub_eq_add_neg]
      exact probe_sum (((gap_zero Y).mpr hY).translate (-y)) hs
        (inv_nonneg.mpr hS.le) hp
    have hbound (i : Y.Site) :
        ‖(kernel θ (Y.pos i - y) : ℂ)‖ ≤
          D * spatialWeight S (Y.pos i - y) := by
      rw [Complex.norm_real, Real.norm_eq_abs, spatialWeight,
        ← mul_assoc, ← div_eq_mul_inv]
      exact (hK.2 _).1
    rw [← hsum.tsum_eq, ← Real.norm_eq_abs, ← Complex.norm_real,
      Complex.ofReal_sub, Complex.ofReal_tsum, Complex.ofReal_sum]
    exact (htail (fun i => (kernel θ (Y.pos i - y) : ℂ)) D hd.le hbound).2
  have hM : |1/2 - M| ≤ T :=
    hcut X hu W.site (hw.tail y hy S h1)
  have hL : |1/2 - L| ≤ T :=
    hcut checkerboard FourierGaps.checkerboard_gap (fun x => x)
      (hw.lattice y hy S h1)
  have hdiff : |L - M| ≤ T + T := by
    rw [abs_sub_comm] at hL
    exact (abs_sub_le L (1/2) M).trans (add_le_add hL hM)
  -- Expand at each matched position and sum the weighted remainders.
  have hrem : |L - M + G| ≤ 10^6 * D / S^2 * C := by
    unfold L M G
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ x ∈ W.labels,
          (10^6 * D / S^2) * spatialWeight S (W.z x - y) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx2 : ‖W.u x‖ ≤ 2 :=
          (W.u_le x hx).trans (he.trans (by norm_num))
        have hshift : W.z x - y - W.u x = x.val - y := by
          unfold u
          abel
        have h := delta_gradient hs hd ht hK hx2 (W.z x - y)
        rw [deltaAt_eq_kernel_sub hS ht, hshift] at h
        refine h.trans_eq ?_
        simp only [spatialWeight, div_eq_mul_inv, ← inv_pow]
        ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hw.mass y S h1) (by positivity)
  have hG := (abs_sub (L - M + G) (L - M)).trans (add_le_add hrem hdiff)
  rw [add_sub_cancel_left] at hG
  change |(-2 : ℝ) * G| ≤ _
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left hG (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  calc
    _ = C * D * (2 * 10^6 * (1/S^2) + 4 * (S/R)^8) := by
      unfold T
      ring
    _ ≤ C * D * (10^7 * strainScale R η S) := by
      apply mul_le_mul_of_nonneg_left _ (mul_pos hc hd).le
      unfold strainScale
      have ha : 0 ≤ 1/S^2 := by positivity
      have hb : 0 ≤ η^2/S := by positivity
      have ht0 : 0 ≤ (S/R)^8 :=
        pow_nonneg (div_nonneg hS.le (zero_le_one.trans hr)) _
      linarith only [ha, hb, ht0]
    _ = _ := by ring

end MatchedWindow

end BallRigidity

end

end
