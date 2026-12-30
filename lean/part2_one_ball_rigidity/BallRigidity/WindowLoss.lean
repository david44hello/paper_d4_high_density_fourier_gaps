-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PhaseAt

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real FourierTransform
open scoped Topology Classical SchwartzMap

namespace MatchedWindow

variable {X : Config} {c : E4} {R η C S D : ℝ}

theorem loss_bound (W : MatchedWindow X c R η) (hu : X.UnitGap)
    (hc : 0 < C) (hw : W.Bounded C) (he : 0 ≤ η) (hr : 1 ≤ R)
    (hs : 10 ≤ S) (hd : 0 < D) {θ : Probe4}
    (hp : ProbeAt S⁻¹ θ) (hK : SmoothDecay S D (kernel θ))
    (y : D4) (hy : dist y.val c ≤ 5*R/8) (v : E4) (hv : frequency v) :
    loss (X.translate (-y.val)) v θ ≤ 2000*C*D*(η^2 + (S/R)^8) := by
  have hS : 1 ≤ S := by linarith only [hs]
  have hg : Gap (X.translate (-y.val)) 0 :=
    ((gap_zero X).mpr hu).translate (-y.val)
  let p (i : X.Site) := X.pos i + -y.val
  let f (i : X.Site) := (𝓕 θ) (p i)
  let g (i : X.Site) := phase v (p i) * f i
  have hdec (t : E4) : ‖(𝓕 θ) t‖ ≤ D * spatialWeight S t := by
    rw [hp.2.2.2 t, spatialWeight, ← mul_assoc, ← div_eq_mul_inv]
    exact (le_abs_self _).trans (hK.2 t).1
  have hf (i : X.Site) : ‖f i‖ ≤ D * spatialWeight S (X.pos i - y.val) := by
    rw [sub_eq_add_neg]
    exact hdec (p i)
  have hg' (i : X.Site) : ‖g i‖ ≤ D * spatialWeight S (X.pos i - y.val) := by
    dsimp only [g]
    rw [norm_mul, BallRigidity.phase_norm, one_mul]
    exact hf i
  obtain ⟨hfs, hft⟩ := hw.tail y.val hy S hS f D hd.le hf
  have hgt := (hw.tail y.val hy S hS g D hd.le hg').2
  -- The untwisted probe has exact mass one half.
  have hsum : (∑' i, f i).re = 1/2 := by
    rw [Complex.re_tsum hfs]
    exact (probe_sum hg hs (inv_nonneg.mpr (zero_le_one.trans hS)) hp).tsum_eq
  have hleft := (Complex.re_le_norm _).trans hft
  rw [Complex.sub_re, hsum] at hleft
  rw [norm_sub_rev] at hgt
  have hright := (Complex.re_le_norm _).trans hgt
  rw [Complex.sub_re] at hright
  -- On matched sites the real phase error is quadratic in the displacement.
  have hpos (x : D4) : p (W.site x) = W.z x - y.val :=
    (sub_eq_add_neg (W.z x) y.val).symm
  have hre (a : X.Site → ℂ) :
      (∑ x ∈ W.labels, a (W.site x)).re =
        ∑ x ∈ W.labels, (a (W.site x)).re :=
    map_sum Complex.reCLM (fun x => a (W.site x)) W.labels
  have hfin :
      (∑ x ∈ W.labels, f (W.site x)).re -
        (∑ x ∈ W.labels, g (W.site x)).re ≤ 1000 * η^2 * D * C := by
    rw [hre f, hre g, ← Finset.sum_sub_distrib]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw.mass y.val S hS)
      (show 0 ≤ 1000 * η^2 * D by positivity))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    have hphase : 1 - (phase v (W.u x)).re ≤ 1000 * η^2 := by
      refine (le_abs_self _).trans ((phase_small hv (W.u x)).1.trans ?_)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (W.u_le x hx) 2) (by norm_num)
    dsimp only [g, f]
    rw [hpos x, W.phase_eq hv y x, Complex.mul_re, probe_real θ hp.2.2.2,
      mul_zero, sub_zero, ← one_sub_mul, ← hp.2.2.2, mul_assoc _ D]
    exact mul_le_mul hphase (hdec _) (norm_nonneg _) (by positivity)
  change 1/2 - (∑' i, g i).re ≤ _
  have hCD := mul_nonneg hc.le hd.le
  have hSR := div_nonneg (zero_le_one.trans hS) (zero_le_one.trans hr)
  linarith only [hleft, hright, hfin, mul_nonneg hCD (pow_nonneg he 2),
    mul_nonneg hCD (pow_nonneg hSR 8)]

end MatchedWindow

end BallRigidity

end

end
