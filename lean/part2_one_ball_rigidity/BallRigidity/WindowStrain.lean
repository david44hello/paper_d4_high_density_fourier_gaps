-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.WindowMoment
public import BallRigidity.WindowLoss
public import BallRigidity.WindowTensor
public import BallRigidity.WindowTrace
public import BallRigidity.QuadBound
public import BallRigidity.WindowLine
public import BallRigidity.WindowSegment

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

namespace MatchedWindow
variable {X : Config} {c : E4} {R η C S D : ℝ}

private theorem strain_budget (hc : 0 < C) (hd : 0 < D) (hs : 10 ≤ S)
    (hr : 1 ≤ R) {L M H : ℝ}
    (hl : L ≤ 2000*C*D*(η^2 + (S/R)^8))
    (hm : M ≤ (0+(S⁻¹)^2)/2 + 10*S⁻¹*L)
    (hh : H ≤ 2*M + 4000*C*D*strainScale R η S) :
    H ≤ (1+10^7*C*D)*strainScale R η S := by
  have hS : 0 < S := by linarith
  have hR : 0 < R := by linarith
  have hinv : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hl' := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hS.le)
  have ht := mul_le_mul_of_nonneg_right hinv
    (show 0 ≤ C*D*(S/R)^8 by positivity)
  have h1 : 0 ≤ C*D*(S⁻¹)^2 := by positivity
  have h2 : 0 ≤ C*D*S⁻¹*η^2 := by positivity
  have h3 : 0 ≤ C*D*(S/R)^8 := by positivity
  have h4 : 0 ≤ η^2*S⁻¹ := by positivity
  have h5 : 0 ≤ (S/R)^8 := by positivity
  simp only [strainScale, div_eq_mul_inv, ← inv_pow] at hh ⊢
  simp only [div_eq_mul_inv] at ht hl' h3 h5
  linarith only [hm,hh,hl',ht,h1,h2,h3,h4,h5]

theorem segment_bound (W : MatchedWindow X c R η) (hu : X.UnitGap)
    (hc : 0 < C) (hw : W.Bounded C) (he : 0 ≤ η) (he' : η ≤ 1) (hr : 32 ≤ R)
    (hs : 10 ≤ S) (hd : 0 < D) {φ θ : Probe4}
    (ht : scaledTest φ θ S) (hp : ProbeAt S⁻¹ θ) (hK : SmoothDecay S D (kernel θ))
    (a b : E4) (ha : dist a c < R/2) (hb : dist b c < R/2) :
    |W.field θ b (b-a) - W.field θ a (b-a)| ≤
      4*R^2*(1001*((1+10^7*C*D)*strainScale R η S)) := by
  have hR : 1 ≤ R := by linarith
  have hS : 0 < S := by linarith
  have hscale : 0 ≤ strainScale R η S := by unfold strainScale; positivity
  let B := (1+10^7*C*D)*strainScale R η S
  have hB : 0 ≤ B := by unfold B; positivity
  apply W.line_sum θ (by positivity) hr _ a b ha hb
  intro p w hpc hw'
  obtain ⟨y,hy⟩ := lattice_round (IsometryEquiv.refl E4) p
  change dist y.val p ≤ 1 at hy
  have hy' : dist y.val c ≤ 5*R/8 := by linarith [dist_triangle y.val p c]
  obtain ⟨A,hA,htr,hv⟩ := W.window_tensor θ y.val
  have htrace : |A.trace| ≤ B := by
    rw [htr]
    refine (W.divergence_bound hu hc hw he' hR hs hd ht hp hK _ hy').trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hscale
  have hfreq (v : E4) (hf : frequency v) : quad A v ≤ B := by
    rw [hv]
    have hg := ((gap_zero _).mpr hu).translate (-y.val)
    have hm := (inward_moment (inv_pos.mpr hS)
      (by rw [one_div]; exact inv_anti₀ (by norm_num) hs) le_rfl
      (inv_nonneg.mpr hS.le) hg v hf.1 θ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).2
    exact strain_budget hc hd hs hR (W.loss_bound hu hc hw he hR hs hd hp hK y hy' v hf)
      hm (W.moment_bound hc hw he hR hs hd hp hK y hy' v hf)
  have hh := quad_bound hB hA htrace hfreq w hw'
  rw [hv] at hh
  have hk := W.strain_step hc hw he' hs hd ht hK p y.val w
    (by rwa [dist_comm]) hw'
  have hle : 10^7*C*D/S^2 ≤ B := by
    calc
      _ = 10^7*C*D*(1/S^2) := by ring
      _ ≤ (1+10^7*C*D)*strainScale R η S := by
        apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
        unfold strainScale
        exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  change _ ≤ 1001*B
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2,
    (abs_le.mp hk).1, (abs_le.mp hk).2, hle])

end MatchedWindow

end BallRigidity
