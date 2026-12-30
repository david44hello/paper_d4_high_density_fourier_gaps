-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SignalGradient
public import BallRigidity.SignalYoung
public import BallRigidity.SignalSlope

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

namespace Frame
variable {n : E4} (V : Frame n) (T : TimeProfile) (Q : Screen)

private theorem collect_positive {z d m t j e : ℝ} (hz : z ≤ t*d)
    (hm : t*d*2 ≤ m) (hj : -j ≤ (t+e)*d) (he : e*d ≤ e) : z ≤ m+j+e := by
  linarith only [hz,hm,hj,he]

private theorem scale_prod (a b r d q : ℝ) :
    (a*b/2*(1/r)*q)*d*2 = a*d*(b/r)*q := by ring

theorem positive (hn : ‖n‖ = 1) : V.Positive T Q := by
  obtain ⟨b,hb,hs⟩ := V.slope_error T Q
  let a := V.c*T.c
  have ha := mul_pos V.pos T.lower_pos
  obtain ⟨C,hC,hy⟩ := young_loss ha hb
  have hq := Q.lower_pos
  refine ⟨(a/2)*(1/3^302)*Q.c,C,by unfold a; positivity,hC,?_⟩
  intro P R hp hr x u hu ht
  have hP : 0 < P := zero_lt_one.trans_le hp
  have hR : 0 < R := by linarith
  have hu' : ‖u‖ ≤ 1 := hu.symm.trans_le (lattice_le _)
  rw [V.effect_real T Q hn hr x u hu' ht, V.signal_real T Q P R x u ht]
  let r := 2 - coord n R x
  let z := loc P R x
  have hr1 : 1 ≤ r := by unfold r; linarith
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hw : 0 ≤ atten P R x := by unfold atten decay; positivity
  have hw1 : atten P R x ≤ 1 := by
    unfold atten decay
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hK : 0 ≤ Q.K z := by rw [Q.power]; exact pow_nonneg (Q.q_nonneg z) 300
  have huv : V.c * ‖u‖^2 ≤ (V.normal u).re := by exact (congrArg (fun d : ℝ => V.c*d^2) hu.symm).trans_le (V.lower u)
  have hl : T.c/r^302 ≤ (superpose (amplDeriv T.A) (coord n R x)).re := T.lower _ ht
  have hv := V.pos
  have ht0 := T.lower_pos
  have hmain : (a/2 * (1/r^302) * Q.K z) * ‖u‖^2 * 2 ≤
      (V.normal u).re * (superpose (amplDeriv T.A) (coord n R x)).re * Q.K z := by
    have h := mul_le_mul huv hl (div_nonneg ht0.le (pow_nonneg hr0.le 302))
      ((mul_nonneg hv.le (sq_nonneg _)).trans huv)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h hK)
    exact le_of_eq (scale_prod V.c T.c (r^302) (‖u‖^2) (Q.K z))
  have hcore : (if ‖x‖ ≤ R then a/2*(1/3^302)*Q.c*‖u‖^2 else 0) ≤
      (a/2 * (1/r^302) * Q.K z) * ‖u‖^2 := by
    split
    next hx =>
      have hx' : ‖z‖ ≤ 1 := by
        rw [show z = (P*R)⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_le_iff₀ (by positivity), mul_one]
        exact hx.trans (le_mul_of_one_le_left hR.le hp)
      have hnr : r ≤ 3 := by
        have hi := (neg_le_abs ⟪n,x⟫_ℝ).trans (abs_real_inner_le_norm n x)
        rw [hn,one_mul] at hi
        have hc : -1 ≤ coord n R x := (le_div_iff₀ hR).mpr (by linarith only [hi,hx])
        unfold r; linarith only [hc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      refine mul_le_mul ?_ (Q.lower _ hx') hq.le (by unfold a; positivity)
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left zero_le_one (pow_pos hr0 302)
          (pow_le_pow_left₀ hr0.le hnr 302)) (by unfold a; positivity)
    next => unfold a; positivity
  have hcorr := (neg_le_abs _).trans (hs hp x u ht)
  have hy' := hy hp hr1 (Q.q_nonneg z) hw hw1
  rw [← Q.power z] at hy'
  have htiny := mul_le_of_le_one_right (show 0 ≤ C/P^280 * atten P R x by positivity)
    (pow_le_one₀ (norm_nonneg _) hu' (n := 2))
  have herr := hcorr.trans (mul_le_mul_of_nonneg_right hy' (sq_nonneg _))
  exact collect_positive hcore hmain herr htiny

end Frame

end BallRigidity
