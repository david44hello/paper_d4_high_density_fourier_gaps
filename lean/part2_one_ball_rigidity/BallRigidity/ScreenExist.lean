-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.ScreenProduct
public import BallRigidity.ScreenPositive
public import BallRigidity.ScreenDerivative
public import BallRigidity.ScreenTaylor
public import BallRigidity.PacketData

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

private theorem smooth_larger {A B : ℝ} (h : A ≤ B) {q : E4 → ℝ} (hq : SmoothDecay 1 A q) :
    SmoothDecay 1 B q := by
  refine ⟨hq.1, fun x => ?_⟩
  have hw : 0 ≤ decay 1 x 12 := by unfold decay; positivity
  have hi := mul_le_mul_of_nonneg_right h hw
  have ht := hq.2 x
  simp only [one_pow, div_one] at ht ⊢
  exact ⟨ht.1.trans hi, ht.2.1.trans hi, ht.2.2.trans hi⟩

theorem screen_exists : Nonempty Screen := by
  obtain ⟨q,c,hq,hc,hn,hl⟩ := real_band_exists
  obtain ⟨A,hA,hs⟩ := hq.smooth
  let K := fun x => q x ^ 300
  have hb : realBand K := hq.pow 300 (by decide)
  obtain ⟨B,hB,hK⟩ := hb.smooth
  refine ⟨K,q,B+300*A,c^300,by positivity,by positivity,
    fun x hx => pow_le_pow_left₀ hc.le (hl x hx) _,
    smooth_larger (by linarith) hK,hn,fun _ => rfl,?_,hb,hb.deriv⟩
  intro x
  have hd := (hs.1.differentiable (by decide) x).hasFDerivAt.pow 300
  unfold K
  rw [hd.fderiv, norm_smul, nsmul_eq_mul, Real.norm_of_nonneg (mul_nonneg
    (Nat.cast_nonneg _) (pow_nonneg (hn x) _))]
  have hdx := (hs.2 x).2.1
  rw [one_pow, div_one] at hdx
  change ((300:ℕ) : ℝ) * (q x)^299 * ‖fderiv ℝ q x‖ ≤ _
  push_cast
  have hx := hn x
  calc
    _ ≤ 300*(q x)^299 * (A * decay 1 x 12) :=
      mul_le_mul_of_nonneg_left hdx (by positivity)
    _ = (300*A) * (q x)^299 * decay 1 x 12 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) (by positivity))
      (by unfold decay; positivity)

theorem Screen.kernel_decay (Q : Screen) : Decays Q.K := by
  refine ⟨Q.D,Q.pos,fun x => ?_⟩
  simpa only [one_pow, div_one] using (Q.decay.2 x).1

theorem Screen.grad_decay (Q : Screen) (v : E4) : Decays (fun x => fderiv ℝ Q.K x v) := by
  have hd := Q.pos
  refine ⟨Q.D * ‖v‖ + 1, by positivity, fun x => ?_⟩
  have h := (Q.decay.2 x).2.1
  rw [one_pow, div_one] at h
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ Q.K x).le_opNorm v).trans ((mul_le_mul_of_nonneg_right h
    (norm_nonneg _)).trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by unfold BallRigidity.decay; positivity)

end BallRigidity
