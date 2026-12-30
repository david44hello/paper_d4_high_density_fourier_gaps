-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Detector
public import BallRigidity.PeriodTest

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- The inverse eighth power weight controls the change of center all
along the path. Allow an extra 2M in the copied radius for the dilation. -/
theorem propagate {φ : ℕ → Probe} {m : ℕ} {θ e r b R : ℝ}
    (hd : DetectAt φ m θ e r b R) {X Y : Config} {d M : ℝ}
    (hp : Y.Periodic) (hy : Y.HalfDensity)
    (hδ : |d-1| ≤ step m) (hd2 : |d| ≤ 2)
    (hc : LocalCopy X Y d ((m+1) + 2*M))
    (ho : observed φ m Y < step m / (1+2*M)^8)
    (hw : ∃ x, ‖x‖ ≤ M ∧ Tested X e r b R x) : Y.Good θ := by
  have hM : 0 ≤ M := by obtain ⟨x, hx, _⟩ := hw; exact (norm_nonneg x).trans hx
  have hpow : 1 ≤ (1+2*M)^8 := one_le_pow₀ (by linarith)
  have hstep (z : E4) (hz : ‖z‖ ≤ M) (hu : ∃ x, dist x z ≤ 1 ∧ Tested X e r b R x) :
      Tested X e r b R z := by
    have hb : ‖d • z‖ ≤ 2*M := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hd2 hz (norm_nonneg _) (by norm_num)
    have hc' : LocalCopy (X.translate (-z)) (Y.translate (-(d • z))) d (m+1) := by
      intro f hf hzero
      apply shift_copy hc z f hf
      intro x hx
      exact hzero x (by linarith)
    have ho' : observed φ m (Y.translate (-(d • z))) < step m := by
      refine (observed_shift φ m hp hy _).trans_lt ?_
      rw [norm_neg]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (add_le_add_right hb 1) 8) (observed_nonneg φ m Y)) ?_
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity)).mp ho
    obtain ⟨x, hx, htest⟩ := hu
    have hm : ∃ y, ‖y‖ ≤ 1 ∧ Tested (X.translate (-z)) e r b R y :=
      ⟨x + -z, by rwa [← sub_eq_add_neg, ← dist_eq_norm],
        (Tested.translate_iff ..).mpr htest⟩
    have ht := (hd _ _ d (hp.translate _) (hy.translate _) hδ hc' ho' hm).2
    apply (Tested.translate_iff X (-z) _ _ _ _ z).mp
    rwa [add_neg_cancel]
  have ht := walk_to_zero hw hstep
  have hc' : LocalCopy X Y d (m+1) :=
    fun f hf hzero => hc f hf fun x hx => hzero x (by linarith)
  have ho' : observed φ m Y < step m :=
    ho.trans_le (div_le_self (step_pos m).le hpow)
  exact (hd X Y d hp hy hδ hc' ho' ⟨0, by simp, ht⟩).1

/-- A single length bound works for the two alternatives of Theorem 5. -/
theorem translated_admissible {X : Config} {e r b R S : ℝ} (h : Admissible X e r b R S)
    (hr : 0 < r) (hR : 0 < R) (hs : 1 ≤ S) (u : E4) :
    ∃ x, ‖x‖ ≤ (8 * radius r R + 1) * S ∧ Tested (X.translate u) e r b R x := by
  obtain ⟨x, hx, ht⟩ := tested_admissible h hr hR hs (-u)
  exact ⟨x+u, by simpa only [dist_eq_norm, sub_neg_eq_add] using hx,
    (Tested.translate_iff ..).mpr ht⟩

end BallRigidity
