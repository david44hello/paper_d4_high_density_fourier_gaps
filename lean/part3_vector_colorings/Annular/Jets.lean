-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.JetsSeries
public import Annular.Tangency
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The slope and quadratic remainder of the reciprocal profile

Differentiate first in the horizontal radius. Only the unit vectors contribute,
each with twice the squared-length slope at two. Composing with the square root
cancels that factor of two. Local Lipschitz continuity of the derivative gives
a two-sided quadratic remainder for the normalized profile.
-/

@[expose] public section
noncomputable section
namespace Annular
open Real Filter
open scoped Topology ContDiff

variable {g : Profiles}

/-- In the radius variable every longer vector gives a global maximum at one:
its argument stays above two, and at one it lies on a vanishing shell. -/
lemma deriv_other_long (hg : Magic g) (hz : VanishesOnShells g)
    {v : other} (hv : ‖(v : V)‖ ^ 2 ≠ 1) :
    deriv (fun r : ℝ => g.direct (r ^ 2 + ‖(v : V)‖ ^ 2)) 1 = 0 := by
  have hs : Shell (1 ^ 2 + ‖(v : V)‖ ^ 2) := by
    obtain ⟨k, hk⟩ := other_odd v
    exact ⟨k + 1, Nat.succ_pos _, by push_cast; linarith⟩
  apply IsLocalMax.deriv_eq_zero
  refine Eventually.of_forall fun r => ?_
  change g.direct (r ^ 2 + ‖(v : V)‖ ^ 2) ≤ g.direct (1 ^ 2 + ‖(v : V)‖ ^ 2)
  rw [(hz _ hs).1]
  exact hg.direct_sign _ (by linarith [sq_nonneg r, other_sq_ge_three hv])

/-- The chain rule in the radius variable at a shortest vector. -/
lemma deriv_other_unit (hd : HasDerivAt g.direct (-(1 / 120 : ℝ)) 2)
    {v : other} (hv : ‖(v : V)‖ ^ 2 = 1) :
    deriv (fun r : ℝ => g.direct (r ^ 2 + ‖(v : V)‖ ^ 2)) 1 = -(1 / 60 : ℝ) := by
  have h : HasDerivAt g.direct (-(1 / 120 : ℝ)) (1 ^ 2 + ‖(v : V)‖ ^ 2) := by
    rwa [hv, show (1 : ℝ) ^ 2 + 1 = 2 by norm_num]
  have hc := h.comp 1 ((hasDerivAt_pow 2 (1 : ℝ)).add_const (‖(v : V)‖ ^ 2))
  norm_num [Function.comp_def] at hc
  exact hc.deriv

/-- Twenty-four equal derivatives, with the factor one third from the lift. -/
theorem hasDerivAt_J_sq_one (hg : Magic g) (hz : VanishesOnShells g)
    (hd : HasDerivAt g.direct (-(1 / 120 : ℝ)) 2) :
    HasDerivAt (fun r : ℝ => J g (r ^ 2)) (-(2 / 15 : ℝ)) 1 := by
  obtain ⟨s, hc, hs⟩ := exists_other_unit_shell
  have h := hasDerivAt_J_sq hg 1
  rw [tsum_eq_sum (s := s) (fun v hv => deriv_other_long hg hz (mt (hs v).mpr hv)),
    Finset.sum_congr rfl (fun v hv => deriv_other_unit hd ((hs v).mp hv)),
    Finset.sum_const, hc] at h
  norm_num at h
  exact h

/-- Derivative in squared horizontal length, as in the definition of `J`. -/
theorem hasDerivAt_J_one (hg : Magic g) (hz : VanishesOnShells g)
    (hd : HasDerivAt g.direct (-(1 / 120 : ℝ)) 2) :
    HasDerivAt (J g) (-1 / 15) 1 := by
  rw [neg_div]
  have h : HasDerivAt (fun r : ℝ => J g (r ^ 2)) (-(2 / 15 : ℝ)) (√1) := by
    rw [sqrt_one]
    exact hasDerivAt_J_sq_one hg hz hd
  have hc := h.comp 1 (Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0))
  norm_num at hc
  apply hc.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
  simp [sq_sqrt ht.le]

private lemma quadratic_remainder {f : ℝ → ℝ} {a d : ℝ} (hf : ContDiffAt ℝ 2 f a)
    (hd : HasDerivAt f d a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ t, |t - a| ≤ δ →
      |f t - f a - (t - a) * d| ≤ B * (t - a) ^ 2 := by
  obtain ⟨K, U, hU, hK⟩ :=
    (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hdiff : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun _ hx => hx.differentiableAt (by norm_num)
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hU hdiff)
  refine ⟨K, δ, K.coe_nonneg, hδ, fun t ht => ?_⟩
  have hinc : Metric.closedBall a ‖t - a‖ ⊆ Metric.closedBall a δ :=
    Metric.closedBall_subset_closedBall (by rwa [Real.norm_eq_abs])
  have ha : a ∈ Metric.closedBall a ‖t - a‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have ht' : t ∈ Metric.closedBall a ‖t - a‖ := by rw [Metric.mem_closedBall, dist_eq_norm]
  have hb (x) (hx : x ∈ Metric.closedBall a ‖t - a‖) :
      ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ (K : ℝ) * ‖t - a‖ := by
    rw [← dist_eq_norm]
    exact (hK.dist_le_mul x (hsub (hinc hx)).1 a (hsub (hinc ha)).1).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) K.coe_nonneg)
  have h := (convex_closedBall a ‖t - a‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx => (hsub (hinc hx)).2) hb ha ht'
  rw [hd.hasFDerivAt.fderiv, mul_assoc, ← sq, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- The two-sided Taylor estimate for the normalized reciprocal profile. -/
theorem J_taylor (hg : Magic g) (hz : VanishesOnShells g)
    (hd : HasDerivAt g.direct (-(1 / 120 : ℝ)) 2) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ t, |t - 1| ≤ δ →
      |15 * J g t + (t - 1)| ≤ B * (t - 1) ^ 2 := by
  have hf : ContDiffAt ℝ 2 (fun t => 15 * J g t) 1 :=
    contDiffAt_const.mul ((contDiffAt_J hg (by norm_num : (0 : ℝ) < 1)).of_le (by simp))
  have h : HasDerivAt (fun t => 15 * J g t) (-1) 1 := by
    convert (hasDerivAt_J_one hg hz hd).const_mul 15 using 1
    norm_num
  simpa only [J_one hz, mul_zero, sub_zero, mul_neg_one, sub_neg_eq_add] using
    quadratic_remainder hf h

/-- The upper estimate used in the comparison with the corrected Gaussian. -/
theorem exists_tangent (hg : Magic g) (hz : VanishesOnShells g)
    (hd : HasDerivAt g.direct (-(1 / 120 : ℝ)) 2) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ Tangent g B δ := by
  obtain ⟨B, δ, hB, hδ, ht⟩ := J_taylor hg hz hd
  refine ⟨B, δ, hB, hδ, fun t h => ?_⟩
  linarith only [(abs_le.mp (ht t h)).2]

end Annular
