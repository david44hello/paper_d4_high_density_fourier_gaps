-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Smooth

/-!
# Uniform Schwartz estimates for the far Gaussian multiplier

For `t ≥ 3 / 2` and `T ≥ 1`, we have `T * (1 - t) ≤ -T / 4 - t / 8`.
The first term gives uniform bounds on the powers of `T` times `exp (-T / 4)`.
The second gives a fixed Gaussian after composition with the squared norm,
which controls the polynomial factors from the higher chain rule.
-/

@[expose] public section
noncomputable section
namespace Annular

open Real Filter
open scoped ContDiff Topology SchwartzMap

namespace Cutoffs

variable {g : Profiles} {r : ℝ} (u : Cutoffs g r)

/-- Differentiating in squared length contributes one factor of the parameter. -/
private lemma norm_exp_derivative (i : ℕ) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    ‖iteratedFDeriv ℝ i (fun s : ℝ => exp (T * (1 - s))) t‖ =
      T ^ i * exp (T * (1 - t)) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_comp_const_sub i (fun s : ℝ => exp (T * s)) 1,
    iteratedDeriv_exp_const_mul]
  simp [norm_mul, Real.norm_eq_abs, abs_of_nonneg hT, abs_of_pos (exp_pos _)]

/-- The gap from the unit sphere leaves exponential decay in both variables. -/
private lemma exp_derivative_bound (i : ℕ) {T t : ℝ} (hT : 1 ≤ T) (ht : 3 / 2 ≤ t) :
    ‖iteratedFDeriv ℝ i (fun s : ℝ => exp (T * (1 - s))) t‖ ≤
      (4 ^ i * (i.factorial : ℝ)) * exp (-(1 / 8) * t) := by
  have hT' : 0 ≤ T := zero_le_one.trans hT
  have hp : (T / 4) ^ i ≤ exp (T / 4) * (i.factorial : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos i))).mp
      (Real.pow_div_factorial_le_exp (T / 4) (by positivity) i)
  rw [norm_exp_derivative i hT']
  calc
    _ = 4 ^ i * (T / 4) ^ i * exp (T * (1 - t)) := by rw [← mul_pow]; ring
    _ ≤ 4 ^ i * (exp (T / 4) * (i.factorial : ℝ)) * exp (T * (1 - t)) := by
      gcongr
    _ = (4 ^ i * (i.factorial : ℝ)) * exp (T / 4 + T * (1 - t)) := by
      rw [exp_add]; ring
    _ ≤ _ := by
      gcongr
      nlinarith [mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr ht)]

/-- Beyond the transition interval the cutoff is locally constant. -/
private lemma far_derivative_bound (hs : SmoothCuts u) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 3 / 2 ≤ t → ‖iteratedFDeriv ℝ i u.far t‖ ≤ C := by
  have hc : Continuous (iteratedFDeriv ℝ i u.far) :=
    hs.tail.continuous_iteratedFDeriv (mod_cast le_top)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (3 : ℝ) / 2) (b := 7 / 4)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 1 C, zero_le_one.trans (le_max_left _ _), fun t ht => ?_⟩
  rcases le_or_gt t (7 / 4) with h | h
  · exact (hC t ⟨ht, h⟩).trans (le_max_right _ _)
  have he : u.far =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds h] with s hs'
    exact u.far_one s hs'.le
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
  apply le_trans _ (le_max_left 1 C)
  cases i with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ i => simp [iteratedFDeriv_succ_const]

private def farProfile (T t : ℝ) : ℝ := u.far t * exp (T * (1 - t))

private lemma farProfile_smooth (hs : SmoothCuts u) (T : ℝ) :
    ContDiff ℝ ∞ (u.farProfile T) := by
  exact hs.tail.mul (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => exp (T * (1 - t))))

/-- All orders of the profile have the same exponential rate, uniformly in the parameter. -/
private lemma farProfile_decay (hs : SmoothCuts u) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ t : ℝ,
      ‖iteratedFDeriv ℝ n (u.farProfile T) t‖ ≤ C * exp (-(1 / 8) * t) := by
  choose B hB hbound using u.far_derivative_bound hs
  let C := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * B i * (4 ^ (n - i) * ((n - i).factorial : ℝ))
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => by have := hB i; positivity)
  refine ⟨C, hC, fun T hT t => ?_⟩
  rcases lt_or_ge t (3 / 2) with ht | ht
  · have he : u.farProfile T =ᶠ[𝓝 t] 0 := by
      filter_upwards [gt_mem_nhds ht] with s hs'
      simp [farProfile, u.far_zero s hs'.le]
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg hC (exp_nonneg _)
  have he : ContDiff ℝ ∞ (fun s : ℝ => exp (T * (1 - s))) := by fun_prop
  refine (norm_iteratedFDeriv_mul_le hs.tail he t (n := n) (mod_cast le_top)).trans ?_
  unfold C
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc ((n.choose i : ℝ) * B i)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hbound i t ht) (by positivity))
    (exp_derivative_bound (n - i) hT ht) (norm_nonneg _) (mul_nonneg (by positivity) (hB i))

/-- A fixed Gaussian absorbs any remaining polynomial weight. -/
private lemma gaussian_weight_bound (k : ℕ) :
    ∃ A : ℝ, ∀ x : V, (1 + ‖x‖) ^ k * exp (-(1 / 8) * ‖x‖ ^ 2) ≤ A := by
  let f := D4GaussianOptimality.gaussianSchwartzReal (1 / 8) (by norm_num)
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl f
  simp only [norm_iteratedFDeriv_zero] at h
  have he (x : V) : ‖f x‖ = exp (-(1 / 8) * ‖x‖ ^ 2) :=
    (Real.norm_eq_abs _).trans (abs_of_pos (exp_pos _))
  simp only [he] at h
  exact ⟨_, h⟩

/-- The derivatives of the squared norm have polynomial growth in the radius,
so the composed profile retains rapid decay uniformly in the parameter. -/
private lemma far_radial_decay (hs : SmoothCuts u) (k n : ℕ) :
    ∃ A : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ x : V, (1 + ‖x‖) ^ k *
      ‖iteratedFDeriv ℝ n (fun y : V => u.farProfile T (‖y‖ ^ 2)) x‖ ≤ A := by
  have hq := Function.hasTemperateGrowth_norm_sq V
  obtain ⟨d, D, hD, hq_bound⟩ := hq.norm_iteratedFDeriv_le_uniform n
  choose B hB hb using u.farProfile_decay hs
  let C := ∑ i ∈ Finset.range (n + 1), B i
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => hB i)
  obtain ⟨A, hA⟩ := gaussian_weight_bound (k + d * n)
  refine ⟨(n.factorial : ℝ) * C * (1 + D) ^ n * A, fun T hT x => ?_⟩
  have houter (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i (u.farProfile T) (‖x‖ ^ 2)‖ ≤ C * exp (-(1 / 8) * ‖x‖ ^ 2) := by
    refine (hb i T hT _).trans (mul_le_mul_of_nonneg_right ?_ (exp_nonneg _))
    exact Finset.single_le_sum (f := B) (fun j _ => hB j) (Finset.mem_range_succ_iff.mpr hi)
  have hinner (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i (fun y : V => ‖y‖ ^ 2) x‖ ≤ ((1 + D) * (1 + ‖x‖) ^ d) ^ i := by
    refine (hq_bound i hin x).trans ?_
    calc
      _ ≤ (1 + D) * (1 + ‖x‖) ^ d := by gcongr; linarith
      _ ≤ _ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le
        (by linarith) (one_le_pow₀ (by simp))) (by omega)
  have hcomp := norm_iteratedFDeriv_comp_le (u.farProfile_smooth hs T) hq.1
    (n := n) (mod_cast le_top) x houter hinner
  calc
    _ ≤ (1 + ‖x‖) ^ k * ((n.factorial : ℝ) * (C * exp (-(1 / 8) * ‖x‖ ^ 2)) *
        ((1 + D) * (1 + ‖x‖) ^ d) ^ n) :=
      mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ = (n.factorial : ℝ) * C * (1 + D) ^ n *
        ((1 + ‖x‖) ^ (k + d * n) * exp (-(1 / 8) * ‖x‖ ^ 2)) := by
      rw [mul_pow, pow_add, pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hA x) (by positivity)

private def farReal (hs : SmoothCuts u) (T : ℝ) (hT : 1 ≤ T) : 𝓢(V, ℝ) where
  toFun x := u.farProfile T (‖x‖ ^ 2)
  smooth' := (u.farProfile_smooth hs T).comp (Function.hasTemperateGrowth_norm_sq V).1
  decay' k n := by
    obtain ⟨A, hA⟩ := u.far_radial_decay hs k n
    refine ⟨A, fun x => le_trans ?_ (hA T hT x)⟩
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k) (norm_nonneg _)

/-- The far term of the reciprocal correction is a uniformly bounded family
in Schwartz space for parameters at least one. We extend it by zero below one. -/
theorem exists_far_schwartz (hs : SmoothCuts u) :
    ∃ f : ℝ → 𝓢(V, ℂ), SchwartzBound f ∧ ∀ T : ℝ, 1 ≤ T → ∀ x : V,
      f T x = ((u.far (‖x‖ ^ 2) * exp (T * (1 - ‖x‖ ^ 2)) : ℝ) : ℂ) := by
  let f (T : ℝ) : 𝓢(V, ℂ) := if hT : 1 ≤ T then
    SchwartzMap.postcompCLM Complex.ofRealCLM (u.farReal hs T hT) else 0
  refine ⟨f, ?_, ?_⟩
  · intro k n
    obtain ⟨A, hA⟩ := u.far_radial_decay hs k n
    refine ⟨A, fun T hT x => ?_⟩
    simp only [f, dite_eq_left hT]
    change (1 + ‖x‖) ^ k *
      ‖iteratedFDeriv ℝ n (Complex.ofRealLI ∘ ⇑(u.farReal hs T hT)) x‖ ≤ A
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      ((u.farReal hs T hT).contDiffAt ⊤) (mod_cast le_top)]
    exact hA T hT x
  · intro T hT x
    simp only [f, dite_eq_left hT]
    rfl

end Cutoffs
end Annular
