-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.JetsLattice
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral

/-!
# Differentiating the reciprocal series in the horizontal radius

For fixed vertical length, the radial profile is the restriction of a Schwartz
function to a line at that distance from the origin. All horizontal derivatives
therefore have summable bounds independent of the horizontal radius.
-/

@[expose] public section
noncomputable section
namespace Annular
open Real Filter
open scoped SchwartzMap Topology ContDiff InnerProductSpace

private lemma line_deriv (f : 𝓢(W, ℝ)) (x e : W) (n : ℕ) :
    iteratedDeriv n (fun r : ℝ => f (x + r • e)) =
      fun r => iteratedFDeriv ℝ n f (x + r • e) (fun _ => e) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext r
    apply ContDiffAt.deriv_fderiv_add_smul
    exact (f.contDiffAt ⊤).of_le (by simp)

variable {g : Profiles}

private lemma radial_terms (hg : Magic g) :
    (∀ v : other, ContDiff ℝ ∞ (fun r : ℝ => g.direct (r ^ 2 + ‖(v : V)‖ ^ 2))) ∧
    ∃ u : ℕ → other → ℝ, (∀ n, Summable (u n)) ∧
      ∀ (n : ℕ) (v : other) (r : ℝ),
        ‖iteratedFDeriv ℝ n (fun s : ℝ => g.direct (s ^ 2 + ‖(v : V)‖ ^ 2)) r‖ ≤ u n v := by
  obtain ⟨f, hf, _⟩ := hg.schwartz
  let F : 𝓢(W, ℝ) := SchwartzMap.postcompCLM Complex.reCLM f
  have hF (x : W) : F x = g.direct (‖x‖ ^ 2) := by
    simp [F, SchwartzMap.postcompCLM_apply, hf]
  let x (v : other) : W := EuclideanSpace.single 0 ‖(v : V)‖
  let e : W := EuclideanSpace.single 1 1
  have he : ‖e‖ = 1 := by simp [e]
  have hsq (v : other) (r : ℝ) : ‖x v + r • e‖ ^ 2 = r ^ 2 + ‖(v : V)‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, he]
    simp [x, e, EuclideanSpace.inner_single_left, add_comm]
  have hline (v : other) : (fun r : ℝ => g.direct (r ^ 2 + ‖(v : V)‖ ^ 2)) =
      (fun r : ℝ => F (x v + r • e)) := by
    funext r
    rw [hF, hsq]
  constructor
  · intro v
    rw [hline]
    exact (F.smooth ⊤).comp (f := fun r : ℝ => x v + r • e) (by fun_prop)
  refine ⟨fun n v => SchwartzMap.seminorm ℝ 6 n F * ‖(v : V)‖⁻¹ ^ 6,
    fun n => (summable_other_inv_pow 6 (by decide)).mul_left _, fun n v r => ?_⟩
  rw [hline, norm_iteratedFDeriv_eq_norm_iteratedDeriv, line_deriv]
  have hv : 0 < ‖(v : V)‖ := norm_pos_iff.mpr fun hv => v.property.2 (hv ▸
    D4GaussianOptimality.zero_mem_D4)
  have hle : ‖(v : V)‖ ≤ ‖x v + r • e‖ := by
    nlinarith [hsq v r, norm_nonneg (x v + r • e), sq_nonneg r]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n F (x v + r • e)‖ := by
      simpa only [he, Finset.prod_const_one, mul_one] using
        (iteratedFDeriv ℝ n F (x v + r • e)).le_opNorm (fun _ => e)
    _ ≤ SchwartzMap.seminorm ℝ 6 n F * ‖(v : V)‖⁻¹ ^ 6 := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le hle 6)
        (norm_nonneg _)).trans (SchwartzMap.le_seminorm ℝ 6 n F _)

/-- The defining sum for the nontrivial classes converges absolutely at every
nonnegative squared horizontal length. -/
theorem summable_J (hg : Magic g) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun v : other => g.direct (t + ‖(v : V)‖ ^ 2) := by
  obtain ⟨_, u, hu, hb⟩ := radial_terms hg
  refine (hu 0).of_norm_bounded fun v => ?_
  simpa only [norm_iteratedFDeriv_zero, sq_sqrt ht] using hb 0 v (√t)

/-- Smoothness in the unsquared horizontal radius, including at zero. -/
theorem contDiff_J_sq (hg : Magic g) : ContDiff ℝ ∞ (fun r : ℝ => J g (r ^ 2)) := by
  obtain ⟨hd, u, hu, hb⟩ := radial_terms hg
  exact (contDiff_tsum (f := fun (v : other) (r : ℝ) => g.direct (r ^ 2 + ‖(v : V)‖ ^ 2))
    (v := u) hd (fun n _ => hu n) (fun n v r _ => hb n v r)).div_const 3

/-- Termwise differentiation with respect to the unsquared horizontal radius. -/
theorem hasDerivAt_J_sq (hg : Magic g) (r : ℝ) :
    HasDerivAt (fun s : ℝ => J g (s ^ 2))
      ((∑' v : other, deriv (fun s : ℝ => g.direct (s ^ 2 + ‖(v : V)‖ ^ 2)) r) / 3) r := by
  obtain ⟨hd, u, hu, hb⟩ := radial_terms hg
  refine (hasDerivAt_tsum (g := fun (v : other) (s : ℝ) => g.direct (s ^ 2 + ‖(v : V)‖ ^ 2))
    (g' := fun v => deriv (fun s : ℝ => g.direct (s ^ 2 + ‖(v : V)‖ ^ 2))) (hu 1)
    (fun v s => ((hd v).differentiable (by simp) s).hasDerivAt) ?_
    (y₀ := r) (summable_J hg (sq_nonneg r)) r).div_const 3
  intro v s
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] using hb 1 v s

/-- Away from the origin one may pass back to squared length using the square root. -/
theorem contDiffAt_J (hg : Magic g) {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ∞ (J g) t := by
  have hs : ContDiffAt ℝ ∞ (fun t : ℝ => √t) t := contDiffAt_id.sqrt ht.ne'
  apply ((contDiff_J_sq hg).contDiffAt.comp t hs).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  simp [sq_sqrt hs.le]

end Annular
