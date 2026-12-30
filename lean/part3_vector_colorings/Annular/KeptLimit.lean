-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Plan
public import Annular.DecayBound
public import Annular.FiniteFourier

/-!
# Compactly supported tests after cutting and dilation

Compare the retained sum first with the full window tested at the same dilation,
then with the original window. The first error counts only short cut pairs.
The second uses the original pair mass on a fixed ball containing both supports.
-/

@[expose] public section
noncomputable section
namespace Annular.Grid

open FourierGaps MeasureTheory Filter Metric
open scoped Classical Topology ENNReal

/-- Once the cutoff covers the dilated test, each lost pair costs at most
the uniform bound on the test. The normalization counts ordered pairs. -/
private theorem dist_kept_integral_le (X : Config) (r : ℝ) (R L s : ℕ) (d : ℝ)
    (f : V → ℝ) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (hoff : ∀ x : V, (R : ℝ) ≤ ‖x‖ → f (d • x) = 0) :
    dist (kept X r L s d f) (∫ x, f (d • x) ∂framePairs X r) ≤ M * loss X r R L s := by
  rw [dist_eq_norm, FiniteFourier.integral_framePairs, smul_eq_mul, kept, loss,
    ← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ((X.window r).card : ℝ)⁻¹),
    mul_left_comm M]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases he : label L s (X.pos j) = label L s (X.pos i)
  · simp [he]
  by_cases hr : ‖X.pos j - X.pos i‖ < R
  · simpa [he, hr] using hM (d • (X.pos j - X.pos i))
  · simp [he, hr, hoff _ (not_lt.mp hr)]

/-- A uniform error on a ball is weighted by its pair mass, provided both
tests vanish off the ball. -/
private theorem dist_integrals_le (X : Config) (r : ℝ) (f g : V → ℝ) {B e : ℝ}
    (hnear : ∀ x : V, ‖x‖ < B → dist (f x) (g x) ≤ e)
    (hfar : ∀ x : V, B ≤ ‖x‖ → f x = 0 ∧ g x = 0) :
    dist (∫ x, f x ∂framePairs X r) (∫ x, g x ∂framePairs X r) ≤
      (framePairs X r).real (ball 0 B) * e := by
  have hf := FiniteFourier.integrable_framePairs X r f
  have hg := FiniteFourier.integrable_framePairs X r g
  rw [dist_eq_norm, ← integral_sub hf hg, ← smul_eq_mul, ← integral_indicator_const e
    measurableSet_ball]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hf.sub hg).norm
    (FiniteFourier.integrable_framePairs X r _) fun x => ?_)
  by_cases hx : ‖x‖ < B
  · simpa [mem_ball, hx, dist_eq_norm] using hnear x hx
  · obtain ⟨hfx, hgx⟩ := hfar x (not_lt.mp hx)
    simp [mem_ball, hx, hfx, hgx]

variable {X : Config} {σ : Measure V}

/-- Cutting short pairs at vanishing cost and dilating by factors tending to
one preserves the vague limit of the original window pair measures. -/
theorem kept_limit [IsLocallyFiniteMeasure σ] (H : Plan X σ) (f : V → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun j => kept X (H.r j) (H.L j) (H.s j) (H.d j) f) atTop
      (𝓝 (∫ x, f x ∂σ)) := by
  obtain ⟨B, hB, hoff⟩ := hc.exists_pos_le_norm
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf
  have hdil_off (j : ℕ) (x : V) (hx : 2 * B ≤ ‖x‖) : f (H.d j • x) = 0 := by
    apply hoff
    rw [norm_smul, Real.norm_of_nonneg (by linarith [H.lower j] : 0 ≤ H.d j)]
    exact (show B ≤ 1 / 2 * ‖x‖ by linarith).trans
      (mul_le_mul_of_nonneg_right (H.lower j) (norm_nonneg x))
  obtain ⟨C, hC⟩ := H.bounded
  let A := ENNReal.ofReal C * ENNReal.ofReal ((2 * B + 1) ^ 4)
  have hmass (j : ℕ) : (framePairs X (H.r j)).real (ball 0 (2 * B)) ≤ A.toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (measure_ball_le_of_unitBall (hC j) 0 (by positivity))
  have hcut : Tendsto (fun j => (H.R j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr H.cutoff
  have hlost := H.lost.const_mul M
  rw [mul_zero] at hlost
  have hdil : Tendsto (fun j => ‖H.d j - 1‖ * (2 * B)) atTop (𝓝 0) := by
    simpa using (H.dil.sub_const 1).norm.mul_const (2 * B)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by positivity
  obtain ⟨e, hepos, heA⟩ := exists_pos_mul_lt he A.toReal
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hf) e hepos
  filter_upwards [hcut.eventually (eventually_ge_atTop (2 * B)),
    hlost.eventually (gt_mem_nhds he), hdil.eventually (gt_mem_nhds hδ),
    Metric.tendsto_nhds.mp (H.vague f hf hc) (ε / 3) he] with j hj hlj hdj hvj
  refine (dist_triangle4 _ (∫ x, f (H.d j • x) ∂framePairs X (H.r j))
    (∫ x, f x ∂framePairs X (H.r j)) _).trans_lt ?_
  have h₁ := (dist_kept_integral_le X (H.r j) (H.R j) (H.L j) (H.s j) (H.d j) f hM
    (fun x hx => hdil_off j x (hj.trans hx))).trans_lt hlj
  have h₂ : dist (∫ x, f (H.d j • x) ∂framePairs X (H.r j))
      (∫ x, f x ∂framePairs X (H.r j)) < ε / 3 := by
    refine (dist_integrals_le X (H.r j) (fun x => f (H.d j • x)) f ?_ ?_).trans_lt
      ((mul_le_mul_of_nonneg_right (hmass j) hepos.le).trans_lt heA)
    · intro x hx
      apply le_of_lt
      apply hu
      rw [dist_eq_norm, show H.d j • x - x = (H.d j - 1) • x by rw [sub_smul, one_smul],
        norm_smul]
      exact (mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)).trans_lt hdj
    · exact fun x hx => ⟨hdil_off j x hx, hoff x (by linarith)⟩
  exact (add_lt_add (add_lt_add h₁ h₂) hvj).trans_eq (by ring)

end Annular.Grid
