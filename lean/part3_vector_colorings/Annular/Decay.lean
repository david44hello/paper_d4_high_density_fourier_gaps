-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.DecayTail

/-!
# Vague limits on rapidly decreasing tests

Open sets inherit upper bounds through compactly supported minorants. Continuous
cutoffs then extend convergence on compactly supported tests to tests with
uniformly small tails. Both real and complex scalar fields are covered.
-/

@[expose] public section
noncomputable section
namespace Annular

open MeasureTheory Metric Filter Set
open scoped ENNReal Topology SchwartzMap

variable {μ : ℕ → Measure V} {σ : Measure V} [IsLocallyFiniteMeasure σ] {C : ℝ}

/-- The open-set inequality for the compactly supported real tests of `VagueLimit`. -/
theorem VagueLimit.measure_open_le_liminf (h : VagueLimit μ σ) {U : Set V} (hU : IsOpen U) :
    σ U ≤ liminf (fun n => μ n U) atTop := by
  rw [hU.measure_eq_iSup_isCompact σ]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨f, hf, hz, hs, hr⟩ := exists_continuous_one_zero_of_isCompact hK
    hU.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKU)
  have hi : Integrable f σ := f.continuous.integrable_of_hasCompactSupport hs
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h f f.continuous hs)
  refine (hi.measure_le_integral (Eventually.of_forall fun x => (hr x).1)
    (fun x hx => (hf hx).ge)).trans ?_
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun _ =>
    integral_le_measure (fun x _ => (hr x).2) (fun _ hx => (hz hx).le))

/-- It suffices for the mass bound on an open set to hold eventually. -/
theorem VagueLimit.measure_open_le (h : VagueLimit μ σ) {U : Set V} (hU : IsOpen U)
    {b : ℝ≥0∞} (hb : ∀ᶠ n in atTop, μ n U ≤ b) : σ U ≤ b := by
  refine (h.measure_open_le_liminf hU).trans ?_
  exact (liminf_le_liminf hb).trans_eq (tendsto_const_nhds (x := b)).liminf_eq

/-- A common unit-ball bound passes to the limit with its original constant. -/
theorem VagueLimit.unitBall_le (h : VagueLimit μ σ)
    (hμ : ∀ n y, μ n (ball y 1) ≤ ENNReal.ofReal C) (y : V) :
    σ (ball y 1) ≤ ENNReal.ofReal C :=
  h.measure_open_le isOpen_ball (Eventually.of_forall fun n => hμ n y)

theorem VagueLimit.physicalBound (h : VagueLimit μ σ)
    (hμ : ∀ n y, μ n (ball y 1) ≤ ENNReal.ofReal C) : PhysicalBound σ :=
  ⟨C, h.unitBall_le hμ⟩

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Real and imaginary parts suffice to test vague convergence on compact supports. -/
theorem VagueLimit.tendsto_integral_compact [∀ n, IsLocallyFiniteMeasure (μ n)]
    (h : VagueLimit μ σ) {f : V → 𝕜} (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂σ)) := by
  have hr := h (RCLike.re ∘ f) (RCLike.continuous_re.comp hf)
    (hs.comp_left (map_zero _))
  have hi := h (RCLike.im ∘ f) (RCLike.continuous_im.comp hf)
    (hs.comp_left (map_zero _))
  have hc := RCLike.continuous_ofReal (K := 𝕜)
  have ht := (hc.continuousAt.tendsto.comp hr).add
    ((hc.continuousAt.tendsto.comp hi).mul_const RCLike.I)
  rw [← integral_re_add_im (hf.integrable_of_hasCompactSupport (μ := σ) hs)]
  exact ht.congr' (Eventually.of_forall fun n =>
    integral_re_add_im (hf.integrable_of_hasCompactSupport (μ := μ n) hs))

section Cutoff

omit [IsLocallyFiniteMeasure σ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V → E}

/-- Cutting off a test by any function in the unit interval equal to one
on the ball costs at most the integral of its norm outside that ball. -/
theorem dist_integral_cutoff_le_tail (hf : Integrable f σ) {χ : V → ℝ}
    (hc : Continuous χ) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    {R : ℝ} (hone : ∀ x ∈ ball (0 : V) R, χ x = 1) :
    dist (∫ x, f x ∂σ) (∫ x, χ x • f x ∂σ) ≤ ∫ x in (ball (0 : V) R)ᶜ, ‖f x‖ ∂σ := by
  have hg : Integrable (fun x => χ x • f x) σ :=
    hf.bdd_smul 1 hc.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hχ x).1]
      exact (hχ x).2)
  rw [dist_eq_norm, ← integral_sub hf hg, ← integral_indicator measurableSet_ball.compl]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hf.sub hg).norm
    (hf.norm.indicator measurableSet_ball.compl) fun x => ?_)
  by_cases hx : x ∈ ball (0 : V) R
  · simp [hx, hone x hx]
  · rw [indicator_of_mem (mem_compl hx),
      show f x - χ x • f x = (1 - χ x) • f x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr (hχ x).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχ x).1)

omit [NormedSpace ℝ E] in
/-- Integrability alone suffices for the tail at a fixed measure. -/
theorem tendsto_integral_norm_tail (hf : Integrable f σ) :
    Tendsto (fun R : ℝ => ∫ x in (ball (0 : V) R)ᶜ, ‖f x‖ ∂σ) atTop (𝓝 0) := by
  have hs : (⋂ R : ℝ, (ball (0 : V) R)ᶜ) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    exact (mem_iInter.mp hx (dist x 0 + 1)) (mem_ball.mpr (by linarith))
  have ht := tendsto_setIntegral_of_antitone
    (s := fun R : ℝ => (ball (0 : V) R)ᶜ) (fun _ => measurableSet_ball.compl)
    (fun _ _ h => compl_subset_compl.mpr (ball_subset_ball h)) ⟨0, hf.norm.integrableOn⟩
  simpa only [hs, setIntegral_empty] using ht

end Cutoff

/-- Vague convergence extends to an integrable continuous test if the approximating
measures have uniformly small tails for its norm. -/
theorem VagueLimit.tendsto_integral_of_uniform_tail [∀ n, IsLocallyFiniteMeasure (μ n)]
    (h : VagueLimit μ σ) {f : V → 𝕜} (hf : Continuous f)
    (hi : ∀ n, Integrable f (μ n)) (hs : Integrable f σ)
    (ht : TendstoUniformly (fun (R : ℝ) n => ∫ x in (ball (0 : V) R)ᶜ, ‖f x‖ ∂μ n)
      (fun _ => 0) atTop) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂σ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by positivity
  obtain ⟨R, hμ, hσ⟩ := ((Metric.tendstoUniformly_iff.mp ht (ε / 3) he).and
    ((tendsto_integral_norm_tail hs).eventually (gt_mem_nhds he))).exists
  obtain ⟨χ, hone, _, hχ, hr⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : V) R) isClosed_empty (disjoint_empty _)
  have hon : ∀ x ∈ ball (0 : V) R, χ x = 1 := fun _ hx => hone (ball_subset_closedBall hx)
  let g : V → 𝕜 := fun x => χ x • f x
  have hg : Continuous g := χ.continuous.smul hf
  have hgc : HasCompactSupport g := hχ.smul_right
  have hlim := h.tendsto_integral_compact hg hgc
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 3) he] with n hn
  refine (dist_triangle4_right _ _ (∫ x, g x ∂μ n) (∫ x, g x ∂σ)).trans_lt ?_
  have h₁ : dist (∫ x, f x ∂μ n) (∫ x, g x ∂μ n) < ε / 3 := by
    refine (dist_integral_cutoff_le_tail (hi n) χ.continuous hr hon).trans_lt ?_
    have hn' := hμ n
    rw [dist_zero_left, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hn'
    exact hn'
  have h₂ : dist (∫ x, f x ∂σ) (∫ x, g x ∂σ) < ε / 3 :=
    (dist_integral_cutoff_le_tail hs χ.continuous hr hon).trans_lt hσ
  linarith

/-- Convergence for order-eight decay with a common unit-ball bound. -/
theorem VagueLimit.tendsto_integral_rapid (h : VagueLimit μ σ)
    (hμ : ∀ n y, μ n (ball y 1) ≤ ENNReal.ofReal C) {f : V → 𝕜} (hf : Rapid f) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂σ)) := by
  have hbound (n : ℕ) : PhysicalBound (μ n) := ⟨C, hμ n⟩
  let _ : ∀ n, IsLocallyFiniteMeasure (μ n) := fun n => (hbound n).isLocallyFiniteMeasure
  exact h.tendsto_integral_of_uniform_tail hf.1 (fun n => hf.integrable (hbound n))
    (hf.integrable (h.physicalBound hμ)) (hf.tendstoUniformly_tail hμ)

/-- Vague convergence under a uniform local bound implies convergence on Schwartz tests. -/
theorem VagueLimit.tendsto_integral_schwartz (h : VagueLimit μ σ)
    (hμ : ∀ n y, μ n (ball y 1) ≤ ENNReal.ofReal C) (f : 𝓢(V, 𝕜)) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂σ)) :=
  h.tendsto_integral_rapid hμ (rapid_schwartz f)

/-- Polynomial unit-ball bounds suffice if the test has the corresponding
extra powers of decay. The limit inherits the same bound at each center. -/
theorem VagueLimit.tendsto_integral_of_polynomial (h : VagueLimit μ σ) {k : ℕ}
    (hμ : ∀ n y, μ n (ball y 1) ≤ ENNReal.ofReal (C * (1 + ‖y‖) ^ k))
    {f : V → 𝕜} (hf : Continuous f) {A : ℝ}
    (hA : ∀ x, (1 + ‖x‖) ^ (8 + k) * ‖f x‖ ≤ A) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂σ)) := by
  let _ : ∀ n, IsLocallyFiniteMeasure (μ n) := fun n =>
    isLocallyFiniteMeasure_of_unitBall_le (b := fun y => C * (1 + ‖y‖) ^ k) (hμ n)
  have hσ (y : V) : σ (ball y 1) ≤ ENNReal.ofReal (C * (1 + ‖y‖) ^ k) :=
    h.measure_open_le isOpen_ball (Eventually.of_forall fun n => hμ n y)
  obtain ⟨_, _, hb⟩ := uniform_tail_bound_of_polynomial 𝕜 C A k
  refine h.tendsto_integral_of_uniform_tail hf
    (fun n => (hb (μ n) (hμ n) f hf.aestronglyMeasurable hA).1)
    (hb σ hσ f hf.aestronglyMeasurable hA).1 ?_
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [uniform_tail_of_polynomial 𝕜 C A k hε] with R hR n
  rw [dist_zero_left, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hR (μ n) (hμ n) f hf.aestronglyMeasurable hA

/-- Schwartz convergence also holds at the polynomial growth stage of detection. -/
theorem VagueLimit.tendsto_integral_schwartz_of_polynomial (h : VagueLimit μ σ) {k : ℕ}
    (hμ : ∀ n y, μ n (ball y 1) ≤ ENNReal.ofReal (C * (1 + ‖y‖) ^ k)) (f : 𝓢(V, 𝕜)) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂σ)) := by
  obtain ⟨_, hA⟩ := schwartz_pow_mul_norm_le f (8 + k)
  exact h.tendsto_integral_of_polynomial hμ f.continuous hA

end Annular
