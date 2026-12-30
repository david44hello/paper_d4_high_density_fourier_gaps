-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Weights
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Weights from measurable vector colorings

Truncate the assignment to a ball. Its autocorrelation is a matrix coefficient
of translations on the real Hilbert space of square-integrable functions.
On an edge the resulting weight is one quarter of the relative volume lost
by intersecting the ball with its translate.
-/

@[expose] public section
noncomputable section

namespace Annular
open MeasureTheory Filter Metric
open scoped InnerProductSpace Topology ENNReal

namespace BallCorrelation

/-- The base points for which both endpoints of the shift lie in the ball. -/
def common (r : ℝ) (x : V) : Set V :=
  closedBall 0 r ∩ (fun y => x + y) ⁻¹' closedBall 0 r

theorem measurableSet_common (r : ℝ) (x : V) : MeasurableSet (common r x) :=
  measurableSet_closedBall.inter (measurableSet_closedBall.preimage (measurable_const.add
    measurable_id))

theorem volume_common_lt_top (r : ℝ) (x : V) : volume (common r x) < ∞ :=
  (measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top

/-- Volume used to normalize the autocorrelation. -/
def mass (r : ℝ) : ℝ := volume.real (closedBall (0 : V) r)

theorem mass_pos {r : ℝ} (hr : 0 < r) : 0 < mass r :=
  ENNReal.toReal_pos (measure_closedBall_pos volume (0 : V) hr).ne'
    measure_closedBall_lt_top.ne

theorem volume_common_le (r : ℝ) (x : V) : volume.real (common r x) ≤ mass r :=
  measureReal_mono Set.inter_subset_left measure_closedBall_lt_top.ne

theorem mass_sub_le_volume_common (r : ℝ) (x : V) :
    mass (r - ‖x‖) ≤ volume.real (common r x) := by
  refine measureReal_mono ?_ (volume_common_lt_top r x).ne
  intro y hy
  simp only [common, Set.mem_inter_iff, Set.mem_preimage, mem_closedBall, dist_zero_right] at *
  constructor
  · exact hy.trans (sub_le_self _ (norm_nonneg _))
  · exact (norm_add_le _ _).trans (by linarith)

theorem mass_ratio {r : ℝ} (hr : 0 < r) (x : V) (hx : ‖x‖ ≤ r) :
    mass (r - ‖x‖) / mass r = (1 - ‖x‖ / r) ^ Module.finrank ℝ V := by
  have hunit : volume.real (closedBall (0 : V) 1) ≠ 0 := (mass_pos zero_lt_one).ne'
  unfold mass
  rw [Measure.addHaar_real_closedBall' volume _ (sub_nonneg.mpr hx),
    Measure.addHaar_real_closedBall' volume _ hr.le, mul_div_mul_right _ _ hunit,
    ← div_pow, sub_div, div_self hr.ne']

/-- A fixed translation loses a vanishing fraction of the volume. -/
theorem proportion_tendsto_one (x : V) :
    Tendsto (fun r : ℝ => volume.real (common r x) / mass r) atTop (𝓝 1) := by
  have hlim : Tendsto (fun r : ℝ => (1 - ‖x‖ / r) ^ Module.finrank ℝ V) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun r : ℝ => ‖x‖ / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (hdiv.const_sub 1).pow (Module.finrank ℝ V)
  refine hlim.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop ‖x‖] with r hr
    have hr' := (norm_nonneg _).trans_lt hr
    rw [← mass_ratio hr' x hr.le]
    exact div_le_div_of_nonneg_right (mass_sub_le_volume_common r x) (mass_pos hr').le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (div_le_one (mass_pos hr)).mpr (volume_common_le r x)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unnormalized autocorrelation, integrated over the common part of the balls. -/
def correlation (u : V → H) (r : ℝ) (x : V) : ℝ :=
  ∫ y in common r x, ⟪u (x + y), u y⟫_ℝ

theorem correlation_eq_integral (u : V → H) (r : ℝ) (x : V) :
    correlation u r x =
      ∫ y, ⟪(closedBall 0 r).indicator u (x + y), (closedBall 0 r).indicator u y⟫_ℝ := by
  rw [correlation, ← integral_indicator (measurableSet_common r x)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases h : y ∈ common r x
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show x + y ∈ closedBall 0 r from h.2),
      Set.indicator_of_mem h.1]
  rw [Set.indicator_of_notMem h]
  by_cases hy : y ∈ closedBall (0 : V) r
  · have hxy : x + y ∉ closedBall 0 r := fun hxy => h ⟨hy, hxy⟩
    rw [Set.indicator_of_notMem hxy, inner_zero_left]
  · rw [Set.indicator_of_notMem hy, inner_zero_right]

variable {u : V → H}

/-- The translates of the truncated assignment vary continuously in L². Their
inner products recover the autocorrelation at differences of the parameters. -/
theorem exists_translates (hu : AEStronglyMeasurable u volume) (hn : ∀ y, ‖u y‖ = 1) (r : ℝ) :
    ∃ F : V → Lp H 2 (volume : Measure V), Continuous F ∧
      ∀ p q, correlation u r (p - q) = ⟪F p, F q⟫_ℝ := by
  let f := (closedBall (0 : V) r).indicator u
  have hf : MemLp f 2 volume := by
    apply (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr
    let : IsFiniteMeasure (volume.restrict (closedBall (0 : V) r)) :=
      isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
    exact MemLp.of_bound hu.restrict 1 (Eventually.of_forall fun y => (hn y).le)
  let shift (p : V) : C(V, V) := ⟨fun y => p + y, continuous_const.add continuous_id⟩
  have hshift : Continuous shift :=
    ContinuousMap.continuous_of_continuous_uncurry shift continuous_add
  have hpres (p : V) : MeasurePreserving (shift p) volume volume :=
    measurePreserving_add_left volume p
  let F (p : V) := Lp.compMeasurePreserving (shift p) (hpres p) (hf.toLp f)
  have hF (p : V) : ⇑(F p) =ᵐ[volume] fun y => f (p + y) :=
    (hf.comp_measurePreserving (hpres p)).coeFn_toLp
  refine ⟨F, continuous_const.compMeasurePreservingLp hshift hpres (by norm_num), ?_⟩
  intro p q
  rw [correlation_eq_integral, L2.inner_def,
    ← integral_add_left_eq_self (fun y => ⟪f (p - q + y), f y⟫_ℝ) q]
  apply integral_congr_ae
  filter_upwards [hF p, hF q] with y hp hq
  rw [hp, hq, ← add_assoc, sub_add_cancel]

theorem correlation_zero (hn : ∀ y, ‖u y‖ = 1) (r : ℝ) : correlation u r 0 = mass r := by
  have hcommon : common r 0 = closedBall 0 r := by
    ext y
    simp only [common, Set.mem_inter_iff, Set.mem_preimage, zero_add, and_self]
  simp [correlation, hcommon, hn, mass]

theorem correlation_bounds (hu : AEStronglyMeasurable u volume) (hn : ∀ y, ‖u y‖ = 1)
    (hl : ∀ y z, -(1 / 3 : ℝ) ≤ ⟪u y, u z⟫_ℝ) (r : ℝ) (x : V) :
    -(1 / 3 : ℝ) * mass r ≤ correlation u r x ∧ correlation u r x ≤ mass r := by
  have hb (y : V) : ‖⟪u (x + y), u y⟫_ℝ‖ ≤ 1 := by
    simpa [hn] using (norm_inner_le_norm (𝕜 := ℝ) (u (x + y)) (u y))
  have hfin := volume_common_lt_top r x
  have hi : IntegrableOn (fun y => ⟪u (x + y), u y⟫_ℝ) (common r x) volume := by
    apply IntegrableOn.of_bound hfin _ 1 (Eventually.of_forall hb)
    exact ((hu.comp_measurePreserving (measurePreserving_add_left volume x)).inner hu).restrict
  have hlo := setIntegral_mono_on (integrableOn_const hfin.ne) hi (measurableSet_common r x)
    (fun y _ => hl (x + y) y)
  have hhi := setIntegral_mono_on hi (integrableOn_const hfin.ne) (measurableSet_common r x)
    (fun y _ => (le_abs_self _).trans (hb y))
  rw [setIntegral_const, smul_eq_mul] at hlo hhi
  unfold correlation
  constructor <;> linarith [volume_common_le r x]

/-- The normalized autocorrelation rescaled to the interval from zero to one. -/
def weight (u : V → H) (r : ℝ) (x : V) : ℝ :=
  (1 + 3 * (correlation u r x / mass r)) / 4

theorem kernel_weight (u : V → H) (r : ℝ) (x : V) :
    kernel (weight u r) x = correlation u r x / mass r := by
  unfold kernel weight
  ring

/-- Admissibility at every positive radius follows from the Gram matrices
of the translated functions and the pointwise inner product bounds. -/
theorem admissible (hu : AEStronglyMeasurable u volume) (hn : ∀ y, ‖u y‖ = 1)
    (hl : ∀ y z, -(1 / 3 : ℝ) ≤ ⟪u y, u z⟫_ℝ) {r : ℝ} (hr : 0 < r) :
    Admissible (weight u r) := by
  obtain ⟨F, hF, hsub⟩ := exists_translates hu hn r
  have hzero (x : V) : correlation u r x = ⟪F x, F 0⟫_ℝ := by
    simpa using hsub x 0
  have hm := mass_pos hr
  constructor
  · have hc : Continuous (correlation u r) := by
      rw [show correlation u r = _ from funext hzero]
      exact hF.inner continuous_const
    unfold weight
    fun_prop
  · rw [weight, correlation_zero hn, div_self hm.ne']
    norm_num
  · intro x
    have hneg : correlation u r (-x) = ⟪F 0, F x⟫_ℝ := by simpa using hsub 0 x
    rw [weight, weight, hneg, hzero, real_inner_comm]
  · intro x
    obtain ⟨hlow, hhigh⟩ := correlation_bounds hu hn hl r x
    have h₁ := (le_div_iff₀ hm).mpr hlow
    have h₂ := (div_le_one hm).mpr hhigh
    unfold weight
    constructor <;> linarith
  · intro ι _ p
    have heq : (Matrix.of fun i j => kernel (weight u r) (p i - p j)) =
        (mass r)⁻¹ • Matrix.gram ℝ (F ∘ p) := by
      ext i j
      simp only [Matrix.of_apply, kernel_weight, hsub, Matrix.smul_apply, Matrix.gram_apply,
        Function.comp_apply, smul_eq_mul, div_eq_inv_mul]
    rw [heq]
    exact (Matrix.posSemidef_gram ℝ _).smul (inv_nonneg.mpr hm.le)

variable {A : Set V}

/-- On a prescribed shift the integrand is constant throughout the overlap. -/
theorem weight_of_mem (he : ∀ y z, Edge A y z → ⟪u y, u z⟫_ℝ = -(1 / 3 : ℝ))
    {x : V} (hx : x ∈ A) (r : ℝ) :
    weight u r x = (1 - volume.real (common r x) / mass r) / 4 := by
  have hinner (y : V) : ⟪u (x + y), u y⟫_ℝ = -(1 / 3 : ℝ) :=
    he (x + y) y (Or.inl (by simpa using hx))
  unfold weight correlation
  simp_rw [hinner]
  rw [setIntegral_const, smul_eq_mul]
  ring

theorem tendsto_weight_of_mem (he : ∀ y z, Edge A y z → ⟪u y, u z⟫_ℝ = -(1 / 3 : ℝ))
    {x : V} (hx : x ∈ A) : Tendsto (fun r : ℝ => weight u r x) atTop (𝓝 0) := by
  simp_rw [weight_of_mem he hx]
  simpa using ((proportion_tendsto_one x).const_sub 1).div_const 4

end BallCorrelation

/-- A Lebesgue-measurable assignment of unit vectors as in the measurable coloring hypothesis
yields a sequence of admissible weights converging pointwise to zero on the shifts. -/
theorem vectors_vanishing {A : Set V} (h : Vectors A) : Vanishing A := by
  obtain ⟨H, hH, hinner, hcomplete, hsep, u, hu, hn, hl, he⟩ := h
  refine ⟨fun n => BallCorrelation.weight u ((n : ℝ) + 1),
    fun n => BallCorrelation.admissible hu hn hl (by positivity), ?_⟩
  intro x hx
  exact (BallCorrelation.tendsto_weight_of_mem he hx).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

end Annular
