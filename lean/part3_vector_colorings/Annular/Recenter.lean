-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Counting
public import Annular.Decay
public import Annular.PairBound

/-!
# Selecting translated windows of small pair cost

We center windows at sites far enough inside a large ball. Each ordered pair
can contribute only at centers close to its first endpoint. Translation
boundedness controls this multiplicity for each fixed window radius.
-/

@[expose] public section
noncomputable section

namespace Annular
open FourierGaps Filter MeasureTheory FourierTransform
open scoped Classical Topology ENNReal SchwartzMap

/-- Cost in an open ball, counting ordered pairs of distinct labels.
Coincident positions of distinct labels contribute the value at zero. -/
def localCost (g : Profiles) (X : Config) (k : ℝ) : ℝ :=
  ∑ i ∈ X.window k, ∑ j ∈ (X.window k).erase i, g.dual (‖X.pos i - X.pos j‖ ^ 2)

variable {g : Profiles} {X : Config} {σ : Measure V} {r : ℕ → ℝ}

theorem localCost_nonneg (hg : Magic g) (X : Config) (k : ℝ) :
    0 ≤ localCost g X k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg.dual_sign _ (sq_nonneg _)

/-- Each specified ordered pair in a window is controlled by its total cost. -/
theorem pair_cost_le_localCost (hg : Magic g) {k : ℝ} {i j : X.Site}
    (hi : i ∈ X.window k) (hj : j ∈ X.window k) (hij : i ≠ j) :
    g.dual (‖X.pos i - X.pos j‖ ^ 2) ≤ localCost g X k := by
  unfold localCost
  refine le_trans ?_ (Finset.single_le_sum
    (fun _ _ => Finset.sum_nonneg fun _ _ => hg.dual_sign _ (sq_nonneg _)) hi)
  exact Finset.single_le_sum (f := fun a => g.dual (‖X.pos i - X.pos a‖ ^ 2))
    (fun _ _ => hg.dual_sign _ (sq_nonneg _))
    (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)

/-- A radial Schwartz test in eight dimensions gives a rapidly decreasing
test on four-space by evaluating it along a fixed ray at the same radius. -/
theorem rapid_dual (hg : Magic g) : Rapid (fun x : V => g.dual (‖x‖ ^ 2)) := by
  obtain ⟨f, _, hf⟩ := hg.schwartz
  let e : W := EuclideanSpace.single 0 (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let p : V → W := fun x => ‖x‖ • e
  have hp (x : V) : ‖p x‖ = ‖x‖ := by
    rw [show p x = ‖x‖ • e from rfl, norm_smul, he, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
  have hfp (x : V) : (𝓕 f) (p x) = (g.dual (‖x‖ ^ 2) : ℂ) := by rw [hf, hp]
  constructor
  · have hc : Continuous p := continuous_norm.smul continuous_const
    have hc' : Continuous fun x => ((𝓕 f) (p x)).re :=
      Complex.continuous_re.comp ((𝓕 f).continuous.comp hc)
    simpa only [hfp, Complex.ofReal_re] using hc'
  · have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (8, 0)) le_rfl le_rfl (𝓕 f)
    simp only [norm_iteratedFDeriv_zero] at h
    have h' (x : V) := h (p x)
    simp only [hp, hfp, Complex.norm_real] at h'
    exact ⟨_, h'⟩

/-- Integrate a real test on the finite pair measure by summing over labels. -/
private theorem integral_framePairs (X : Config) (R : ℝ) (f : V → ℝ) :
    (∫ x, f x ∂framePairs X R) = ((X.window R).card : ℝ)⁻¹ *
      ∑ i ∈ X.window R, ∑ j ∈ X.window R, f (X.pos j - X.pos i) := by
  have hi (i j : X.Site) : Integrable f (Measure.dirac (X.pos j - X.pos i)) :=
    integrable_dirac eNorm_lt_top
  rw [framePairs, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, integral_finsetSum_measure (fun i _ =>
      integrable_finsetSum_measure.mpr (fun j _ => hi i j))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure (fun j _ => hi i j)]
  simp only [integral_dirac]

/-- On a nonempty frame, removing the self-pair at each label subtracts
exactly one from the integral per site. -/
theorem penalty_framePairs (hg : Magic g) {R : ℝ} (hne : (X.window R).Nonempty) :
    penalty g (framePairs X R) = localCost g X R / (X.window R).card := by
  have hrow (i : X.Site) (hi : i ∈ X.window R) :
      (∑ j ∈ X.window R, g.dual (‖X.pos i - X.pos j‖ ^ 2)) =
        1 + ∑ j ∈ (X.window R).erase i, g.dual (‖X.pos i - X.pos j‖ ^ 2) := by
    rw [← Finset.add_sum_erase _ _ hi]
    simp [hg.norm.2]
  have hpos : 0 < ((X.window R).card : ℝ) := by exact_mod_cast hne.card_pos
  rw [penalty, integral_framePairs, Finset.sum_comm, Finset.sum_congr rfl hrow,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_add,
    inv_mul_cancel₀ hpos.ne', add_sub_cancel_left, localCost, div_eq_inv_mul]

/-- The full off-diagonal cost per site converges along the given frames. -/
theorem tendsto_localCost_div_card (hg : Magic g) (hb : X.TranslationBounded)
    (hd : X.HalfDensity) (hσ : PhysicalBound σ) (hr : Tendsto r atTop atTop)
    (hv : VagueLimit (fun n => framePairs X (r n)) σ) :
    Tendsto (fun n => localCost g X (r n) / (X.window (r n)).card) atTop
      (𝓝 (penalty g σ)) := by
  let := hσ.isLocallyFiniteMeasure
  obtain ⟨C, hC⟩ := framePairs_ball_le_of_translationBounded hb
  have ht := hv.tendsto_integral_rapid (C := C) (fun n => hC (r n)) (rapid_dual hg)
  refine (ht.sub_const 1).congr' ?_
  filter_upwards [((hd.count_ratio 0).comp hr).eventually (lt_mem_nhds zero_lt_one)] with n hn
  apply penalty_framePairs hg
  by_contra h
  simp [Finset.not_nonempty_iff_eq_empty.mp h] at hn

/-- A finite covering by unit balls gives a bound uniform in the translate
for every fixed radius. -/
theorem exists_translated_window_bound (hb : X.TranslationBounded) (k : ℝ) :
    ∃ N : ℕ, ∀ t : V, ((X.translate t).window k).card ≤ N := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : V) k).elim_finite_subcover
    (fun y : V => Metric.ball y 1) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self zero_lt_one⟩)
  refine ⟨s.card * B, fun t => ?_⟩
  let U (y : V) : Finset X.Site := (X.translate (t - y)).window 1
  refine le_trans (Finset.card_le_card ?_) (s.card_biUnion_le_card_mul U B
    (fun y _ => hB (t - y)))
  intro i hi
  have hx : X.pos i + t ∈ Metric.closedBall (0 : V) k := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Config.mem_window.mp hi).le
  obtain ⟨y, hy, hi'⟩ := Set.mem_iUnion₂.mp (hs hx)
  refine Finset.mem_biUnion.mpr ⟨y, hy, ?_⟩
  apply (Config.mem_window (X := X.translate (t - y)) (i := i) (r := 1)).mpr
  change ‖X.pos i + (t - y)‖ < 1
  rwa [Metric.mem_ball, dist_eq_norm_sub, add_sub_assoc] at hi'

private def siteWindow (X : Config) (c : X.Site) (k : ℝ) : Finset X.Site :=
  (X.translate (-X.pos c)).window k

private theorem mem_siteWindow {c i : X.Site} {k : ℝ} :
    i ∈ siteWindow X c k ↔ ‖X.pos i - X.pos c‖ < k := by
  rw [sub_eq_add_neg]
  exact Config.mem_window (X := X.translate (-X.pos c)) (i := i) (r := k)

/-- Shrinking the ball of centers by the window radius keeps both endpoints
in the original frame. -/
private theorem siteWindow_subset {R k : ℝ} {c : X.Site} (hc : c ∈ X.window (R - k)) :
    siteWindow X c k ⊆ X.window R := by
  intro i hi
  rw [Config.mem_window]
  have hi' := mem_siteWindow.mp hi
  have hc' := Config.mem_window.mp hc
  calc
    ‖X.pos i‖ = ‖X.pos i - X.pos c + X.pos c‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < R := by linarith

/-- Summing over the eligible centers charges each row of the large frame
at most once per site within distance `k` of the first label of that row. -/
theorem sum_localCost_le (hg : Magic g) (R k : ℝ) {N : ℕ}
    (hN : ∀ t : V, ((X.translate t).window k).card ≤ N) :
    (∑ c ∈ X.window (R - k), localCost g (X.translate (-X.pos c)) k) ≤
      N * localCost g X R := by
  let row (i : X.Site) :=
    ∑ j ∈ (X.window R).erase i, g.dual (‖X.pos i - X.pos j‖ ^ 2)
  have hrow (i : X.Site) : 0 ≤ row i :=
    Finset.sum_nonneg fun _ _ => hg.dual_sign _ (sq_nonneg _)
  have hcenter (c : X.Site) (hc : c ∈ X.window (R - k)) :
      localCost g (X.translate (-X.pos c)) k ≤
        ∑ i ∈ X.window R, if i ∈ siteWindow X c k then row i else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_of_subset (siteWindow_subset hc)]
    change (∑ i ∈ siteWindow X c k, ∑ j ∈ (siteWindow X c k).erase i,
      g.dual (‖X.pos i + -X.pos c - (X.pos j + -X.pos c)‖ ^ 2)) ≤ _
    simp only [add_sub_add_right_eq_sub]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i
      (siteWindow_subset hc)) (fun _ _ _ => hg.dual_sign _ (sq_nonneg _))
  refine (Finset.sum_le_sum hcenter).trans ?_
  rw [Finset.sum_comm, localCost, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (hrow i)
  have hsub : ((X.window (R - k)).filter fun c => i ∈ siteWindow X c k) ⊆
      siteWindow X i k := by
    intro c hc
    rw [mem_siteWindow, norm_sub_rev]
    exact mem_siteWindow.mp (Finset.mem_filter.mp hc).2
  exact (Finset.card_le_card hsub).trans (hN (-X.pos i))

/-- If the full cost per site tends to zero, then for each fixed radius
every sufficiently large frame has an interior site with arbitrarily small
window cost. The fraction of sites eligible as centers tends to one. -/
theorem eventually_exists_site_localCost_lt (hg : Magic g) (hb : X.TranslationBounded)
    (hd : X.HalfDensity) (hr : Tendsto r atTop atTop)
    (ht : Tendsto (fun n => localCost g X (r n) / (X.window (r n)).card) atTop (𝓝 0))
    (k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ c ∈ X.window (r n - k), localCost g (X.translate (-X.pos c)) k < ε := by
  obtain ⟨N, hN⟩ := exists_translated_window_bound hb k
  have hratio : Tendsto (fun n => ((X.window (r n - k)).card : ℝ) / (X.window (r n)).card)
      atTop (𝓝 1) := (hd.count_ratio k).comp hr
  have hlt := (ht.const_mul (N : ℝ)).eventually_lt (hratio.mul_const ε) (by simpa using hε)
  filter_upwards [hlt] with n hn
  by_contra! h
  have hle : ((X.window (r n - k)).card : ℝ) * ε ≤ N * localCost g X (r n) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum h).trans (sum_localCost_le hg (r n) k hN)
  apply hn.not_ge
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

/-- Along a zero-penalty pair limit, one can translate the configuration
so the costs in windows of growing integer radii tend to zero. -/
theorem exists_translate_tendsto_localCost (hg : Magic g) (hb : X.TranslationBounded)
    (hd : X.HalfDensity) (hσ : PhysicalBound σ) (hz : penalty g σ = 0)
    (hr : Tendsto r atTop atTop) (hv : VagueLimit (fun n => framePairs X (r n)) σ) :
    ∃ t : ℕ → V, Tendsto (fun k => localCost g (X.translate (t k)) k) atTop (𝓝 0) := by
  have ht := tendsto_localCost_div_card hg hb hd hσ hr hv
  rw [hz] at ht
  have hex (k : ℕ) : ∃ t : V, localCost g (X.translate t) k < 1 / ((k : ℝ) + 1) := by
    obtain ⟨_, c, _, hc⟩ := (eventually_exists_site_localCost_lt hg hb hd hr ht k
      (show 0 < 1 / ((k : ℝ) + 1) by positivity)).exists
    exact ⟨-X.pos c, hc⟩
  choose t ht' using hex
  exact ⟨t, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => localCost_nonneg hg _ _)
    (fun k => (ht' k).le)⟩

end Annular
