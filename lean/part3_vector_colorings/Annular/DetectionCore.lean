-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Probes
public import Annular.Exact

/-!
# Compactness for the local detection estimate
Version 1.00. We use one spatially averaged observation for count control.
All other observations can be taken at a single point.
-/

@[expose] public section
noncomputable section
namespace Annular
open MeasureTheory Filter Real FourierGaps FourierTransform
open scoped Classical Topology ENNReal SchwartzMap

def GrowthFour (Y : Config) (C : ℝ) : Prop :=
  ∀ t : V, (((Y.translate t).window 1).card : ℝ) ≤ C * (1 + ‖t‖)^4

def DeterminesFour (p : ℕ → Probe) : Prop :=
  ∀ Y : Config, (∃ C, GrowthFour Y C) → (∀ i, (p i).observation Y = 0) → Y.UnitGap

def Instrument (p : Probe) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Y : Config, Y.TranslationBounded →
    (1 + (Y.population : ℝ)^2 ≤ C * (1 + p.average Y)) ∧
    (p.average Y ≤ 1 → GrowthFour Y C)

def diagnostic (g : Profiles) (q : Probe) (p : ℕ → Probe) (n : ℕ) (Y : Config) : ℝ :=
  q.average Y + Observed p n Y + localCost g Y n

lemma Probe.mean_nonnegative (q : Probe) (Y : Config) : 0 ≤ q.average Y :=
  integral_nonneg fun _ => by positivity

lemma observed_nonneg (p : ℕ → Probe) (n : ℕ) (Y : Config) : 0 ≤ Observed p n Y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma diagnostic_nonneg {g : Profiles} (hg : Magic g) (q : Probe) (p : ℕ → Probe) (n : ℕ)
    (Y : Config) : 0 ≤ diagnostic g q p n Y :=
  add_nonneg (add_nonneg (q.mean_nonnegative Y) (observed_nonneg p n Y)) (localCost_nonneg hg Y n)

lemma GrowthFour.bound {Y : Config} {C : ℝ} (h : GrowthFour Y C) (y : V) :
    translatedOccurrences Y 0 (Metric.ball y 1) ≤ ENNReal.ofReal (C * (1 + ‖y‖)^4) := by
  rw [translatedOccurrences_ball, zero_sub, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by simpa using h (-y))

lemma integral_counting (Y : Config) {E : Type} [RCLike E] (f : V → E) :
    (∫ x, f x ∂translatedOccurrences Y 0) = ∑' i : Y.Site, f (Y.pos i) := by
  let := Y.countable
  simpa only [translatedOccurrences, one_smul, ENNReal.toReal_one, add_zero] using
    integral_sum_dirac (x := fun i : Y.Site => Y.pos i) (f := f)
      (c := fun _ => 1) (fun _ => ENNReal.one_ne_top)

theorem observation_tendsto {Y : ℕ → Config} {Z : Config} {C : ℝ}
    (hy : ∀ n, GrowthFour (Y n) C) (hz : GrowthFour Z C)
    (hv : Config.Vague Y Z) (p : Probe) :
    Tendsto (fun j => p.observation (Y j)) atTop (𝓝 (p.observation Z)) := by
  let := isLocallyFiniteMeasure_of_unitBall_le hz.bound
  have hm : VagueLimit (fun n => translatedOccurrences (Y n) 0) (translatedOccurrences Z 0) := by
    intro f hf hc
    simp_rw [integral_counting]
    exact hv f hf hc
  have ht := hm.tendsto_integral_schwartz_of_polynomial (fun j => (hy j).bound) (𝓕 p.test)
  simp_rw [integral_counting] at ht
  simpa only [Probe.observation, Probe.value, add_zero] using
    ((ht.sub_const ((1 / 2 : ℂ) * p.test 0)).norm.pow 2)

/-- Local cost approaching zero and vanishing observations exclude a
non-checkerboard vague limit, even when the approximating counts are not uniform in space. -/
theorem good_eventually {g : Profiles} (hg : Magic g) (hG : HermiteFour)
    {θ : ℝ} (hθ : 0 < θ) {p : ℕ → Probe} (hp : DeterminesFour p) (q : Probe)
    {Y : ℕ → Config} {C : ℝ} (hy : ∀ n, GrowthFour (Y n) C)
    (hlim : Tendsto (fun n => diagnostic g q p n (Y n)) atTop (𝓝 0)) :
    ∃ n, (Y n).Good θ := by
  have hunit (t : V) : ∃ N : ℕ, ∀ j, (((Y j).translate t).window 1).card ≤ N := by
    obtain ⟨N, hN⟩ := exists_nat_gt (C * (1 + ‖t‖)^4)
    refine ⟨N, fun j => ?_⟩
    exact_mod_cast (hy j t).trans hN.le
  obtain ⟨n, Z, hn, hv, hm⟩ := exists_configLimit_subseq Y (uniform_window_bound_of_unit Y hunit)
  have hz : GrowthFour Z C := by
    intro t
    obtain ⟨j, hj⟩ := (hm.eventually_card_le t 1).exists
    exact (Nat.cast_le.mpr hj).trans (hy (n j) t)
  have hu : Z.UnitGap := by
    apply hp Z ⟨C, hz⟩
    intro i
    have hi := observation_tendsto (fun j => hy (n j)) hz hv (p i)
    refine le_antisymm (le_of_tendsto_of_tendsto hi (hlim.comp hn.tendsto_atTop) ?_)
      (sq_nonneg _)
    filter_upwards [hn.tendsto_atTop.eventually (eventually_ge_atTop i)] with j hj
    have hle : (p i).observation (Y (n j)) ≤ Observed p (n j) (Y (n j)) :=
      Finset.single_le_sum (f := fun k => (p k).observation (Y (n j)))
        (fun k _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact hle.trans ((le_add_of_nonneg_left (q.mean_nonnegative _)).trans
      (le_add_of_nonneg_right (localCost_nonneg hg _ _)))
  have ht : Tendsto (fun j => localCost g (Y (n j)) (n j)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlim.comp hn.tendsto_atTop) (fun j => localCost_nonneg hg _ _) ?_
    exact fun j => le_add_of_nonneg_left (add_nonneg (q.mean_nonnegative _) (observed_nonneg p _ _))
  have hE := even_of_cost hg hm (tendsto_natCast_atTop_atTop.comp hn.tendsto_atTop) ht
  obtain ⟨j, hj⟩ := (good_of_rigid_limit hv (hE.rigid_of_unitGap hG hu) hθ).exists
  exact ⟨n j, hj⟩

theorem detection_local {g : Profiles} (hg : Magic g) (hG : HermiteFour)
    {θ : ℝ} (hθ : 0 < θ) {p : ℕ → Probe} (hp : DeterminesFour p) {q : Probe}
    (hq : Instrument q) :
    ∃ (n : ℕ) (D : ℝ), 0 < D ∧ ∀ Y : Config, Y.TranslationBounded →
      Y.defect θ ≤ D * diagnostic g q p n Y := by
  obtain ⟨C, hc, hc'⟩ := hq
  have claim : ∃ n : ℕ, ∀ Y : Config, Y.TranslationBounded →
      diagnostic g q p n Y < 1 / ((n : ℝ) + 1) → Y.Good θ := by
    by_contra! h
    choose Y hb hsmall hbad using h
    have hy (n : ℕ) : GrowthFour (Y n) C := by
      refine (hc' _ (hb n)).2 ?_
      calc
        _ ≤ diagnostic g q p n (Y n) :=
            (le_add_of_nonneg_right (observed_nonneg p _ _)).trans
              (le_add_of_nonneg_right (localCost_nonneg hg _ _))
        _ ≤ 1 / ((n : ℝ) + 1) := (hsmall n).le
        _ ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
    have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => diagnostic_nonneg hg q p n (Y n)) (fun n => (hsmall n).le)
    obtain ⟨n, hn⟩ := good_eventually hg hG hθ hp q hy ht
    exact hbad n hn
  obtain ⟨n, hn⟩ := claim
  refine ⟨n, C * ((n : ℝ) + 2), by positivity, fun Y hb => ?_⟩
  unfold Config.defect
  split
  · exact mul_nonneg (by positivity) (diagnostic_nonneg hg q p n Y)
  · next he =>
      have hi := le_of_not_gt (fun h => he (hn Y hb h))
      rw [div_le_iff₀ (by positivity)] at hi
      have hq' : q.average Y ≤ diagnostic g q p n Y :=
        (le_add_of_nonneg_right (observed_nonneg p _ _)).trans
          (le_add_of_nonneg_right (localCost_nonneg hg _ _))
      rw [mul_assoc]
      exact (hc' Y hb).1.trans (mul_le_mul_of_nonneg_left (by linarith only [hi, hq']) hc.le)

end Annular
