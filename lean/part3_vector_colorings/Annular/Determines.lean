-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Probes
public import Annular.GapDensityBounds
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Countable determination of the unit gap

Record the value of each test at zero, its Fourier transform in the compact-open
topology, and a bound for the transform with twelve powers of decay. The last
coordinate supplies a common summable majorant near each probe, even when
unit-ball counts grow with the fourth power of the distance.
-/

@[expose] public section
noncomputable section

namespace Annular

open FourierGaps FourierTransform MeasureTheory Filter TopologicalSpace
open scoped SchwartzMap Topology ENNReal

/-- The inverse power is summed over occurrences, retaining multiplicities. -/
private theorem summable_of_polynomial_counts (Y : Config) {C : ℝ}
    (hC : ∀ t : V, (((Y.translate t).window 1).card : ℝ) ≤ C * (1 + ‖t‖) ^ 4) :
    Summable (fun i : Y.Site => ((1 + ‖Y.pos i‖) ^ 12)⁻¹) := by
  obtain ⟨_, _, hb⟩ := uniform_integral_inv_pow_of_polynomial C 4 8 (by norm_num)
  have hi := (hb (translatedOccurrences Y 0) (by
    intro y
    rw [translatedOccurrences_ball, zero_sub, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by simpa using hC (-y)))).1
  unfold translatedOccurrences at hi
  simpa only [integral_dirac, add_zero] using (hasSum_integral_measure hi).summable

/-- One sequence tests the gap at the origin for every configuration with
fourth-degree growth of the unit-ball counts. -/
theorem exists_determining_probes_of_polynomial_growth :
    ∃ p : ℕ → Probe, ∀ Y : Config,
      (∃ C : ℝ, ∀ t : V, (((Y.translate t).window 1).card : ℝ) ≤ C * (1 + ‖t‖) ^ 4) →
      (∀ i, (p i).observation Y = 0) → Y.UnitGap := by
  choose B hB using fun q : Probe => schwartz_pow_mul_norm_le (𝓕 q.test) 12
  have bound (q : Probe) (x : V) :
      ‖(𝓕 q.test) x‖ ≤ B q * ((1 + ‖x‖) ^ 12)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    exact hB q x
  let data : Probe → ℂ × C(V, ℂ) × ℝ := fun q =>
    (q.test 0, ⟨fun x => (𝓕 q.test) x, (𝓕 q.test).continuous⟩, B q)
  let : TopologicalSpace Probe := TopologicalSpace.induced data inferInstance
  have : SecondCountableTopology Probe := secondCountableTopology_induced _ _ data
  have : Nonempty Probe := ⟨⟨0, .zero, by simp [tsupport]⟩⟩
  have hc : Continuous data := continuous_induced_dom
  have hzero : Continuous (fun q : Probe => q.test 0) := hc.fst
  have heval (x : V) : Continuous (fun q : Probe => (𝓕 q.test) x) :=
    hc.snd.fst.eval_const x
  have hdecay : Continuous B := hc.snd.snd
  obtain ⟨p, hp⟩ := exists_dense_seq Probe
  refine ⟨p, ?_⟩
  rintro Y ⟨C, hC⟩ hz
  have hw := summable_of_polynomial_counts Y hC
  let F (q : Probe) (i : Y.Site) := (𝓕 q.test) (Y.pos i)
  have hs (q : Probe) : Summable (F q) :=
    (hw.mul_left (B q)).of_norm_bounded fun i => bound q (Y.pos i)
  have hsum : Continuous (fun q => ∑' i, F q i) := by
    refine continuous_iff_continuousAt.mpr fun q => ?_
    refine tendsto_tsum_of_dominated_convergence (f := F) (g := F q)
      (hw.mul_left (B q + 1)) (fun i => (heval (Y.pos i)).continuousAt) ?_
    filter_upwards [hdecay.continuousAt.eventually (gt_mem_nhds (lt_add_one (B q)))]
      with r hr i
    exact (bound r (Y.pos i)).trans (mul_le_mul_of_nonneg_right hr.le (by positivity))
  have heq := hp.equalizer hsum (hzero.const_mul (1 / 2 : ℂ)) (by
    funext i
    simpa [Function.comp_def, F, Probe.observation, Probe.value, sub_eq_zero] using hz i)
  intro f hcompact hsupport
  let q : Probe := ⟨f, hcompact, hsupport⟩
  exact (congrFun heq q) ▸ (hs q).hasSum

/-- Translation boundedness gives the required polynomial count bound. -/
theorem exists_determining_probes : ∃ p : ℕ → Probe, Determines p := by
  obtain ⟨p, hp⟩ := exists_determining_probes_of_polynomial_growth
  refine ⟨p, ?_⟩
  rintro Y ⟨N, hN⟩
  refine hp Y ⟨N, fun t => ?_⟩
  exact (Nat.cast_le.mpr (hN t)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))

end Annular
