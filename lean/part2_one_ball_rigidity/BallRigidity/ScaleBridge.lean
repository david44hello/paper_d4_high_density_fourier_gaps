-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Citations
public import FourierGaps.Counting

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory
open scoped Topology Classical ENNReal

private theorem scaled_ball_volume (r : ℝ) (hr : 0 ≤ r) :
    volume.real (Metric.ball (0 : E4) (r / √2)) * 4 =
      volume.real (Metric.ball (0 : E4) r) := by
  have hdim : Module.finrank ℝ E4 = 4 := by
    simp [finrank_euclideanSpace]
  have hpow : (√2 : ℝ) ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [measureReal_def]
  rw [InnerProductSpace.volume_ball (0 : E4) (r / √2),
    InnerProductSpace.volume_ball (0 : E4) r]
  simp only [hdim, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show 0 ≤ r / √2 by positivity),
    ENNReal.toReal_ofReal hr]
  rw [div_pow, hpow]
  ring

private theorem scaled_density {X : Config} (hd : X.HalfDensity) :
    EighthDensity (scaled X) := by
  have hdiv : Tendsto (fun r : ℝ => r / √2) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (b * √2)] with r hr
    exact (le_div_iff₀ (by positivity : 0 < √2)).mpr hr
  unfold Config.HalfDensity at hd
  unfold EighthDensity
  have hlim := (hd.comp hdiv).div_const (4 : ℝ)
  rw [show (1 / 2 : ℝ) / 4 = 1 / 8 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  change ((X.window (r / √2)).card : ℝ) /
      volume.real (Metric.ball (0 : E4) (r / √2)) / 4 =
    (((scaled X).window r).card : ℝ) / volume.real (Metric.ball (0 : E4) r)
  rw [scaled_window X r, div_div, scaled_ball_volume r hr]
  rfl

private theorem scaled_gaussian (a : ℝ) (x : E4) :
    Real.exp (-a * ‖x‖ ^ 2) =
      Real.exp (-(a / 2) * ‖√2 • x‖ ^ 2) := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by norm_num)]
  congr 1
  ring

private theorem scaled_reference (a : ℝ) :
    reference a = steepReference (a / 2) := by
  unfold reference energyD4 steepReference
  apply congrArg ENNReal.ofReal
  exact tsum_congr fun v => scaled_gaussian a (v : E4)

private theorem scaled_finiteEnergy (X : Config) (a s : ℝ) :
    X.finiteEnergy a s = (scaled X).finiteEnergy (a / 2) (s * √2) := by
  have hw : ((scaled X).window (s * √2) : Finset X.Site) = X.window s := by
    rw [scaled_window, mul_div_cancel_right₀ s (by positivity : √2 ≠ 0)]
  unfold Config.finiteEnergy
  rw [hw]
  refine congrArg (fun t : ℝ => ((X.window s).card : ℝ)⁻¹ * t) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  change Real.exp (-a * ‖X.pos j - X.pos i‖ ^ 2) =
    Real.exp (-(a / 2) * ‖√2 • X.pos j - √2 • X.pos i‖ ^ 2)
  rw [← smul_sub]
  exact scaled_gaussian a (X.pos j - X.pos i)

private theorem scaled_liminf_comp (f : ℝ → ℝ≥0∞) :
    liminf f atTop ≤ liminf (fun s : ℝ => f (s * √2)) atTop := by
  have hmul : Tendsto (fun s : ℝ => s * √2) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (b / √2)] with s hs
    exact (div_le_iff₀ (by positivity : 0 < √2)).mp hs
  refine Filter.liminf_le_of_le (by isBoundedDefault) ?_
  intro b hb
  exact Filter.le_liminf_of_le (by isBoundedDefault) (hmul.eventually hb)

private theorem scaled_energy_le (X : Config) (a : ℝ) :
    (scaled X).energy (a / 2) ≤ X.energy a := by
  unfold Config.energy
  simp_rw [scaled_finiteEnergy X a]
  exact scaled_liminf_comp
    (fun r => ENNReal.ofReal ((scaled X).finiteEnergy (a / 2) r))

theorem steep_rescale (h : GoelComparison) : Steep := by
  obtain ⟨a₀, ha₀, hgoel⟩ := h
  refine ⟨a₀ * 2, by positivity, ?_⟩
  intro a ha X hd hi
  have ha' : a₀ ≤ a / 2 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ha
  have hi' : Function.Injective (scaled X).pos := by
    intro i j hij
    change √2 • X.pos i = √2 • X.pos j at hij
    exact hi (smul_right_injective E4 (by positivity : √2 ≠ 0) hij)
  calc
    reference a = steepReference (a / 2) := scaled_reference a
    _ ≤ (scaled X).energy (a / 2) :=
      hgoel (a / 2) ha' (scaled X) (scaled_density hd) hi'
    _ ≤ X.energy a := scaled_energy_le X a

end BallRigidity
