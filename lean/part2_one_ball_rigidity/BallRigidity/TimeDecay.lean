-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.TimeData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

private theorem reflected_fourier_continuous (g : Probe1) :
    Continuous (fun s : ℝ => (𝓕 g) (-s)) :=
  (𝓕 g : Probe1).continuous.comp continuous_neg

private theorem reflected_moment_integrable (g : Probe1) (m : ℕ) :
    Integrable (fun s : ℝ => ‖s‖ ^ m * ‖(𝓕 g) (-s)‖) := by
  have h : Integrable (fun s : ℝ => ‖-s‖ ^ m * ‖(𝓕 g) (-s)‖) :=
    (SchwartzMap.integrable_pow_mul volume (𝓕 g) m).comp_neg
  simpa only [norm_neg] using h

private theorem momentWave_norm (g : Probe1) (t : ℝ) (m : ℕ) (s : ℝ) :
    ‖momentWave g t m s‖ = ‖s‖ ^ m * ‖(𝓕 g) (-s)‖ := by
  simp only [momentWave, lineWave, norm_mul, norm_pow, Complex.norm_real,
    waveFactor_norm, mul_one]

theorem moment_integrable (g : Probe1) (t : ℝ) (m : ℕ) :
    Integrable (momentWave g t m) := by
  have hp : Continuous (fun s : ℝ => (s : ℂ) ^ m) := by
    fun_prop
  have hw : Continuous (fun s : ℝ => waveFactor (s * t)) := by
    unfold waveFactor
    fun_prop
  have hc : Continuous (momentWave g t m) :=
    hp.mul ((reflected_fourier_continuous g).mul hw)
  exact (reflected_moment_integrable g m).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun s => (momentWave_norm g t m s).le)

theorem moment_zero (g : Probe1) (t : ℝ) (m : ℕ) :
    Tendsto (momentWave g t m) atTop (𝓝 0) := by
  let C : ℝ := SchwartzMap.seminorm ℝ (m + 1) 0 (𝓕 g)
  have hlim : Tendsto (fun s : ℝ => C / s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  change ‖momentWave g t m s‖ ≤ C / s
  rw [le_div_iff₀ hs, momentWave_norm, Real.norm_of_nonneg hs.le,
    mul_right_comm, ← pow_succ]
  simpa only [C, norm_iteratedFDeriv_zero, norm_neg, Real.norm_of_nonneg hs.le] using
    (SchwartzMap.le_seminorm ℝ (m + 1) 0 (𝓕 g) (-s))

theorem amplitude_rapid (g : Probe1) (m : ℕ) (hm : 280 ≤ m) :
    rapid (amplitude g m) := by
  have hp : Continuous (fun s : ℝ => lineFreq ^ (m + 1) * (s : ℂ) ^ m) := by
    fun_prop
  have hc : Continuous (amplitude g m) :=
    hp.mul (reflected_fourier_continuous g)
  let w (k : ℕ) (s : ℝ) : ℝ :=
    ‖lineFreq‖ ^ (m + 1) * (‖s‖ ^ k * ‖(𝓕 g) (-s)‖)
  have hi (k : ℕ) : Integrable (w k) :=
    (reflected_moment_integrable g k).const_mul (‖lineFreq‖ ^ (m + 1))
  have hn (s : ℝ) : ‖amplitude g m s‖ = w m s := by
    simp only [amplitude, w, norm_mul, norm_pow, Complex.norm_real, mul_assoc]
  have hw (s : ℝ) (hs : 0 < s) (k n : ℕ) :
      w k s * s ^ n = w (k + n) s := by
    unfold w
    rw [Real.norm_of_nonneg hs.le, mul_assoc, mul_right_comm, ← pow_add]
  have on_pos (k : ℕ) {f : ℝ → ℝ}
      (he : ∀ s : ℝ, 0 < s → w k s = f s) :
      IntegrableOn f (Set.Ioi 0) := by
    unfold IntegrableOn
    refine Integrable.congr (hi k).integrableOn ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
    exact fun s hs => he s hs
  refine ⟨hc, ?_, ?_, ?_⟩
  · exact ((hi m).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun s => (hn s).le)).integrableOn
  · refine on_pos (m - 280) ?_
    intro s hs
    change w (m - 280) s = ‖amplitude g m s‖ / s ^ 280
    rw [hn, eq_div_iff (pow_ne_zero 280 hs.ne'), hw s hs, Nat.sub_add_cancel hm]
  · refine on_pos (m + 12) ?_
    intro s hs
    change w (m + 12) s = ‖amplitude g m s‖ * s ^ 12
    rw [hn, hw s hs]

end BallRigidity

end

end
