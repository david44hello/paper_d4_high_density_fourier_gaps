-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.TimeSource
public import BallRigidity.TimeLeft
public import BallRigidity.TimeTaylor
public import BallRigidity.TimeIntegrate
public import BallRigidity.FluxData

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

theorem ampl_succ (g : Probe1) (m : ℕ) :
    amplDeriv (amplitude g m) = amplitude g (m+1) := by
  funext s
  unfold amplDeriv amplitude
  rw [pow_succ lineFreq (m+1), pow_succ (s:ℂ)]
  ring

theorem superpose_amp (g : Probe1) (m : ℕ) (t : ℝ) :
    superpose (amplitude g m) t = causal g m t := by
  rw [causal, ← integral_const_mul]
  unfold superpose
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [amplitude, momentWave, lineWave, mul_assoc]

private theorem response_sides {g : Probe1} (hg : Source g) {t : ℝ} (ht : t < 2)
    (m : ℕ) :
    (superpose (amplitude g m) t).im = 0 ∧
    (m.factorial : ℝ)*(∫ x : ℝ, (g x).re)/(3-t)^(m+1) ≤ (superpose (amplitude g m) t).re ∧
    (superpose (amplitude g m) t).re ≤ (m.factorial : ℝ)*(∫ x : ℝ, (g x).re)/(2-t)^(m+1) := by
  obtain ⟨hi,h₁,h₂⟩ := left_bounds hg m ht
  rw [superpose_amp, causal_left hg.late ht, ← Complex.ofReal_natCast,
    Complex.mul_im, Complex.ofReal_im, hi, mul_zero, zero_mul, add_zero, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_div_assoc, mul_div_assoc]
  exact ⟨rfl,mul_le_mul_of_nonneg_left h₁ (by positivity),
    mul_le_mul_of_nonneg_left h₂ (by positivity)⟩

private theorem response_lower {a : ℝ} (ha : 0 < a) (m : ℕ) {t : ℝ} (ht : t ≤ 1) :
    (a/2^m) / (2-t)^m ≤ a/(3-t)^m := by
  rw [div_div, ← mul_pow]
  exact div_le_div_of_nonneg_left ha.le (pow_pos (by linarith) _)
    (pow_le_pow_left₀ (by linarith) (by linarith) _)

theorem time_exists : Nonempty TimeProfile := by
  obtain ⟨g,hg⟩ := source_exists
  let A := amplitude g 300
  have h := amplitude_rapid g 300 (by decide)
  have h' : rapid (amplDeriv A) := by
    rw [show A = amplitude g 300 from rfl, ampl_succ]
    exact amplitude_rapid _ _ (by decide)
  have h'' : rapid (amplDeriv (amplDeriv A)) := by
    unfold A
    rw [ampl_succ, ampl_succ]
    exact amplitude_rapid _ _ (by decide)
  obtain ⟨B,hB,hrem⟩ := time_remainder h h' h''
  let m := ∫ x : ℝ, (g x).re
  have hm : 0 < m := hg.mass
  let U := ∫ s in Set.Ioi (0:ℝ), ‖A s‖
  let V := ∫ s in Set.Ioi (0:ℝ), ‖amplDeriv A s‖
  have hu : 0 ≤ U := integral_nonneg fun _ => norm_nonneg _
  have hv : 0 ≤ V := integral_nonneg fun _ => norm_nonneg _
  let C := U + V + B + (Nat.factorial 300:ℝ)*m
  have hf (i : ℕ) : 0 < (i.factorial:ℝ)*m :=
    mul_pos (by exact_mod_cast Nat.factorial_pos i) hm
  have hb : U+V+B ≤ C := le_add_of_nonneg_right (hf _).le
  have hC : 0 < C := by linarith only [hb,hu,hv,hB]
  refine ⟨A,h,h',C,((Nat.factorial 301 : ℝ)*m)/2^302,hC,div_pos (hf _) (by positivity),
    fun t => (superpose_bound h t).trans (by change U ≤ C; linarith only [hb,hB,hv]),
    fun t => (superpose_bound h' t).trans (by change V ≤ C; linarith only [hb,hB,hu]),
    fun t r => (hrem t r).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hb,hu,hv]) (sq_nonneg _)), ?_, ?_, ?_⟩
  · intro t ht
    have ht' : t < 2 := by linarith
    unfold A
    rw [ampl_succ]
    exact ⟨(response_sides hg ht' _).1,(response_sides hg ht' _).1⟩
  · intro t ht
    obtain ⟨_,h₁,h₂⟩ := response_sides hg (show t < 2 by linarith) 300
    have hz : 0 ≤ (superpose A t).re := (div_nonneg (hf _).le (pow_nonneg (by linarith) _)).trans h₁
    rw [abs_of_nonneg hz]
    exact h₂.trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (by positivity : 0 ≤ U+V+B)) (pow_nonneg (by linarith) _))
  · intro t ht
    unfold A
    rw [ampl_succ]
    exact (response_lower (hf 301) 302 ht).trans (response_sides hg (by linarith) 301).2.1

end BallRigidity
