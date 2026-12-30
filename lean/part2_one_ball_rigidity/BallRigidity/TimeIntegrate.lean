-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.TimeData
public import BallRigidity.TimeWave
public import BallRigidity.TimeDecay
public import BallRigidity.TimeDivide
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
noncomputable section
namespace BallRigidity

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

set_option autoImplicit false

theorem causal_left {g : Probe1} (hg : Late g) {t : ℝ} (ht : t < 2) (m : ℕ) :
    causal g m t = (m.factorial : ℂ) * leftKernel g m t := by
  induction m generalizing g with
  | zero =>
    obtain ⟨f, _, he, h0, _⟩ := source_divide hg ht
    have hw (p : Probe1) : momentWave p t 0 = lineWave p t := by
      funext s
      simp [momentWave]
    have hi := moment_integrable g t 0
    have hlim := moment_zero f t 0
    rw [hw g] at hi
    rw [hw f] at hlim
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (a := (0 : ℝ)) (f := lineWave f t)
      (f' := fun s => -lineFreq * lineWave g t s)
      (fun s _ => lineWave_deriv f g t he s)
      (hi.const_mul (-lineFreq)).integrableOn hlim
    rw [integral_const_mul, neg_mul, zero_sub, lineWave_zero, h0, neg_inj] at h
    simpa [causal, hw] using h
  | succ m ih =>
    obtain ⟨f, hf, he, _, hk⟩ := source_divide hg ht
    let c : ℂ := ((m + 1 : ℕ) : ℂ)
    have hd : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivAt (momentWave f t (m + 1))
          (c * momentWave f t m s - lineFreq * momentWave g t (m + 1) s) s := by
      intro s _
      have hp : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (m + 1))
          (c * (s : ℂ) ^ m) s := by
        simpa [c, Function.comp_def] using
          (hasDerivAt_pow (m + 1) s).ofReal_comp
      unfold momentWave
      convert hp.mul (lineWave_deriv f g t he s) using 1 <;> ring
    have h₁ : IntegrableOn (fun s => c * momentWave f t m s) (Set.Ioi 0) :=
      ((moment_integrable f t m).const_mul c).integrableOn
    have h₂ : IntegrableOn (fun s => lineFreq * momentWave g t (m + 1) s)
        (Set.Ioi 0) :=
      ((moment_integrable g t (m + 1)).const_mul lineFreq).integrableOn
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f' := fun s => c * momentWave f t m s - lineFreq * momentWave g t (m + 1) s)
      hd (h₁.sub h₂) (moment_zero f t (m + 1))
    have h0 : momentWave f t (m + 1) 0 = 0 := by
      simp [momentWave]
    rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul,
      h0, sub_zero, sub_eq_zero] at h
    calc
      causal g (m + 1) t = c * causal f m t := by
        unfold causal
        rw [pow_succ lineFreq (m + 1), mul_assoc, ← h, mul_left_comm]
      _ = _ := by
        rw [ih (g := f) hf, hk m, Nat.factorial_succ, Nat.cast_mul, mul_assoc]

end BallRigidity

end

end
