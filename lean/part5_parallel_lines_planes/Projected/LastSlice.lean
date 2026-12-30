-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Spectrum
public import Projected.Cardinal

/-!
# Vertical frequencies over a plane section
Version 1.00. Two cardinal tests fix the first two spatial indices while
the plane covering bound controls both corresponding frequency variables.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps

set_option autoImplicit false

private theorem BoxGap₃.last_test {A : Triple → ℂ} {a b c : E4} {R : ℝ}
    (h : BoxGap₃ A a b c R) (m n : ℤ) (φ : Test) (hφ : HasCompactSupport φ)
    (hnear : ∀ s t : ℝ, ∀ u ∈ tsupport φ, Near₃ a b c R s t u) :
    HasSum (fun k : ℤ => A (m, n, k) * atInt φ k) 0 := by
  obtain ⟨f, hfc, _, hf⟩ := cardinal m
  obtain ⟨g, hgc, _, hg⟩ := cardinal n
  let F (z : Triple) := A z * (atInt f z.1 * atInt g z.2.1 * atInt φ z.2.2)
  have hsum : HasSum F 0 := h f g φ hfc hgc hφ (fun s _ t _ => hnear s t)
  have hinj : Function.Injective (fun k : ℤ => (m, n, k)) :=
    fun _ _ he => congrArg (fun z : Triple => z.2.2) he
  have hzero (z : Triple) (hz : z ∉ Set.range (fun k : ℤ => (m, n, k))) : F z = 0 := by
    obtain ⟨i, l, k⟩ := z
    by_cases hi : i = m
    · have hl : l ≠ n := fun hl => hz ⟨k, by rw [hi, hl]⟩
      simp only [F, atInt, hg, ite_eq_right hl, mul_zero, zero_mul]
    · simp only [F, atInt, hf, ite_eq_right hi, zero_mul, mul_zero]
  simpa only [Function.comp_def, F, atInt, hf, hg, ite_true, one_mul] using
    (hinj.hasSum_iff hzero).mpr hsum

/-- Part V, §2. For either harmonic, every integer translate of a vertical
wave must reach the gap threshold after adding the planar covering bound. -/
theorem BoxGap₃.last_slice {A : Triple → ℂ} {a b c : E4} {R B Z : ℝ}
    (h : BoxGap₃ A a b c R)
    (bound : ∀ s t r : ℝ, ∀ j : ℤ, ∃ i l : ℤ,
      ‖(s - i) • a + (t - l) • b + (r - j) • c‖ ^ 2 ≤ B + (r - j) ^ 2 * Z)
    (m n : ℤ) (r : ℝ) (hw : FourierGaps.Line.Wave (fun k => A (m, n, k)) r)
    (j : ℤ) : R ≤ B + (r - j) ^ 2 * Z := by
  by_contra! hlt
  have ho : IsOpen {u : ℝ | B + (u - j) ^ 2 * Z < R} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho r hlt
  rw [Real.ball_eq_Ioo] at hsub
  obtain ⟨φ, hφ, hs, hn⟩ := hw ε hε
  apply hn
  apply h.last_test m n φ hφ
  intro s t u hu
  obtain ⟨i, l, hil⟩ := bound s t u j
  exact ⟨i, l, j, hil.trans_lt (hsub (hs hu))⟩

end Projected
