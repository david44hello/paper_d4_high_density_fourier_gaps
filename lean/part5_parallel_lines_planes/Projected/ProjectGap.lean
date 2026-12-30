-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Spectrum
public import Projected.Cardinal
public import FourierGaps.ShadowBasic

/-!
# Projection of transverse Fourier gaps
Version 1.00. Rounding the first reciprocal coordinate leaves room for a
cardinal test selecting any fixed value of the first spatial index.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps

set_option autoImplicit false

private theorem cardinal_slice {ι : Type} (A : ℤ × ι → ℂ) (B : ι → ℂ) (n : ℤ)
    (h : ∀ f : Test, HasCompactSupport f →
      HasSum (fun z : ℤ × ι => A z * (atInt f z.1 * B z.2)) 0) :
    HasSum (fun z => A (n, z) * B z) 0 := by
  obtain ⟨f, hc, _, hf⟩ := cardinal n
  let F (z : ℤ × ι) := A z * (atInt f z.1 * B z.2)
  have hi : Function.Injective (fun z : ι => (n, z)) :=
    fun _ _ he => congrArg Prod.snd he
  have hzero (z : ℤ × ι) (hz : z ∉ Set.range (fun w : ι => (n, w))) : F z = 0 := by
    have hne : z.1 ≠ n := fun he => hz ⟨z.2, Prod.ext he.symm rfl⟩
    simp only [F, atInt, hf, ite_eq_right hne, zero_mul, mul_zero]
  simpa only [Function.comp_def, F, atInt, hf, ite_true, one_mul] using
    (hi.hasSum_iff hzero).mpr (h f hc)

private theorem lift_near {a y : E4} {R : ℝ} (ha : a ≠ 0) (s : ℝ)
    (hy : ‖shadow a y‖^2 < R - ‖a‖^2/4) :
    ∃ i : ℤ, ‖(s - i) • a + y‖^2 < R := by
  obtain ⟨m, _, hm⟩ := reduce_along ha (s • a + y)
  rw [shadow_add, shadow_smul, shadow_self, smul_zero, zero_add] at hm
  refine ⟨-m, ?_⟩
  rw [Int.cast_neg, sub_neg_eq_add, add_smul, add_right_comm]
  exact hm.trans_lt (lt_sub_iff_add_lt.mp hy)

/-- Fixing the first index projects the gap onto the two remaining directions. -/
theorem BoxGap₃.slice {A : Triple → ℂ} {a b c : E4} {R : ℝ}
    (h : BoxGap₃ A a b c R) (ha : a ≠ 0) (n : ℤ) :
    BoxGap₂ (fun z => A (n, z)) (shadow a b) (shadow a c) (R - ‖a‖^2/4) := by
  intro g k hg hk hnear
  apply cardinal_slice A (fun z : Label => atInt g z.1 * atInt k z.2) n
  intro f hf
  have hbox (s : ℝ) (_ : s ∈ tsupport f) (t : ℝ) (ht : t ∈ tsupport g)
      (u : ℝ) (hu : u ∈ tsupport k) : Near₃ a b c R s t u := by
    obtain ⟨j, l, hjl⟩ := hnear t ht u hu
    rw [← shadow_smul, ← shadow_smul, ← shadow_add] at hjl
    obtain ⟨i, hi⟩ := lift_near ha s hjl
    exact ⟨i, j, l, by rwa [add_assoc]⟩
  simpa only [mul_assoc] using h f g k hf hg hk hbox

/-- Every translate of a wave on a fixed row lies outside the projected open gap. -/
theorem BoxGap₂.slice {A : Label → ℂ} {a b : E4} {R : ℝ}
    (h : BoxGap₂ A a b R) (ha : a ≠ 0) (n : ℤ) (t : ℝ)
    (hw : FourierGaps.Line.Wave (fun m => A (n, m)) t) (j : ℤ) :
    R - ‖a‖^2/4 ≤ (t - j)^2 * ‖shadow a b‖^2 := by
  by_contra! hlt
  have ho : IsOpen {u : ℝ | (u - j)^2 * ‖shadow a b‖^2 < R - ‖a‖^2/4} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho t hlt
  rw [Real.ball_eq_Ioo] at hsub
  obtain ⟨g, hg, hs, hn⟩ := hw ε hε
  apply hn
  apply cardinal_slice A (atInt g) n
  intro f hf
  refine h f g hf hg ?_
  intro s _ u hu
  have hy : ‖shadow a ((u - j) • b)‖^2 < R - ‖a‖^2/4 := by
    rw [shadow_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact hsub (hs hu)
  obtain ⟨i, hi⟩ := lift_near ha s hy
  exact ⟨i, j, hi⟩

end Projected
