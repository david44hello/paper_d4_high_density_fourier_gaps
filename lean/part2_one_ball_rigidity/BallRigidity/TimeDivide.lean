-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.TimeData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

private theorem late_zero_before {g : Probe1} (hg : Late g) {x : ℝ} (hx : x < 2) :
    g x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact (not_le_of_gt hx) (hg h).1

private theorem late_div_pow {g : Probe1} (hg : Late g) {t : ℝ} (ht : t < 2)
    (n : ℕ) :
    ∃ f : Probe1, Late f ∧ ∀ x : ℝ, f x = g x / ((x-t:ℝ):ℂ)^n := by
  let q : ℝ → ℂ := fun x => g x / ((x-t:ℝ):ℂ)^n
  have hs : tsupport q ⊆ Set.Icc 2 3 := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    change g x / ((x-t:ℝ):ℂ)^n ≠ 0 at hx
    have hne : g x ≠ 0 := by
      intro h
      apply hx
      rw [h, zero_div]
    exact hg (subset_tsupport g hne)
  have hc : HasCompactSupport q :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport q) hs
  have hd : ContDiff ℝ ∞ (fun x : ℝ => ((x-t:ℝ):ℂ)) := by
    have hsub : ContDiff ℝ ∞ (fun x : ℝ => x-t) :=
      contDiff_id.sub contDiff_const
    exact Complex.ofRealCLM.contDiff.comp hsub
  have hq : ContDiff ℝ ∞ q := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = t
    · subst x
      have hz : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℂ)) := contDiff_const
      refine hz.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with y hy
      change g y / ((y-t:ℝ):ℂ)^n = 0
      rw [late_zero_before hg hy, zero_div]
    · have hg' : ContDiffAt ℝ ∞ (g : ℝ → ℂ) x := (g.smooth ⊤).contDiffAt
      unfold q
      simp only [div_eq_mul_inv]
      refine hg'.mul ((hd.pow n).contDiffAt.inv ?_)
      exact pow_ne_zero n (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hx))
  let f : Probe1 := HasCompactSupport.toSchwartzMap (f := q) hc hq
  exact ⟨f, hs, fun _ => rfl⟩

theorem source_divide {g : Probe1} (hg : Late g) {t : ℝ} (ht : t < 2) :
    ∃ f : Probe1, Late f ∧ (∀ x : ℝ, g x = ((x-t:ℝ):ℂ) * f x) ∧
      (∫ x, f x) = leftKernel g 0 t ∧ ∀ m, leftKernel f m t = leftKernel g (m+1) t := by
  obtain ⟨f, hf, hq⟩ := late_div_pow hg ht 1
  have hdiv (x : ℝ) : f x = g x / ((x-t:ℝ):ℂ) := by
    rw [hq x, pow_one]
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = t
    · subst x
      rw [late_zero_before hg ht, sub_self, Complex.ofReal_zero, zero_mul]
    · have hne : ((x-t:ℝ):ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hx)
      rw [hdiv x, mul_comm, div_mul_cancel₀ _ hne]
  · unfold leftKernel
    exact integral_congr_ae (Eventually.of_forall hq)
  · intro m
    unfold leftKernel
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hdiv x, div_div, pow_succ' _ (m+1)]

theorem left_integrable {g : Probe1} (hg : Late g) {t : ℝ} (ht : t < 2) (m : ℕ) :
    Integrable (fun a : ℝ => g a / ((a-t:ℝ):ℂ)^(m+1)) := by
  obtain ⟨f, _, hf⟩ := late_div_pow hg ht (m+1)
  exact (f.integrable (μ := volume)).congr (Eventually.of_forall hf)

end BallRigidity
