-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Rank
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Selecting a transverse label in arbitrary rank
Version 1.00. Part V, Section 1. Products of shrinking tests select the
layers with a prescribed character, including the empty transverse product.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps FourierGaps.Line

set_option autoImplicit false

namespace Rank
variable {n : ℕ}

/-- Split off one integer coordinate at a time to sum a product of series. -/
private theorem label_product_sum (u : Fin n → ℤ → ℂ) (p : Fin n → ℂ)
    (hu : ∀ i, HasSum (u i) (p i)) :
    HasSum (fun k : Fin n → ℤ => ∏ i, u i (k i)) (∏ i, p i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (fun i => u i.succ) (fun i => p i.succ) (fun i => hu i.succ)
    apply (split n).hasSum_iff.mp
    rw [Fin.prod_univ_succ p]
    refine ((hu 0).mul ht (summable_mul_of_summable_norm
      (hu 0).summable.norm ht.summable.norm)).congr_fun ?_
    rintro ⟨m, k⟩
    exact Fin.prod_univ_succ (fun i => u i (cons m k i))

private theorem label_indicator (x s : Fin n → ℝ) :
    (∏ i, if x i = s i then (1 : ℂ) else 0) = if x = s then 1 else 0 := by
  by_cases h : x = s
  · simp [h]
  rw [ite_eq_right h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- A wave of the coefficients on layers with label `s` lifts to a frequency
outside the open gap at every reciprocal translate of `cons t s`. -/
theorem Gap.label_wave {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : Fin (n+1) → E} {R : ℝ} {A : (Fin (n+1) → ℤ) → ℂ}
    (hg : Gap b R A) (hA : ∀ z, ‖A z‖ = 1)
    (η : ℤ → Fin n → ℝ) (hη : ∀ m, Canonical (η m))
    (he : ∀ m k, A (cons m k) = A (cons m 0) * Mode (η m) k)
    (s : Fin n → ℝ) (hs : Canonical s) (t : ℝ)
    (hw : Wave (fun m => if η m = s then A (cons m 0) else 0) t) :
    ¬ Near b R (cons t s) := by
  rintro ⟨z, hz⟩
  have ho : IsOpen {x | ‖vector b x z‖ ^ 2 < R} :=
    isOpen_lt (by unfold vector; fun_prop) continuous_const
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho (cons t s) hz
  obtain ⟨f, hf, hfs, hnonzero⟩ := hw ε hε
  choose g P hgc hgs hsum hbound hlim using fun i => label_tests (hs i) hε
  apply hnonzero
  refine label_limit f (fun d m => A (cons m 0) * ∏ i, P i d (η m i))
    (C := fun m => if η m = s then A (cons m 0) else 0) ?_ ?_ ?_
  · intro d m
    rw [norm_mul, hA, one_mul, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hbound i d _)
  · intro m
    have hp := tendsto_finsetProd (f := fun i d => P i d (η m i))
      (a := fun i => if η m i = s i then (1 : ℂ) else 0) Finset.univ
      (fun i _ => hlim i _ (hη m i))
    simpa only [label_indicator, mul_ite, mul_one, mul_zero] using hp.const_mul (A (cons m 0))
  · intro d
    let F := cons f (fun i => g i d)
    have hc : ∀ i, HasCompactSupport (F i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact hf
      | succ i => exact hgc i d
    have hbox := hg F hc (by
      intro x hx
      refine ⟨z, hsub (Metric.mem_ball.mpr ((dist_pi_lt_iff hε).mpr ?_))⟩
      intro i
      rw [← Metric.mem_ball, Real.ball_eq_Ioo]
      cases i using Fin.cases with
      | zero => exact hfs (hx 0)
      | succ i => exact hgs i d (hx i.succ))
    refine ((split n).hasSum_iff.mpr hbox).prod_fiberwise fun m => ?_
    have hp := label_product_sum
      (fun i j => freq (η m i) (j : ℂ) * atInt (g i d) j)
      (fun i => P i d (η m i)) (fun i => hsum i d (η m i))
    refine ((hp.mul_left (A (cons m 0))).mul_right (atInt f m)).congr_fun ?_
    intro k
    change A (cons m k) * (∏ i, atInt (F i) (cons m k i)) = _
    rw [he, Mode, Fin.prod_univ_succ, Finset.prod_mul_distrib]
    simp only [F, cons_zero, cons_succ]
    ac_rfl

end Rank
end Projected
