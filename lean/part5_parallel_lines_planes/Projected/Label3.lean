-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Label2
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Selecting a pair of transverse labels
Version 1.00. In Part V, Section 1, the product of two shrinking tests
selects a prescribed pair of frequencies on each layer.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line

set_option autoImplicit false

private theorem label_norm_summable (f : Test) (x : ℝ) :
    Summable (fun m : ℤ => ‖freq x (m : ℂ) * atInt f m‖) := by
  simpa [norm_freq] using (label_atInt_summable f).norm

/-- A wave on the layers with label `r` lies outside the open gap at
every reciprocal translate of `(t, r.1, r.2)`. -/
theorem label_wave₃ {A : Triple → ℂ} {a b c : E4} {R : ℝ}
    (h : BoxGap₃ A a b c R) (ha : ∀ z, ‖A z‖ = 1)
    (η : ℤ → ℝ × ℝ) (hη : ∀ n,
      (η n).1 ∈ Set.Ico (0 : ℝ) 1 ∧ (η n).2 ∈ Set.Ico (0 : ℝ) 1)
    (he : ∀ n m l : ℤ, A (n, m, l) =
      A (n, 0, 0) * freq (η n).1 (m : ℂ) * freq (η n).2 (l : ℂ))
    (r : ℝ × ℝ) (hr : r.1 ∈ Set.Ico (0 : ℝ) 1 ∧ r.2 ∈ Set.Ico (0 : ℝ) 1)
    (t : ℝ) (hw : Wave (fun n => if η n = r then A (n, 0, 0) else 0) t) :
    ¬ Near₃ a b c R t r.1 r.2 := by
  rintro ⟨i, j, k, hijk⟩
  have ho : IsOpen {p : ℝ × ℝ × ℝ |
      ‖(p.1 - i) • a + (p.2.1 - j) • b + (p.2.2 - k) • c‖ ^ 2 < R} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho (t, r.1, r.2) hijk
  simp only [← ball_prod_same, Real.ball_eq_Ioo] at hsub
  obtain ⟨f, hf, hfs, hnonzero⟩ := hw ε hε
  obtain ⟨g, P, hg, hgs, hP, hPb, hPlim⟩ := label_tests hr.1 hε
  obtain ⟨q, Q, hq, hqs, hQ, hQb, hQlim⟩ := label_tests hr.2 hε
  apply hnonzero
  refine label_limit f (fun d n => A (n, 0, 0) * (P d (η n).1 * Q d (η n).2))
    (C := fun n => if η n = r then A (n, 0, 0) else 0) ?_ ?_ ?_
  · intro d n
    rw [norm_mul, ha, one_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hPb d _)).trans (hQb d _)
  · intro n
    have hp := ((hPlim _ (hη n).1).mul (hQlim _ (hη n).2)).const_mul (A (n, 0, 0))
    by_cases hx : (η n).1 = r.1 <;> by_cases hy : (η n).2 = r.2 <;>
      simpa [Prod.ext_iff, hx, hy] using hp
  · intro d
    have hbox := h f (g d) (q d) hf (hg d) (hq d) fun s hs u hu v hv =>
      ⟨i, j, k, @hsub (s, u, v) ⟨hfs hs, hgs d hu, hqs d hv⟩⟩
    refine hbox.prod_fiberwise fun n => ?_
    have hpair := (hP d (η n).1).mul (hQ d (η n).2)
      (summable_mul_of_summable_norm (label_norm_summable (g d) (η n).1)
        (label_norm_summable (q d) (η n).2))
    refine ((hpair.mul_left (A (n, 0, 0))).mul_right (atInt f n)).congr_fun ?_
    rintro ⟨m, l⟩
    dsimp only
    rw [he n m l]
    ring

end Projected
