-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SignalData
public import BallRigidity.ToneSmall

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

namespace Frame

variable {n : E4} (V : Frame n) (T : TimeProfile) (Q : Screen)

theorem signal_sum {X : Config} (D : Fixed X n)
    (h0 : coneSmall D V.normal (amplDeriv T.A) Q.K)
    (hb : ∀ j, coneSmall D (V.basis j) T.A (Q.partialK j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop, ∀ R : ℝ, P^64 ≤ R → ∀ y : E4,
      SmallSum (fun i => V.signal T Q P R (X.pos i-y) (D.u i)) (C * spectralError P R) := by
  obtain ⟨C₀, hC₀, hnormal⟩ := h0
  unfold coneSmall at hb
  choose C hC hbound using hb
  have hCsum : 0 ≤ ∑ j, C j :=
    Finset.sum_nonneg fun j _ => (hC j).le
  refine ⟨C₀ + ∑ j, C j, add_pos_of_pos_of_nonneg hC₀ hCsum, ?_⟩
  let f (P R : ℝ) (y : E4) (j : Fin 4) (i : X.Site) :=
    V.basis j (D.u i) * packet n T.A (Q.partialK j) P R (X.pos i-y)
  have hall : ∀ᶠ P : ℝ in atTop, ∀ j : Fin 4, ∀ R : ℝ, P^64 ≤ R → ∀ y : E4,
      SmallSum (f P R y j) (C j * spectralError P R) := by
    refine Filter.eventually_all.mpr fun j => ?_
    exact hbound j
  filter_upwards [hnormal, hall, eventually_ge_atTop (1 : ℝ)] with P hp₀ hp hP
  intro R hR y
  have hinv : ‖((P⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hP))]
    exact inv_le_one_of_one_le₀ hP
  have hterm (j : Fin 4) :
      SmallSum (fun i => ((P⁻¹ : ℝ) : ℂ) * f P R y j i)
        (C j * spectralError P R) := by
    have hj := hp j R hR y
    have hm := hj.mul ((P⁻¹ : ℝ) : ℂ)
    refine ⟨hm.1, hm.2.trans ?_⟩
    exact mul_le_of_le_one_left ((norm_nonneg _).trans hj.2) hinv
  have hsum (s : Finset (Fin 4)) :
      SmallSum (fun i : X.Site => ∑ j ∈ s, ((P⁻¹ : ℝ) : ℂ) * f P R y j i)
        ((∑ j ∈ s, C j) * spectralError P R) := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, zero_mul]
        have hz : HasSum (fun _ : X.Site => (0 : ℂ)) 0 := hasSum_zero
        refine ⟨hz.summable, ?_⟩
        simp only [hz.tsum_eq, norm_zero, le_refl]
    | insert j s hj ih =>
        simpa only [Finset.sum_insert hj, add_mul] using (hterm j).add ih
  simpa only [signal, f, add_mul] using (hp₀ R hR y).add (hsum Finset.univ)

end Frame

end BallRigidity

end

end
