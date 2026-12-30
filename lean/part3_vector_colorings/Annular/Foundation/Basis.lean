-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Foundation.LatticeDefs
public import Mathlib.Tactic

/-! # Shells and a basis for the checkerboard -/
@[expose] public section
noncomputable section

namespace D4GaussianOptimality

open Real MeasureTheory Filter
open scoped InnerProductSpace Matrix

/-- Zero lies in `D₄`. -/
theorem zero_mem_D4 : (0 : E4) ∈ D4 :=
  ⟨0, fun _ => by simp, ⟨0, by simp⟩⟩

/-- `intVec` is injective. -/
theorem intVec_injective : Function.Injective intVec := by
  intro a b h
  ext i
  have hi := congrFun (congrArg WithLp.ofLp h) i
  simp only [intVec, WithLp.ofLp_toLp] at hi
  exact_mod_cast hi

/-- `(1, 1, 0, 0)` lies in `D₄` and in `D4Roots`. -/
theorem e01_mem_D4Roots : d4BasisVec 0 ∈ D4Roots := by
  refine ⟨⟨![1, 1, 0, 0], fun i => by fin_cases i <;> simp [d4BasisVec], ⟨1, by decide⟩⟩, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  simp [d4BasisVec, Fin.sum_univ_four]
  norm_num

/-- `d4Shell 1` has exactly 24 elements (the `D₄` roots). -/
theorem card_d4Shell_one : (d4Shell 1).card = 24 := by
  rw [d4Shell, Finset.card_image_of_injective _ intVec_injective]
  decide

/-- `d4Shell 2` has exactly 24 elements (8 of form `±2 e_i` and 16 of form `(±1,±1,±1,±1)`). -/
theorem card_d4Shell_two : (d4Shell 2).card = 24 := by
  rw [d4Shell, Finset.card_image_of_injective _ intVec_injective]
  decide

/-- `d4Shell 1` coincides with `D4Roots`. -/
theorem coe_d4Shell_one_eq_D4Roots : (d4Shell 1 : Set E4) = D4Roots := by
  ext v
  simp only [Finset.mem_coe, d4Shell, Finset.mem_image, Finset.mem_filter, d4IntBox,
    Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨z, ⟨⟨_, hev⟩, hsq⟩, rfl⟩
    refine ⟨⟨z, fun _ => rfl, Int.even_iff.mpr hev⟩, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    have hcast : ((∑ i : Fin 4, z i ^ 2 : ℤ) : ℝ) = (2 : ℝ) := by exact_mod_cast hsq
    simpa [intVec, Real.norm_eq_abs, sq_abs] using hcast
  · rintro ⟨⟨z, hz, hev⟩, hnorm⟩
    have hv : v = intVec z := by
      ext i; exact hz i
    refine ⟨z, ⟨⟨fun i => ?_, Int.even_iff.mp hev⟩, ?_⟩, hv.symm⟩
    · have hsq_r : ∑ j : Fin 4, (z j : ℝ) ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq] at hnorm
        simpa [hz, Real.norm_eq_abs, sq_abs] using hnorm
      have hi_le : (z i : ℝ) ^ 2 ≤ 2 := by
        have h1 : (z i : ℝ) ^ 2 ≤ ∑ j : Fin 4, (z j : ℝ) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (z j : ℝ)) (Finset.mem_univ i)
        linarith
      have hzi_sq : z i ^ 2 ≤ 2 := by exact_mod_cast hi_le
      push_cast
      constructor
      · by_contra h
        have h1 : z i ≤ -2 := by omega
        nlinarith
      · by_contra h
        have h1 : 2 ≤ z i := by omega
        nlinarith
    · rw [EuclideanSpace.norm_sq_eq] at hnorm
      have hsq_r : ((∑ j : Fin 4, z j ^ 2 : ℤ) : ℝ) = ((2 * 1 : ℕ) : ℤ) := by
        push_cast
        simpa [hz, Real.norm_eq_abs, sq_abs] using hnorm
      exact_mod_cast hsq_r

/-- `d4BasisVec` is linearly independent over `ℝ`. -/
theorem linearIndependent_d4BasisVec : LinearIndependent ℝ d4BasisVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : c 0 + c 1 = 0 := by
    have := congrFun (congrArg WithLp.ofLp hc) 0
    simpa [d4BasisVec, Fin.sum_univ_four] using this
  have h1 : c 0 + -c 1 + c 2 = 0 := by
    have := congrFun (congrArg WithLp.ofLp hc) 1
    simpa [d4BasisVec, Fin.sum_univ_four] using this
  have h2 : c 2 + c 3 = 0 := by
    have := congrFun (congrArg WithLp.ofLp hc) 2
    simpa [d4BasisVec, Fin.sum_univ_four] using this
  have h3 : c 3 = 0 := by
    have := congrFun (congrArg WithLp.ofLp hc) 3
    simpa [d4BasisVec, Fin.sum_univ_four] using this
  intro i
  fin_cases i
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith
  · change c 2 = 0; linarith
  · change c 3 = 0; linarith

/-- Non-vacuity witness for `IsPeriodicWith`: `D₄` itself is periodic with basis `d4BasisVec` and
singleton motif `{0}`. -/
theorem isPeriodicWith_D4 : IsPeriodicWith D4 d4BasisVec {0} := by
  refine ⟨linearIndependent_d4BasisVec, Finset.singleton_nonempty 0, ?_, ?_⟩
  · intro x hx y hy n hn
    rw [Finset.mem_singleton] at hx hy
    subst hx hy
    refine ⟨rfl, ?_⟩
    rw [zero_add] at hn
    have h0 : (n 0 : ℝ) + n 1 = 0 := by
      have := congrFun (congrArg WithLp.ofLp hn) 0
      simpa [latticeShift, d4BasisVec, Fin.sum_univ_four] using this
    have h1 : (n 0 : ℝ) + -(n 1 : ℝ) + n 2 = 0 := by
      have := congrFun (congrArg WithLp.ofLp hn) 1
      simpa [latticeShift, d4BasisVec, Fin.sum_univ_four] using this
    have h2 : (n 2 : ℝ) + n 3 = 0 := by
      have := congrFun (congrArg WithLp.ofLp hn) 2
      simpa [latticeShift, d4BasisVec, Fin.sum_univ_four] using this
    have h3 : (n 3 : ℝ) = 0 := by
      have := congrFun (congrArg WithLp.ofLp hn) 3
      simpa [latticeShift, d4BasisVec, Fin.sum_univ_four] using this
    ext i
    fin_cases i
    · have : (n 0 : ℝ) = 0 := by linarith
      exact_mod_cast this
    · have : (n 1 : ℝ) = 0 := by linarith
      exact_mod_cast this
    · have : (n 2 : ℝ) = 0 := by linarith
      exact_mod_cast this
    · exact_mod_cast h3
  · ext x
    constructor
    · rintro ⟨z, hz, ⟨k, hk⟩⟩
      refine ⟨0, Finset.mem_singleton_self 0,
        ![k - z 2, z 0 - (k - z 2), z 2 - z 3, z 3], ?_⟩
      rw [Fin.sum_univ_four] at hk
      have hk' : (z 0 : ℝ) + z 1 + z 2 + z 3 = k + k := by exact_mod_cast hk
      ext i
      fin_cases i <;> simp [latticeShift, d4BasisVec, Fin.sum_univ_four, hz]
      linarith
    · rintro ⟨f, hf, n, rfl⟩
      rw [Finset.mem_singleton] at hf
      subst hf
      refine ⟨![n 0 + n 1, n 0 - n 1 + n 2, n 2 + n 3, n 3], ?_, ⟨n 0 + n 2 + n 3, ?_⟩⟩
      · intro i
        fin_cases i <;> simp [latticeShift, d4BasisVec, Fin.sum_univ_four]
        ring
      · simp [Fin.sum_univ_four]
        ring

end D4GaussianOptimality
