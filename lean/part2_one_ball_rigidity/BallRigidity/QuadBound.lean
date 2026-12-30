-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.ShellBound

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace Matrix

-- The coordinate axes are unit frequencies of the dual lattice.
theorem quad_diag_bound {E : Tensor} {γ : ℝ}
    (h : ∀ v : E4, frequency v → quad E v ≤ γ) (i : Fin 4) :
    E i i ≤ γ := by
  have haxis (f : Fin 4 → ℝ) :
      (∑ j, f j * gridBasis i j) = f i := by
    rw [Finset.sum_eq_single i]
    · simp [gridBasis, Matrix.one_apply]
    · intro j _ hji
      simp [gridBasis, Matrix.one_apply, hji]
    · simp
  have hinner (v : E4) : ⟪gridBasis i, v⟫_ℝ = v i := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact haxis (fun j => v j)
  have hf : frequency (gridBasis i) := by
    constructor
    · have hn : ‖gridBasis i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hinner]
        simp [gridBasis, Matrix.one_apply]
      rw [← Real.sqrt_sq (norm_nonneg (gridBasis i)), hn, Real.sqrt_one]
    · intro x
      obtain ⟨z, hz, _⟩ := x.property
      exact ⟨z i, (hinner x.val).trans (hz i)⟩
  have hq : quad E (gridBasis i) = E i i := by
    calc
      quad E (gridBasis i) = ∑ j, E j i * gridBasis i j := by
        unfold quad
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [haxis (fun k => gridBasis i j * E j k), mul_comm]
      _ = E i i := haxis (fun j => E j i)
  simpa only [hq] using h (gridBasis i) hf

-- Changing coordinate signs preserves the even sum defining D₄.
theorem quad_sign_bound {E : Tensor} {γ : ℝ}
    (h : ∀ v : E4, frequency v → quad E v ≤ γ)
    (s : Fin 4 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (∑ i, ∑ j, s i * E i j * s j) ≤ 4 * γ := by
  let v : E4 := WithLp.toLp 2 (fun i => s i / 2)
  have hv (i : Fin 4) : v i = s i / 2 := rfl
  have hf : frequency v := by
    constructor
    · have hsq (i : Fin 4) : ‖v i‖ ^ 2 = 1 / 4 := by
        rw [Real.norm_eq_abs, sq_abs, hv i]
        rcases hs i with hi | hi <;> rw [hi] <;> ring
      have hn : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [hsq]
        ring
      rw [← Real.sqrt_sq (norm_nonneg v), hn, Real.sqrt_one]
    · intro x
      obtain ⟨z, hz, ⟨n, hn⟩⟩ :=
        signedPerm_mem_D4 (Equiv.refl (Fin 4)) s hs x.val x.property
      have hcoord (i : Fin 4) : s i * x.val i = (z i : ℝ) := hz i
      refine ⟨n, ?_⟩
      calc
        ⟪v, x.val⟫_ℝ = ∑ i : Fin 4, (1 / 2 : ℝ) * (z i : ℝ) := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hv i, ← hcoord i]
          ring
        _ = (n : ℝ) := by
          rw [← Finset.mul_sum, ← Int.cast_sum, hn, Int.cast_add]
          ring
  calc
    (∑ i, ∑ j, s i * E i j * s j) = 4 * quad E v := by
      simp only [quad, hv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ ≤ 4 * γ := mul_le_mul_of_nonneg_left (h v hf) (by positivity)

private theorem quad_sub_scalar (A : Tensor) (t : ℝ) (v : E4) :
    quad (A - t • (1 : Tensor)) v = quad A v - t * ‖v‖ ^ 2 := by
  have hrow (i : Fin 4) :
      (∑ j, v i * (t * (1 : Tensor) i j) * v j) = t * ‖v i‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · rw [Matrix.one_apply_eq, Real.norm_eq_abs, sq_abs]
      ring
    · intro j _ hji
      simp [Matrix.one_apply, hji.symm]
    · simp
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  simp only [quad, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    mul_sub, sub_mul, Finset.sum_sub_distrib, hrow]

private theorem quad_entry_bound {A : Tensor} {b : ℝ} (hb : 0 ≤ b)
    (ha : A.IsSymm) (ht : |A.trace| ≤ b)
    (hc : ∀ v : E4, frequency v → quad A v ≤ b)
    (i j : Fin 4) : |A i j| ≤ 4 * b := by
  have htl : -b ≤ A.trace := (abs_le.mp ht).1
  by_cases hij : i = j
  · subst j
    -- Each diagonal deficit is bounded by the sum of all four deficits.
    have hd := quad_diag_bound hc
    have htrace : A.trace = ∑ k, A k k := rfl
    have hi : b - A i i ≤ ∑ k : Fin 4, (b - A k k) :=
      Finset.single_le_sum (f := fun k : Fin 4 => b - A k k)
        (fun k _ => sub_nonneg.mpr (hd k)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib, ← htrace, Fin.sum_univ_four] at hi
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [hi, htl]
    · linarith only [hd i, hb]
  -- Removing the scalar part preserves the off-diagonal entries and
  -- allows the sign averaging in root_strain to be applied directly.
  let E : Tensor := A - (A.trace / 4) • (1 : Tensor)
  have he : E.IsSymm := by
    dsimp only [E]
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, ha.eq]
  have htr : E.trace = 0 := by
    dsimp only [E]
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp
  have hshift (v : E4) :
      quad E v = quad A v - A.trace / 4 * ‖v‖ ^ 2 :=
    quad_sub_scalar A (A.trace / 4) v
  have hfreq (v : E4) (hv : frequency v) : quad E v ≤ 2 * b := by
    rw [hshift, hv.1, one_pow, mul_one]
    linarith only [hc v hv, htl, hb]
  have hoff : |2 * E i j| ≤ 4 * (2 * b) :=
    (root_strain E (2 * b) he htr
      (quad_diag_bound hfreq) (quad_sign_bound hfreq) i j hij).2.1
  have heij : E i j = A i j := by
    simp only [E, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, if_neg hij, mul_zero, sub_zero]
  rw [heij] at hoff
  obtain ⟨hl, hu⟩ := abs_le.mp hoff
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hl]
  · linarith only [hu]

/-- The trace and dual unit frequency bounds control the quadratic form
throughout the closed unit ball. -/
theorem quad_bound {A : Tensor} {b : ℝ} (hb : 0 ≤ b) (ha : A.IsSymm)
    (ht : |A.trace| ≤ b) (hc : ∀ v : E4, frequency v → quad A v ≤ b)
    (w : E4) (hw : ‖w‖ ≤ 1) : |quad A w| ≤ 1000*b := by
  have hA := quad_entry_bound hb ha ht hc
  have hcoord (i : Fin 4) : |w i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le w i).trans hw
  have hterm (i j : Fin 4) : |w i * A i j * w j| ≤ 4 * b := by
    rw [abs_mul, abs_mul]
    calc
      |w i| * |A i j| * |w j| ≤ 1 * (4 * b) * 1 :=
        mul_le_mul
          (mul_le_mul (hcoord i) (hA i j) (abs_nonneg _) zero_le_one)
          (hcoord j) (abs_nonneg _) (by positivity)
      _ = 4 * b := by rw [one_mul, mul_one]
  unfold quad
  calc
    _ ≤ ∑ i : Fin 4, |∑ j : Fin 4, w i * A i j * w j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, 4 * b := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun j _ => hterm i j
    _ ≤ 1000 * b := by
      simp only [Fin.sum_univ_four]
      linarith only [hb]

end BallRigidity
