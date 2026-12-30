-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Directions
public import FourierGaps.RootOrbit

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace Matrix

-- The coordinate axes are unit frequencies of the dual lattice.
private theorem shell_diag_bound {E : Tensor} {γ : ℝ}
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
private theorem shell_sign_bound {E : Tensor} {γ : ℝ}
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

private theorem shell_quad_sub (A : Tensor) (t : ℝ) (v : E4) :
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

-- Restrict both sums to the two nonzero coordinates of the root.
private theorem shell_quad_root {E : Tensor} (he : E.IsSymm)
    {r : E4} (hr : r ∈ d4Shell 1) :
    ∃ i j : Fin 4, i ≠ j ∧ ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
      quad E r = E i i + E j j + a * 2 * E i j := by
  have hroot : r ∈ D4Roots := by
    rw [← coe_d4Shell_one_eq_D4Roots]
    exact Finset.mem_coe.mpr hr
  obtain ⟨i, j, hij, hsq⟩ := root_sq_pair r hroot
  have hi : r i ^ 2 = 1 := by simpa using hsq i
  have hj : r j ^ 2 = 1 := by simpa using hsq j
  have hmul : (r i * r j) ^ 2 = (1 : ℝ) ^ 2 := by
    rw [mul_pow, hi, hj, one_mul, one_pow]
  refine ⟨i, j, hij, r i * r j, sq_eq_sq_iff_eq_or_eq_neg.mp hmul, ?_⟩
  have hsum (f : Fin 4 → ℝ) (hf : ∀ k, r k = 0 → f k = 0) :
      (∑ k, f k) = f i + f j := by
    calc
      (∑ k, f k) = ∑ k ∈ ({i, j} : Finset (Fin 4)), f k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro k _ hk
        have hne : ¬ (k = i ∨ k = j) := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hk
        exact hf k (sq_eq_zero_iff.mp (by rw [hsq k, if_neg hne]))
      _ = f i + f j := by rw [Finset.sum_pair hij]
  have hrow (k : Fin 4) :
      (∑ l, r k * E k l * r l) =
        r k * E k i * r i + r k * E k j * r j := by
    apply hsum
    intro l hl
    rw [hl, mul_zero]
  have hji : E j i = E i j := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun he.eq i) j
  calc
    quad E r =
        (∑ l, r i * E i l * r l) + (∑ l, r j * E j l * r l) := by
      unfold quad
      apply hsum
      intro k hk
      simp [hk]
    _ = r i ^ 2 * E i i + r j ^ 2 * E j j + (r i * r j) * 2 * E i j := by
      rw [hrow i, hrow j, hji]
      ring
    _ = E i i + E j j + (r i * r j) * 2 * E i j := by
      simp only [hi, hj, one_mul]

/-- A near-trace bound and upper bounds at the dual unit frequencies
give a two-sided bound on the first shell of D₄. -/
theorem shell_bound {A : Tensor} {b c : ℝ} (ha : A.IsSymm)
    (ht : |A.trace| ≤ b) (hc : ∀ v : E4, frequency v → quad A v ≤ c)
    {r : E4} (hr : r ∈ d4Shell 1) : |quad A r| ≤ 6*c + 10*b := by
  let E : Tensor := A - (A.trace / 4) • (1 : Tensor)
  have he : E.IsSymm := by
    dsimp only [E]
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, ha.eq]
  have htr : E.trace = 0 := by
    dsimp only [E]
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp
  have hb : 0 ≤ b := (abs_nonneg A.trace).trans ht
  obtain ⟨htl, htu⟩ := abs_le.mp ht
  have hshift (v : E4) :
      quad E v = quad A v - A.trace / 4 * ‖v‖ ^ 2 :=
    shell_quad_sub A (A.trace / 4) v
  have hfreq (v : E4) (hv : frequency v) : quad E v ≤ c + b := by
    rw [hshift, hv.1, one_pow, mul_one]
    linarith only [hc v hv, htl, hb]
  obtain ⟨i, j, hij, a, hs, hq⟩ := shell_quad_root he hr
  have hroot : |quad E r| ≤ 6 * (c + b) := by
    rw [hq]
    exact (root_strain E (c + b) he htr
      (shell_diag_bound hfreq) (shell_sign_bound hfreq) i j hij).2.2 a hs
  have hr2 : ‖r‖ ^ 2 = 2 := by
    simpa using (mem_d4Shell_iff.mp hr).2
  rw [hshift, hr2] at hroot
  obtain ⟨hl, hu⟩ := abs_le.mp hroot
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hl, htl, hb]
  · linarith only [hu, htu, hb]

end BallRigidity
