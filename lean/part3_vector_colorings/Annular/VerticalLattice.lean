-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.VerticalDefs

/-!
# Reciprocal checkerboard sums

The inverse block Hadamard map sends both grids of the reciprocal checkerboard
to even-sum integer vectors. This identifies the index set used by Poisson
summation with the disjoint union of the checkerboard and its other cosets.
-/

@[expose] public section
noncomputable section

namespace Annular.Vertical

open D4GaussianOptimality FourierGaps Real FourierTransform
open scoped SchwartzMap Matrix

/-- The unnormalized block Hadamard map. -/
def hadamard (x : V) : V :=
  WithLp.toLp 2 ![x 0 + x 1, x 0 - x 1, x 2 + x 3, x 2 - x 3]

theorem hadamard_mem {x : V} (hx : x ∈ dualD4) : hadamard x ∈ D4 := by
  rcases hx with ⟨z, hz⟩ | ⟨z, hz⟩
  · refine ⟨![z 0 + z 1, z 0 - z 1, z 2 + z 3, z 2 - z 3], ?_, z 0 + z 2, ?_⟩
    · intro i
      fin_cases i <;> simp [hadamard, hz]
    · simp [Fin.sum_univ_four]
      ring
  · refine ⟨![z 0 + z 1 + 1, z 0 - z 1, z 2 + z 3 + 1, z 2 - z 3], ?_, z 0 + z 2 + 1, ?_⟩
    · intro i
      fin_cases i <;> simp [hadamard, hz] <;> ring
    · simp [Fin.sum_univ_four]
      ring

theorem poissonPoint_eq (x : V) :
    (1 / √2 : ℝ) • Q0Mat.toEuclideanLin x = (1 / 2 : ℝ) • hadamard x := by
  have hne : √2 ≠ 0 := by positivity
  ext i
  fin_cases i <;>
    simp [PiLp.smul_apply, smul_eq_mul, toEuclideanLin_apply_coord, Q0Mat,
      Fin.sum_univ_four, hadamard] <;>
    field_simp <;> ring_nf <;> norm_num

/-- The normalized reciprocal parametrization used by checkerboard Poisson summation. -/
def reciprocal : D4 ≃ dualD4 where
  toFun v := ⟨_, poissonPoint_mem_dualD4 v.property⟩
  invFun x := ⟨hadamard x, hadamard_mem x.property⟩
  left_inv v := by
    apply Subtype.ext
    change hadamard ((1 / √2 : ℝ) • Q0Mat.toEuclideanLin v.val) = v.val
    rw [poissonPoint_eq]
    ext i
    fin_cases i <;> simp [hadamard, PiLp.smul_apply] <;> ring
  right_inv x := by
    apply Subtype.ext
    change (1 / √2 : ℝ) • Q0Mat.toEuclideanLin (hadamard x.val) = x.val
    rw [poissonPoint_eq]
    ext i
    fin_cases i <;> simp [hadamard, PiLp.smul_apply] <;> ring

theorem reciprocal_apply (v : D4) :
    (reciprocal v : V) = (1 / √2 : ℝ) • Q0Mat.toEuclideanLin v.val := rfl

theorem poissonPoint_norm (v : V) :
    ‖(1 / √2 : ℝ) • Q0Mat.toEuclideanLin v‖ = ‖v‖ / √2 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hn : ‖Q0Mat.toEuclideanLin v‖ = ‖v‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Q0Mat_norm_sq_q _)
  rw [hn]
  ring

theorem reciprocal_norm (v : D4) :
    ‖(reciprocal v : V)‖ = ‖v.val‖ / √2 :=
  poissonPoint_norm v.val

theorem d4_subset : D4 ⊆ dualD4 := by
  rintro x ⟨z, hz, _⟩
  exact Or.inl ⟨z, hz⟩

theorem countable_d4 : Countable D4 := checkerboard.countable

theorem countable_dual : Countable dualD4 := by
  let := countable_d4
  exact reciprocal.symm.injective.countable

theorem countable_other : Countable other := by
  let := countable_dual
  exact (Set.inclusion_injective (show other ⊆ dualD4 from Set.sdiff_subset)).countable

/-- Split an absolutely convergent reciprocal sum into the two vertical families. -/
theorem split_sum (f : V → ℂ) (hf : Summable fun v : dualD4 => f v.val) :
    (∑' v : dualD4, f v.val) =
      (∑' v : D4, f v.val) + ∑' v : other, f v.val := by
  have hd : Disjoint D4 other := Set.disjoint_sdiff_right
  have hu : D4 ∪ other = dualD4 := by
    rw [Set.union_comm]
    exact Set.sdiff_union_of_subset d4_subset
  have h₁ : Summable (f ∘ (Subtype.val : D4 → V)) :=
    hf.comp_injective (Set.inclusion_injective d4_subset)
  have h₂ : Summable (f ∘ (Subtype.val : other → V)) :=
    hf.comp_injective (Set.inclusion_injective (show other ⊆ dualD4 from Set.sdiff_subset))
  have h := Summable.tsum_union_of_disjoint (f := f) hd h₁ h₂
  rwa [hu] at h

/-- Poisson summation with the reciprocal lattice as its own index set. -/
theorem poisson (f : 𝓢(V, ℂ)) :
    (∑' v : D4, f v.val) = (1 / 2 : ℂ) * ∑' v : dualD4, (𝓕 f) v.val := by
  rw [← reciprocal.tsum_eq]
  exact poisson_D4_schwartz f

/-- For an even test the second Fourier transform recovers the original values. -/
theorem poisson_even (f : 𝓢(V, ℂ)) (he : ∀ v, f (-v) = f v) :
    (∑' v : D4, (𝓕 f) v.val) = (1 / 2 : ℂ) * ∑' v : dualD4, f v.val := by
  rw [poisson]
  congr 1
  refine tsum_congr fun v => ?_
  have hi : 𝓕⁻ (𝓕 f) = f := fourierInv_fourier_eq f
  have h := congrArg (fun k : 𝓢(V, ℂ) => k (-v.val)) hi
  change (𝓕 (𝓕 f)) (- -v.val) = f (-v.val) at h
  rwa [neg_neg, he] at h

end Annular.Vertical
