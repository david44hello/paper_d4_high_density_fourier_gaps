-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs

public import Annular.Weights
import Mathlib.Algebra.Order.Star.Real

/-!
# Finite weighted independent-set covers

Divide each membership indicator by the coverage of its vertex. These fractional
memberships have weighted mass one and values in the unit interval. Centering them
on a space of total mass four gives a positive semidefinite matrix. A nonnegative
diagonal correction supplies the missing squared lengths, equivalently adding a
separate orthogonal direction for each vertex.
-/

@[expose] public section
noncomputable section

namespace Annular

open scoped Classical

namespace FractionalCover

variable {ι X : Type} [Fintype ι]

private def overlapMass (w : ι → ℝ) (p : ι → X → ℝ) (i j : X) : ℝ :=
  ∑ k, w k * p k i * p k j

/-- Pad the space by mass `4 - ∑ k, w k` with zero memberships. Its centered
contribution is a nonnegative multiple of the all-ones matrix. -/
private theorem centered_psd (w : ι → ℝ) (p : ι → X → ℝ) (hw : ∀ k, 0 ≤ w k)
    (ht : (∑ k, w k) ≤ 4) (hm : ∀ i, ∑ k, w k * p k i = 1) :
    (Matrix.of fun i j => overlapMass w p i j - 1 / 4).PosSemidef := by
  let c (k : ι) (i : X) := p k i - 1 / 4
  let e (_ : X) := (1 : ℝ)
  have hsum : (∑ k, w k • Matrix.vecMulVec (c k) (star (c k))).PosSemidef :=
    Matrix.posSemidef_sum _ fun k _ =>
      (Matrix.posSemidef_vecMulVec_self_star _).smul (hw k)
  have hpad := (Matrix.posSemidef_vecMulVec_self_star e).smul
    (show 0 ≤ (4 - ∑ k, w k) / 16 by linarith)
  convert hsum.add hpad using 1
  ext i j
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, star_trivial, smul_eq_mul, c, e, overlapMass]
  have expand (k : ι) :
      w k * ((p k i - 1 / 4) * (p k j - 1 / 4)) =
        w k * p k i * p k j - w k * p k i / 4 - w k * p k j / 4 + w k / 16 := by ring
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hm]
  ring

variable {A : Set V} {B : Finset V}

/-- The fractional memberships need only have unit mass and disjoint support
on each edge. Their weighted squares can sum to less than one. -/
private theorem gram_of_memberships (w : ι → ℝ) (p : ι → B → ℝ) (hw : ∀ k, 0 ≤ w k)
    (ht : (∑ k, w k) ≤ 4) (hp : ∀ k i, p k i ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ i, ∑ k, w k * p k i = 1)
    (he : ∀ i j : B, Edge A i j → ∀ k, p k i * p k j = 0) :
    ∃ M : Matrix B B ℝ, Feasible M ∧ ∀ i j : B, Edge A i j → M i j = -(1 / 3 : ℝ) := by
  let d (i : B) := 1 - overlapMass w p i i
  have hd (i : B) : 0 ≤ d i := by
    apply sub_nonneg.mpr
    rw [← hm i]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_of_le_one_right (mul_nonneg (hw k) (hp k i).1) (hp k i).2
  let N := Matrix.of fun i j => overlapMass w p i j - 1 / 4
  let M := (4 / 3 : ℝ) • (N + Matrix.diagonal d)
  have hoff (i j : B) (hij : i ≠ j) : M i j = (4 / 3) * (overlapMass w p i j - 1 / 4) := by
    simp [M, N, Matrix.diagonal_apply_ne _ hij]
  have hdiag (i : B) : M i i = 1 := by
    simp [M, N, d]
    ring
  refine ⟨M, ⟨?_, hdiag, ?_⟩, ?_⟩
  · exact ((centered_psd w p hw ht hm).add (Matrix.PosSemidef.diagonal hd)).smul (by norm_num)
  · intro i j
    rcases eq_or_ne i j with rfl | hij
    · rw [hdiag]
      norm_num
    rw [hoff i j hij]
    have hnonneg : 0 ≤ overlapMass w p i j :=
      Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hw k) (hp k i).1) (hp k j).1
    linarith
  · intro i j h
    have hij : i ≠ j := by
      rintro rfl
      have hzero (k : ι) : p k i = 0 := mul_self_eq_zero.mp (he i i h k)
      simpa [hzero] using hm i
    rw [hoff i j hij]
    have hz : overlapMass w p i j = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [mul_assoc, he i j h, mul_zero]
    rw [hz]
    norm_num

/-- Trim memberships independently at each vertex by the reciprocal of its coverage. -/
theorem exists_gram (hc : FractionalCover A B) :
    ∃ M : Matrix B B ℝ, Feasible M ∧ ∀ i j : B, Edge A i j → M i j = -(1 / 3 : ℝ) := by
  obtain ⟨ι, _, S, w, hw, ht, hcov, hind⟩ := hc
  let mass (i : B) := ∑ k, if i ∈ S k then w k else 0
  let p (k : ι) (i : B) := if i ∈ S k then (mass i)⁻¹ else 0
  have hpos (i : B) : 0 < mass i := lt_of_lt_of_le zero_lt_one (hcov i)
  refine gram_of_memberships w p hw ht ?_ ?_ ?_
  · intro k i
    unfold p
    split
    · exact ⟨(inv_pos.mpr (hpos i)).le, inv_le_one_of_one_le₀ (hcov i)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro i
    calc
      ∑ k, w k * p k i = mass i * (mass i)⁻¹ := by
        unfold mass p
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by split <;> simp [mass]
      _ = 1 := mul_inv_cancel₀ (hpos i).ne'
  · intro i j h k
    by_cases hi : i ∈ S k
    · have hj : j ∉ S k := fun hj => hind k i hi j hj h
      simp [p, hj]
    · simp [p, hi]

end FractionalCover

/-- Each finite test may use a different cover. No compatibility of the weights
or independent sets is required. -/
theorem finiteGram_of_fractional {A : Set V}
    (hc : ∀ B : Finset V, (↑B : Set V) ⊆ AddSubgroup.closure A → FractionalCover A B) :
    FiniteGram A :=
  fun B hB => (hc B hB).exists_gram

/-- Countability of the shifts promotes the finite tests to the coloring hypothesis. -/
theorem colorable_of_fractional {A : Set V} (ha : A.Countable)
    (hc : ∀ B : Finset V, (↑B : Set V) ⊆ AddSubgroup.closure A → FractionalCover A B) :
    Colorable A :=
  Or.inr ⟨ha, finiteGram_of_fractional hc⟩

end Annular
