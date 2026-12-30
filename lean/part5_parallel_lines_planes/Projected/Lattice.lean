-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Definitions
public import Projected.GapMin
public import FourierGaps.ExtendLattice

/-!
# Rigidity of line combs with affine phases
Version 1.00. Parts I and V. Subtracting the linear phase from the axial
frequency gives the fourth reciprocal generator. Its dual coordinates
recover both the line label and the point within the comb.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace

set_option autoImplicit false

variable {X : Config}

/-- Containment in a translated dual makes every integer combination of the
reciprocal generators integral on all differences of sites. -/
theorem gap_minimum_orbit (hg : X.UnitGap) {b : Basis4} {t : E4}
    (h : ∀ s, X.pos s - t ∈ dual4 b) : MinLength (orbit4 b) 1 := by
  refine ⟨one_pos, ?_⟩
  rintro _ ⟨m, rfl⟩ hn
  apply gap_minimum hg hn
  intro i j
  have pair (k : Fin 4) : ∃ n : ℤ, ⟪X.pos i - X.pos j, b k⟫_ℝ = (n : ℝ) := by
    obtain ⟨a, ha⟩ := h i k
    obtain ⟨d, hd⟩ := h j k
    exact ⟨a - d, by rw [Int.cast_sub, ← ha, ← hd, ← inner_sub_left, sub_sub_sub_cancel_right]⟩
  choose n hn' using pair
  refine ⟨∑ k, m k * n k, ?_⟩
  rw [real_inner_comm]
  simp only [latticeShift, inner_sum, real_inner_smul_right, hn', Int.cast_sum, Int.cast_mul]

/-- The common phase is absorbed into `t`. The integer index may be shifted
independently on each line. The equivalence indexes all occurrences. -/
structure AffineLines (X : Config) where
  b : Frame
  v : E4
  t : E4
  q : ℝ
  c : Fin 3 → ℝ
  e : (Fin 3 → ℤ) × ℤ ≃ X.Site
  unit : ‖v‖ = 1
  orthogonal : ∀ i, ⟪v, b i⟫_ℝ = 0
  positive : 0 < q
  density : q * covol b = 1 / 2
  transverse : ∀ m k i, ⟪b i, X.pos (e (m, k)) - t⟫_ℝ = (m i : ℝ)
  axial : ∀ m k, q * ⟪v, X.pos (e (m, k)) - t⟫_ℝ =
    (k : ℝ) + ∑ i, c i * (m i : ℝ)

namespace AffineLines

/-- Assemble the combs on individual fibers. Moving the origin by `s 0 • v`
removes the constant phase. Shifting the index on line `m` by `-n m` then
turns the phase congruence into an equality without changing multiplicities. -/
def of_combs {b : Frame} {v t : E4} (hn : NormalFrame v b)
    {q : ℝ} (hq : 0 < q) (hd : q * covol b = 1 / 2)
    (f : X.Site → Fin 3 → ℤ) (ht : ∀ x i, ⟪b i, X.pos x - t⟫_ℝ = (f x i : ℝ))
    (s : (Fin 3 → ℤ) → ℝ)
    (comb : ∀ m, ∃ e : ℤ ≃ {x // f x = m}, ∀ k,
      ⟪v, X.pos (e k).val - t⟫_ℝ = s m + (k : ℝ) / q)
    (c : Fin 3 → ℝ) (phase : ∀ m, ∃ j : ℤ,
      q * (s m - s 0) = (j : ℝ) + ∑ i, c i * (m i : ℝ)) : AffineLines X := by
  choose e he using comb
  choose n hphase using phase
  let shifted (m : Fin 3 → ℤ) := (Equiv.addRight (-n m)).trans (e m)
  let labels : (Σ m, {x // f x = m}) ≃ (Fin 3 → ℤ) × ℤ :=
    Equiv.sigmaEquivProdOfEquiv fun m => (shifted m).symm
  refine ⟨b, v, t + s 0 • v, q, c, labels.symm.trans (Equiv.sigmaFiberEquiv f),
    hn.1, hn.2.2, hq, hd, ?_, ?_⟩
  · intro m k i
    change ⟪b i, X.pos (shifted m k).val - (t + s 0 • v)⟫_ℝ = _
    rw [sub_add_eq_sub_sub, inner_sub_right, ht, (shifted m k).property,
      real_inner_smul_right, real_inner_comm, hn.2.2, mul_zero, sub_zero]
  · intro m k
    change q * ⟪v, X.pos (e m (k + -n m)).val - (t + s 0 • v)⟫_ℝ = _
    rw [sub_add_eq_sub_sub, inner_sub_right, he, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn.1, one_pow, mul_one, add_sub_right_comm,
      mul_add, hphase, mul_div_cancel₀ _ hq.ne', Int.cast_add, Int.cast_neg]
    ring

variable (A : AffineLines X)
include A

/-- The corrected generator comes first in the convention of `extend4`. -/
def basis : Basis4 := extend4 (A.q • A.v - ∑ i, A.c i • A.b i) A.b

theorem basis_volume : LinearIndependent ℝ A.basis ∧ vol4 A.basis = 1 / 2 := by
  have hp : 0 < A.q * covol A.b := by rw [A.density]; norm_num
  have normal : NormalFrame A.v A.b :=
    ⟨A.unit, LayerFrame.independent (pos_of_mul_pos_right hp A.positive.le), A.orthogonal⟩
  have height : ⟪A.v, A.q • A.v - ∑ i, A.c i • A.b i⟫_ℝ = A.q := by
    simp [inner_sub_right, real_inner_smul_right, A.unit, inner_sum, A.orthogonal]
  obtain ⟨hi, hv⟩ := extend_basis normal (height.trans_ne A.positive.ne')
  rw [height, abs_of_pos A.positive, A.density] at hv
  exact ⟨hi, hv⟩

theorem pairing (m : Fin 3 → ℤ) (k : ℤ) (i : Fin 4) :
    ⟪X.pos (A.e (m, k)) - A.t, A.basis i⟫_ℝ = ((Fin.cons k m : Fin 4 → ℤ) i : ℝ) := by
  rw [real_inner_comm]
  cases i using Fin.cases with
  | zero =>
    simp only [basis, extend4, Fin.cons_zero, inner_sub_left, sum_inner,
      real_inner_smul_left, A.axial, A.transverse, add_sub_cancel_right]
  | succ j => exact A.transverse m k j

theorem injective : Function.Injective X.pos := by
  intro s r h
  obtain ⟨⟨m, k⟩, rfl⟩ := A.e.surjective s
  obtain ⟨⟨n, l⟩, rfl⟩ := A.e.surjective r
  have he (i : Fin 4) : (Fin.cons k m : Fin 4 → ℤ) i = (Fin.cons l n : Fin 4 → ℤ) i := by
    apply Int.cast_injective (α := ℝ)
    rw [← A.pairing, ← A.pairing, h]
  exact congrArg A.e (Prod.ext (funext fun i => he i.succ) (he 0))

theorem mem_dual (s : X.Site) : X.pos s - A.t ∈ dual4 A.basis := by
  obtain ⟨⟨m, k⟩, rfl⟩ := A.e.surjective s
  exact fun i => ⟨_, A.pairing m k i⟩

/-- Every integer tuple occurs, and the four pairings determine the point. -/
theorem range_eq_dual : Set.range X.pos = (fun z => A.t + z) '' dual4 A.basis := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, A.mem_dual s, add_sub_cancel _ _⟩
  · rintro ⟨z, hz, rfl⟩
    change ∀ i, ∃ n : ℤ, ⟪z, A.basis i⟫_ℝ = (n : ℝ) at hz
    choose m hm using hz
    refine ⟨A.e (fun i => m i.succ, m 0), ?_⟩
    change _ = A.t + z
    rw [add_comm, ← sub_eq_iff_eq_add]
    apply (latticeTransposeEquiv A.basis A.basis_volume.1).injective
    ext i
    rw [latticeTransposeEquiv_apply, latticeTransposeEquiv_apply, A.pairing, hm]
    cases i using Fin.cases <;> rfl

/-- The unit gap forces the sharp lattice minimum for the full reciprocal lattice. -/
theorem rigid (hg : X.UnitGap) : X.Rigid :=
  rigid_of_dual A.injective A.basis_volume.1 (gap_minimum_orbit hg A.mem_dual)
    A.basis_volume.2.le A.range_eq_dual

end AffineLines
end Projected
