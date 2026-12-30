-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Definitions
public import FourierGaps.Examples

/-!
# Checkerboard witnesses for the projected classes
Version 1.00. The last two coordinates label planes, with a common area-two lattice in each.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace Matrix

/-- Projection onto the first three coordinate axes lies in the unit cubic lattice. -/
theorem checkerboard_lines : Lines 1 checkerboard := by
  let b : Frame := fun k => EuclideanSpace.single k.castSucc 1
  have hb : Orthonormal ℝ b :=
    EuclideanSpace.orthonormal_single.comp Fin.castSucc (Fin.castSucc_injective 3)
  refine ⟨b, hb.linearIndependent, ?_, ?_⟩
  · have hg : (Matrix.of fun i j : Fin 3 => ⟪b i, b j⟫_ℝ) = 1 := by
      ext i j
      simp [orthonormal_iff_ite.mp hb, Matrix.one_apply]
    simp [covol, hg]
  · intro k i j
    obtain ⟨n, hn, _⟩ := d4_sub_mem (i : D4).property (j : D4).property
    refine ⟨n k.castSucc, ?_⟩
    simpa [b, EuclideanSpace.inner_single_left] using! hn k.castSucc

namespace CheckerboardFiber

private def axes : Pair := fun k => EuclideanSpace.single (![2, 3] k) 1

private theorem axes_orthonormal : Orthonormal ℝ axes :=
  EuclideanSpace.orthonormal_single.comp (![2, 3] : Fin 2 → Fin 4)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)

private def label (x : D4) : Label := (⌊x.val 2⌋, ⌊x.val 3⌋)

private theorem coordinates (x : D4) :
    ⟪axes 0, x.val - 0⟫_ℝ = ((label x).1 : ℝ) ∧
    ⟪axes 1, x.val - 0⟫_ℝ = ((label x).2 : ℝ) := by
  obtain ⟨n, hn, _⟩ := x.property
  simp [axes, EuclideanSpace.inner_single_left, label, hn]

private def basis : Pair := fun k => d4BasisVec (![0, 1] k)

-- The sum of the four coordinates is twice w.1. Conversely this sum and
-- the first coordinate recover both entries of w without a parity choice.
private def site (z w : Label) : D4 :=
  let n : Fin 4 → ℤ := ![w.1 + w.2, w.1 - w.2 - z.1 - z.2, z.1, z.2]
  ⟨intVec n, n, fun _ => rfl, w.1, by simp [n, Fin.sum_univ_four]; ring⟩

private def param (z w : Label) : {x : D4 // label x = z} :=
  ⟨site z w, by simp [label, site, intVec]⟩

private theorem param_bijective (z : Label) : Function.Bijective (param z) := by
  constructor
  · intro u v h
    have h₀ : u.1 + u.2 = v.1 + v.2 :=
      Int.cast_injective (α := ℝ) (congrArg (fun x => x.val.val 0) h)
    have h₁ : u.1 - u.2 - z.1 - z.2 = v.1 - v.2 - z.1 - z.2 :=
      Int.cast_injective (α := ℝ) (congrArg (fun x => x.val.val 1) h)
    apply Prod.ext <;> omega
  · rintro ⟨x, hx⟩
    subst z
    obtain ⟨n, hn, m, hm⟩ := x.property
    rw [Fin.sum_univ_four] at hm
    have hl : label x = (n 2, n 3) := by simp [label, hn]
    refine ⟨(m, n 0 - m), Subtype.ext (Subtype.ext ?_)⟩
    ext k
    rw [hn k]
    simp only [param, site, intVec, hl, WithLp.ofLp_toLp, Int.cast_inj]
    fin_cases k <;> simp
    omega

private theorem coset (z : Label) :
    Coset checkerboard {x | label x = z} axes basis := by
  let p : E4 := WithLp.toLp 2 ![0, -(z.1 : ℝ) - z.2, z.1, z.2]
  refine ⟨linearIndependent_d4BasisVec.comp (![0, 1] : Fin 2 → Fin 4)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp), ?_, p,
    Equiv.ofBijective (param z) (param_bijective z), ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [axes, basis, EuclideanSpace.inner_single_left, d4BasisVec]
  · intro w
    change (site z w).val = p + shift₂ basis w
    ext k
    fin_cases k <;> simp [site, intVec, p, shift₂, basis, d4BasisVec]
    ring

private theorem basis_area : area basis = 2 := by
  rw [area, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Fin.sum_univ_four]
  norm_num [basis, d4BasisVec]

-- In the orthogonal basis (1,1), (1,-1), rounding down both coefficients
-- leaves squared distance at most 2 + 2.
private theorem covers : Covers axes basis 2 := by
  intro v hv
  have hv₂ : v 2 = 0 := by simpa [axes, EuclideanSpace.inner_single_left] using hv 0
  have hv₃ : v 3 = 0 := by simpa [axes, EuclideanSpace.inner_single_left] using hv 1
  let r := (v 0 + v 1) / 2
  let s := (v 0 - v 1) / 2
  refine ⟨(⌊r⌋, ⌊s⌋), ?_⟩
  have bound (t : ℝ) : (t - ⌊t⌋) ^ 2 ≤ 1 := by
    change Int.fract t ^ 2 ≤ 1
    nlinarith [Int.fract_nonneg t, Int.fract_lt_one t]
  have hs (i j : ℤ) : ‖v - shift₂ basis (i, j)‖ ^ 2 =
      2 * (r - i) ^ 2 + 2 * (s - j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
    simp [shift₂, basis, d4BasisVec, hv₂, hv₃, r, s]
    ring
  rw [dist_eq_norm]
  nlinarith [hs ⌊r⌋ ⌊s⌋, bound r, bound s]

end CheckerboardFiber

open CheckerboardFiber

/-- Every transverse integer pair carries a single translated checkerboard lattice. -/
theorem checkerboard_planes : Planes false 0 checkerboard := by
  refine ⟨axes, 0, label, axes_orthonormal.linearIndependent, ?_, coordinates,
    fun z => Or.inr (Or.inl ⟨basis, coset z⟩)⟩
  simp [area, axes_orthonormal.norm_eq_one,
    axes_orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]

/-- The same plane labels give rows of reciprocal step one and zero shift. -/
theorem checkerboard_variableRows : VariableRows checkerboard := by
  refine ⟨axes, 0, fun _ => 0, fun _ => 1, label, axes_orthonormal,
    fun _ => by norm_num, ?_, fun z => Or.inr ⟨basis, coset z⟩⟩
  intro i
  simpa using! coordinates i

/-- Integer heights and unit row step, with δ = d = 1 and the row index first. -/
theorem checkerboard_fixedRows : FixedRows 2 1 checkerboard := by
  refine ⟨axes, 0, 1, 1, ℤ, inferInstance, fun _ => 0, fun j => j,
    fun i => (label i).swap, axes_orthonormal, zero_lt_one, le_rfl,
    by norm_num, by norm_num, ?_, ?_⟩
  · intro i
    simpa using! coordinates i
  · intro z
    refine ⟨basis, ?_, by simpa using basis_area, covers⟩
    simp only [Prod.swap_eq_iff_eq_swap]
    exact coset z.swap

/-- The same half-density, translation-bounded unit-gap configuration realizes all four classes. -/
theorem checkerboard_witness :
    checkerboard.HalfDensity ∧ checkerboard.TranslationBounded ∧ checkerboard.UnitGap ∧
    Lines 1 checkerboard ∧ Planes false 0 checkerboard ∧
    VariableRows checkerboard ∧ FixedRows 2 1 checkerboard :=
  ⟨checkerboard_density, checkerboard_bounded, checkerboard_gap, checkerboard_lines,
    checkerboard_planes, checkerboard_variableRows, checkerboard_fixedRows⟩

end Projected
