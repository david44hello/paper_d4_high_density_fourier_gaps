-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs

public import Annular.Statement
public import Annular.Foundation.Reference
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Four colors for the short reciprocal shifts of the checkerboard

Two floor parities extend the coset coloring of the reciprocal lattice to the
whole space. Poisson summation places the checkerboard spectrum in this lattice.
-/

@[expose] public section
noncomputable section

namespace Annular

open D4GaussianOptimality FourierGaps Real FourierTransform
open scoped SchwartzMap Matrix

/-- The nonzero reciprocal vectors of length strictly below the checkerboard minimum. -/
def shortDualD4 : Set V := {x | x ∈ dualD4 ∧ x ≠ 0 ∧ ‖x‖ < √2}

private lemma isClosed_grid (a : ℝ) :
    IsClosed {x : V | ∃ z : Fin 4 → ℤ, ∀ i, x i = (z i : ℝ) + a} := by
  have he : {x : V | ∃ z : Fin 4 → ℤ, ∀ i, x i = (z i : ℝ) + a} =
      ⋂ i : Fin 4, (fun x : V => x i - a) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_range]
    constructor
    · rintro ⟨z, hz⟩ i
      exact ⟨z i, (sub_eq_iff_eq_add.mpr (hz i)).symm⟩
    · intro h
      choose z hz using h
      exact ⟨z, fun i => sub_eq_iff_eq_add.mp (hz i).symm⟩
  rw [he]
  exact isClosed_iInter fun i => Real.isClosed_range_intCast.preimage (by fun_prop)

theorem isClosed_dualD4 : IsClosed dualD4 := by
  have h : IsClosed {x : V | ∃ z : Fin 4 → ℤ, ∀ i, x i = (z i : ℝ)} := by
    simpa only [add_zero] using isClosed_grid 0
  exact h.union (isClosed_grid (1 / 2))

private lemma mem_dualD4_of_doubles {x : V} (m : Fin 4 → ℤ)
    (hm : ∀ i, 2 * x i = (m i : ℝ)) (hp : ∀ i, m i % 2 = m 0 % 2) :
    x ∈ dualD4 := by
  have h (i : Fin 4) :
      2 * x i = 2 * ((m i / 2 : ℤ) : ℝ) + ((m 0 % 2 : ℤ) : ℝ) := by
    rw [hm]
    have hi := hp i
    exact_mod_cast (show m i = 2 * (m i / 2) + m 0 % 2 by omega)
  rcases (show m 0 % 2 = 0 ∨ m 0 % 2 = 1 by omega) with he | ho
  · left
    refine ⟨fun i => m i / 2, fun i => ?_⟩
    have hi := h i
    rw [he, Int.cast_zero] at hi
    linarith
  · right
    refine ⟨fun i => m i / 2, fun i => ?_⟩
    have hi := h i
    rw [ho, Int.cast_one] at hi
    linarith

/-- The block Hadamard parametrization in the Poisson formula gives reciprocal
vectors. Even coordinate sum forces all four doubled coordinates to agree modulo two. -/
theorem poissonPoint_mem_dualD4 {v : V} (hv : v ∈ D4) :
    (1 / √2 : ℝ) • Q0Mat.toEuclideanLin v ∈ dualD4 := by
  obtain ⟨z, hz, k, hk⟩ := hv
  rw [Fin.sum_univ_four] at hk
  apply mem_dualD4_of_doubles ![z 0 + z 1, z 0 - z 1, z 2 + z 3, z 2 - z 3]
  · have hne : √2 ≠ 0 := by positivity
    intro i
    fin_cases i <;>
      simp [PiLp.smul_apply, smul_eq_mul, toEuclideanLin_apply_coord, Q0Mat,
        Fin.sum_univ_four, hz] <;>
      field_simp <;> ring_nf <;> norm_num
  · intro i
    fin_cases i <;> simp <;> omega

/-- Outside the reciprocal lattice, the Fourier pairing vanishes on every
Schwartz test supported in its open complement. -/
theorem spectrum_checkerboard_subset_dualD4 : spectrum checkerboard ⊆ dualD4 := by
  intro x hx
  by_contra h
  refine hx ⟨dualD4ᶜ, isClosed_dualD4.isOpen_compl, h, ?_⟩
  intro f _ hs
  have hff (y : V) : (𝓕 (𝓕 f)) y = f (-y) := by
    have hi : 𝓕⁻ (𝓕 f) = f := fourierInv_fourier_eq f
    have he := congrArg (fun g : 𝓢(V, ℂ) => g (-y)) hi
    change (𝓕 (𝓕 f)) (- -y) = _ at he
    rwa [neg_neg] at he
  have hzero (v : D4) :
      (𝓕 (𝓕 f)) ((1 / √2 : ℝ) • Q0Mat.toEuclideanLin (v : V)) = 0 := by
    rw [hff]
    by_contra hn
    have hmem := poissonPoint_mem_dualD4 (d4_neg_mem v.property)
    rw [map_neg, smul_neg] at hmem
    exact hs (subset_tsupport _ (show _ ∈ Function.support f from hn)) hmem
  have hp := poisson_D4_schwartz (𝓕 f)
  simp only [hzero, tsum_zero, mul_zero] at hp
  rw [← hp]
  exact (Summable.of_norm (summable_D4_norm_schwartz (𝓕 f))).hasSum

/-- The residue modulo two, also for negative integers. -/
def checkerboardColor.parity (n : ℤ) : Fin 2 := ⟨(n % 2).toNat, by omega⟩

open checkerboardColor

private lemma parity_floor_eq_iff {a b : ℝ} {n : ℤ} (h : a - b = (n : ℝ)) :
    parity ⌊a⌋ = parity ⌊b⌋ ↔ Even n := by
  rw [sub_eq_iff_eq_add'.mp h, Int.floor_add_intCast, Fin.ext_iff, Int.even_iff]
  simp only [parity]
  omega

/-- The first parity detects a half-integer shift. On integer shifts, the second
detects an odd coordinate sum. Both parities are defined at every point of space. -/
def checkerboardColor (x : V) : Fin 4 :=
  finProdFinEquiv (parity ⌊2 * x 0⌋, parity ⌊∑ i, x i⌋)

theorem measurable_checkerboardColor : Measurable checkerboardColor := by
  have h₁ : Continuous (fun x : V => 2 * x 0) := by fun_prop
  have h₂ : Continuous (fun x : V => ∑ i, x i) := by fun_prop
  exact (measurable_of_countable (fun p : ℤ × ℤ =>
    finProdFinEquiv (parity p.1, parity p.2))).comp
      (h₁.measurable.floor.prodMk h₂.measurable.floor)

/-- On each translate of the reciprocal lattice the color classes are exactly
the cosets of the checkerboard. -/
theorem checkerboardColor_eq_iff {x y : V} (h : x - y ∈ dualD4) :
    checkerboardColor x = checkerboardColor y ↔ x - y ∈ D4 := by
  unfold checkerboardColor
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  have hgrid (z : Fin 4 → ℤ) (hz : ∀ i, (x - y) i = (z i : ℝ)) :
      (∑ i, x i) - (∑ i, y i) = ((∑ i, z i : ℤ) : ℝ) := by
    rw [← Finset.sum_sub_distrib, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => hz i
  constructor
  · rintro ⟨h₁, h₂⟩
    rcases h with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact ⟨z, hz, (parity_floor_eq_iff (hgrid z hz)).mp h₂⟩
    · have he : 2 * x 0 - 2 * y 0 = ((2 * z 0 + 1 : ℤ) : ℝ) := by
        rw [← mul_sub, show x 0 - y 0 = _ from hz 0]
        push_cast
        ring
      have hp := (parity_floor_eq_iff he).mp h₁
      rw [Int.even_iff] at hp
      omega
  · rintro ⟨z, hz, hz'⟩
    have he : 2 * x 0 - 2 * y 0 = ((2 * z 0 : ℤ) : ℝ) := by
      rw [← mul_sub, show x 0 - y 0 = _ from hz 0]
      push_cast
      rfl
    exact ⟨(parity_floor_eq_iff he).mpr (even_two_mul _),
      (parity_floor_eq_iff (hgrid z hz)).mpr hz'⟩

/-- A nonzero shift below the minimum cannot preserve the coset. -/
theorem checkerboardColor_ne_of_sub_mem {x y : V} (h : x - y ∈ shortDualD4) :
    checkerboardColor x ≠ checkerboardColor y := by
  rintro he
  obtain ⟨m, hm⟩ := d4_norm_sq_even _ ((checkerboardColor_eq_iff h.1).mp he)
  have hpos := norm_pos_iff.mpr h.2.1
  have hlt := h.2.2
  have hmpos : (0 : ℝ) < m := by nlinarith
  have hmone : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hmpos.ne')
  have hmone' : (1 : ℝ) ≤ m := by exact_mod_cast hmone
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem checkerboardColor_ne_of_edge {A : Set V} (hA : A ⊆ shortDualD4)
    {x y : V} (h : Edge A x y) : checkerboardColor x ≠ checkerboardColor y := by
  rcases h with hxy | hyx
  · exact checkerboardColor_ne_of_sub_mem (hA hxy)
  · exact (checkerboardColor_ne_of_sub_mem (hA hyx)).symm

/-- A measurable four-coloring of the full translation graph of short
nonzero reciprocal shifts. -/
theorem exists_measurable_coloring_shortDualD4 :
    ∃ c : V → Fin 4, Measurable c ∧ ∀ x y, Edge shortDualD4 x y → c x ≠ c y :=
  ⟨checkerboardColor, measurable_checkerboardColor,
    fun _ _ => checkerboardColor_ne_of_edge (Set.Subset.refl _)⟩

theorem checkerboard_annulus_subset_shortDualD4 {β : ℝ} (hβ : 0 < β) :
    spectrum checkerboard ∩ annulus β ⊆ shortDualD4 := by
  intro x hx
  exact ⟨spectrum_checkerboard_subset_dualD4 hx.1, norm_pos_iff.mp (hβ.trans hx.2.1), hx.2.2⟩

theorem checkerboard_unitShifts_subset_shortDualD4 :
    unitShifts checkerboard ⊆ shortDualD4 := by
  intro x hx
  exact ⟨spectrum_checkerboard_subset_dualD4 hx.1,
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hx.2.1), hx.2.2⟩

/-- The same coloring works for every strictly positive inner radius. -/
theorem exists_measurable_coloring_checkerboard_annulus {β : ℝ} (hβ : 0 < β) :
    ∃ c : V → Fin 4, Measurable c ∧
      ∀ x y, Edge (spectrum checkerboard ∩ annulus β) x y → c x ≠ c y :=
  ⟨checkerboardColor, measurable_checkerboardColor,
    fun _ _ => checkerboardColor_ne_of_edge (checkerboard_annulus_subset_shortDualD4 hβ)⟩

/-- The unit sphere is included in the shift set for rigidity. -/
theorem exists_measurable_coloring_checkerboard_unitShifts :
    ∃ c : V → Fin 4, Measurable c ∧ ∀ x y, Edge (unitShifts checkerboard) x y → c x ≠ c y :=
  ⟨checkerboardColor, measurable_checkerboardColor,
    fun _ _ => checkerboardColor_ne_of_edge checkerboard_unitShifts_subset_shortDualD4⟩

end Annular
