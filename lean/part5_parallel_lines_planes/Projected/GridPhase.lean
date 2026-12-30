-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.FiberRows
public import Projected.RowTest
public import Projected.PeriodHeight
public import Projected.ArcPair

/-!
# The first harmonic of a shifted row grid
Version 1.00. Part IV, §§9–10. A pure phase gives a planar lattice. Otherwise
two distinct frequency classes occur, one within a quarter of the origin.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line
open scoped InnerProductSpace Matrix

set_option autoImplicit false

namespace FiberRows
variable {X : Config} {S : Set X.Site} {a : Pair} {q M : ℝ} (G : FiberRows X S a q M)

theorem phase_norm (j : ℤ) : ‖G.phase j‖ = 1 := by
  simp [phase, verticalPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- Lift the character of the negative shifts and absorb its integer corrections
by translating the column labels independently in each row. -/
theorem bravais_of_pure (ha : LinearIndependent ℝ a) (hf : Flat X S a)
    (hp : Line.pure G.phase) : Bravais X S a := by
  have he (j : ℤ) : freq (1 / G.α⁻¹) ((-G.t j : ℝ) : ℂ) = G.phase j := by
    rw [freq, one_div, inv_inv, Complex.ofReal_neg, phase, verticalPhase]
    congr 1
    ring
  obtain ⟨s, hs⟩ := row_shifts_affine (u := fun j => -G.t j) (inv_pos.mpr G.pos)
    (by simpa only [he] using hp)
  choose n hn using hs
  let b : Pair := ![G.α⁻¹ • G.u 0, (-s) • G.u 0 + G.k⁻¹ • G.u 1]
  have hb (i : Fin 2) : horizontal a (b i) := by
    intro j
    fin_cases i <;>
      simp [b, inner_add_right, real_inner_smul_right, G.axes.2 0 j, G.axes.2 1 j]
  have hi : LinearIndependent ℝ b := by
    rw [← area_pos_iff, ← G.axes.abs_det_planeMatrix ha hb, abs_pos, Matrix.det_fin_two]
    simp [b, planeMatrix, inner_add_right, real_inner_smul_right,
      ↓orthonormal_iff_ite.mp G.axes.1, G.pos.ne', G.kpos.ne']
  let e : Label ≃ Label :=
    { toFun := fun z => (z.1 + n z.2, z.2)
      invFun := fun z => (z.1 - n z.2, z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  refine ⟨b, hi, hb, X.pos (G.e (0, 0)).val, e.trans G.e, ?_⟩
  rintro ⟨i, j⟩
  change X.pos (G.e (i + n j, j)).val = _
  rw [← sub_eq_iff_eq_add']
  apply G.axes.hcoords_injOn ha (hf _ _)
  · intro l
    simp [shift₂, inner_add_right, real_inner_smul_right, hb 0 l, hb 1 l]
  funext l
  fin_cases l
  · simp [hcoords, inner_sub_right, G.first, shift₂, b, inner_add_right,
      real_inner_smul_right, ↓orthonormal_iff_ite.mp G.axes.1, div_eq_mul_inv]
    linarith only [hn j]
  · simp [hcoords, inner_sub_right, G.second, shift₂, b, inner_add_right,
      real_inner_smul_right, ↓orthonormal_iff_ite.mp G.axes.1, div_eq_mul_inv]

/-- Integer translates preserve the phase spectrum. -/
theorem phase_wave_sub_int {t : ℝ} (ht : Wave G.phase t) (j : ℤ) :
    Wave G.phase (t - j) := by
  have hf (n : ℤ) : freq (-(j : ℝ)) (n : ℂ) = 1 := by
    unfold freq
    convert Complex.exp_int_mul_two_pi_mul_I (-j * n) using 2
    push_cast
    ring
  simpa only [sub_eq_add_neg, hf, one_mul] using wave_mod (r := -(j : ℝ)) ht

/-- On the first nonzero column, every representative of every phase frequency
lies outside the open disk. No Bravais or flatness assumption is needed. -/
theorem phase_wave_gap (hlt : G.α ^ 2 < M) (hg : DiskGap X S a q M)
    (t : ℝ) (ht : Wave G.phase t) (j : ℤ) :
    M ≤ G.α ^ 2 + (G.k * (t - j)) ^ 2 := by
  -- The orbit index is the row, and the Poisson index runs along the columns.
  have hh : heightGap (fun n : ℤ => G.τ + (n : ℝ) / G.k) G.phase 0
      (Real.sqrt (M - G.α ^ 2)) :=
    hg.period_phase_heightGap (t := G.t) G.axes G.pos ((Equiv.prodComm ℤ ℤ).trans G.e)
      (fun n i => G.first i n) (fun n i => G.second i n) hlt
  have harc : ArcAt (-(1 / 2)) (1 / 2 - Real.sqrt (M - G.α ^ 2) / G.k) G.phase := by
    rw [arcAt_iff_modulation, neg_neg]
    exact height_arc G.phase (fun n => (G.phase_norm n).le) G.k G.τ _ G.kpos hh
  apply le_of_not_gt
  intro h
  have hd : |t - (j : ℝ)| < Real.sqrt (M - G.α ^ 2) / G.k := by
    rw [lt_div_iff₀ G.kpos, mul_comm, ← abs_of_pos G.kpos, ← abs_mul, Real.lt_sqrt
      (abs_nonneg _), sq_abs]
    linarith only [h]
  obtain ⟨hl, hu⟩ := abs_lt.mp hd
  exact harc.2 _ ⟨by linarith only [hl], by linarith only [hu]⟩ (G.phase_wave_sub_int ht j)

variable (ha : LinearIndependent ℝ a) (hf : Flat X S a) (hnb : ¬ Bravais X S a)
include ha hf hnb

/-- Missing the closed central interval would place every frequency in the
open middle half modulo one, forcing a character. -/
theorem exists_phase_wave_quarter :
    ∃ t : ℝ, Wave G.phase t ∧ |t| ≤ 1 / 4 := by
  by_contra! h
  have hm : MiddleArc G.phase := by
    refine ⟨⟨1, fun n => (G.phase_norm n).le⟩, fun t ht => ?_⟩
    have hd (j : ℤ) : 1 / 4 < |t - (j : ℝ)| := h _ (G.phase_wave_sub_int ht j)
    refine ⟨⌊t⌋, ?_, ?_⟩
    · simpa only [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))] using hd ⌊t⌋
    · have hu := hd (⌊t⌋ + 1)
      rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one t))] at hu
      linarith only [hu]
  obtain ⟨s, _, hs⟩ := hm.character G.phase_norm
  exact hnb (G.bravais_of_pure ha hf ⟨s, hs⟩)

/-- The phase spectrum has a representative outside any prescribed class. -/
theorem exists_other_phase_wave (t : ℝ) :
    ∃ s : ℝ, Wave G.phase s ∧ |s| ≤ 1 / 2 ∧ ∀ j : ℤ, s - t ≠ (j : ℝ) := by
  by_contra! h
  apply hnb
  refine G.bravais_of_pure ha hf ⟨t, single_wave G.phase_norm ?_⟩
  intro x hx
  obtain ⟨j, hj⟩ := h _ (G.phase_wave_sub_int hx (round x)) (abs_sub_round x)
  refine ⟨round x + j, ?_⟩
  rw [Int.cast_add, ← hj]
  ring

/-- Two inequivalent normalized frequencies on the first column, as in §10. -/
theorem exists_two_phase_waves :
    ∃ t s : ℝ, Wave G.phase t ∧ |t| ≤ 1 / 4 ∧ Wave G.phase s ∧ |s| ≤ 1 / 2 ∧
      ∀ j : ℤ, s - t ≠ (j : ℝ) := by
  obtain ⟨t, ht, ht'⟩ := G.exists_phase_wave_quarter ha hf hnb
  obtain ⟨s, hs, hs', hne⟩ := G.exists_other_phase_wave ha hf hnb t
  exact ⟨t, s, ht, ht', hs, hs', hne⟩

/-- The central wave bounds the distance of the first column from the origin. -/
theorem alpha_sq_lower (hg : DiskGap X S a q M) : M - G.k ^ 2 / 16 ≤ G.α ^ 2 := by
  rcases lt_or_ge (G.α ^ 2) M with hlt | hle
  · obtain ⟨t, ht, ht'⟩ := G.exists_phase_wave_quarter ha hf hnb
    have hgap := G.phase_wave_gap hlt hg t ht 0
    rw [Int.cast_zero, sub_zero, mul_pow] at hgap
    have hs := pow_le_pow_left₀ (abs_nonneg _) ht' 2
    rw [sq_abs] at hs
    linarith only [hgap, mul_le_mul_of_nonneg_left hs (sq_nonneg G.k)]
  · exact (sub_le_self _ (by positivity)).trans hle

/-- Part IV, §9, (6), with the lower bound on the squared row frequency in `G.low`. -/
theorem length_bounds (hg : DiskGap X S a q M) (hd : DiskData q M) :
    G.k ^ 2 ≤ 4 - 2 * Real.sqrt 3 ∧ 4 - 2 * Real.sqrt 3 < 0.536 ∧
      0.466 < G.α ^ 2 ∧ G.α ^ 2 ≤ 1 / 2 :=
  grid_length_bounds hd.low hd.high hd.density G.low G.high G.density
    (G.alpha_sq_lower ha hf hnb hg)

end FiberRows
end Projected
