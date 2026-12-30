-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Packing

/-!
# Packing shifted boxes in a rectangular period

Place the retained boxes in a row along the first coordinate. Each box
occupies the lower part of a padded cell in every coordinate. For a test
vanishing at and beyond the dilated padding width, only pairs from the
same box in the same period contribute. The occurrence labels are kept
throughout, including when positions coincide.
-/

@[expose] public section
noncomputable section
namespace Annular.Grid

open D4GaussianOptimality FourierGaps MeasureTheory
open scoped Classical

namespace PaddedRow

/-! ## Rectangular periods -/

/-- The period vectors for an axis-aligned rectangle with side lengths `w`. -/
def basis (w : Fin 4 → ℝ) (i : Fin 4) : V :=
  WithLp.toLp 2 fun k => if k = i then w k else 0

private theorem combination_apply (w c : Fin 4 → ℝ) (k : Fin 4) :
    (∑ i, c i • basis w i) k = c k * w k := by
  simp [WithLp.ofLp_sum, Finset.sum_apply, basis, mul_ite]

variable {w : Fin 4 → ℝ} {m : ℕ}

theorem independent (hw : ∀ k, 0 < w k) : LinearIndependent ℝ (basis w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hk := combination_apply w c k
  rw [hc, PiLp.zero_apply] at hk
  exact (mul_eq_zero.mp hk.symm).resolve_right (hw k).ne'

theorem shift_apply (w : Fin 4 → ℝ) (n : Label) (k : Fin 4) :
    latticeShift (basis w) n k = (n k : ℝ) * w k :=
  combination_apply w (fun i => (n i : ℝ)) k

/-- Each translate meeting a fixed ball has bounded integer coordinates. -/
private theorem finite_translates (hw : ∀ k, 0 < w k) (p : V) (r : ℝ) :
    {n : Label | ‖p + latticeShift (basis w) n‖ < r}.Finite := by
  let B (k : Fin 4) : ℤ := ⌈(r + ‖p‖) / w k⌉
  refine (Fintype.piFinset fun k => Finset.Icc (-B k) (B k)).finite_toSet.subset ?_
  intro n hn
  have h : ‖latticeShift (basis w) n‖ < r + ‖p‖ := by
    simpa only [add_sub_cancel_left] using
      (norm_sub_le (p + latticeShift (basis w) n) p).trans_lt (add_lt_add_left hn ‖p‖)
  refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr (abs_le.mp ?_)
  have hk : |(n k : ℝ)| * w k < r + ‖p‖ := by
    simpa only [Real.norm_eq_abs, shift_apply, abs_mul, abs_of_pos (hw k)] using
      (PiLp.norm_apply_le (latticeShift (basis w) n) k).trans_lt h
  have hB : |(n k : ℝ)| ≤ (B k : ℝ) :=
    ((lt_div_iff₀ (hw k)).mpr hk).le.trans (Int.le_ceil _)
  exact_mod_cast hB

/-- The labels of a rectangular periodic configuration record both the motif
occurrence and the integer period translate. -/
def config (hw : ∀ k, 0 < w k) (p : Fin m → V) : Config where
  Site := Fin m × Label
  pos j := p j.1 + latticeShift (basis w) j.2
  finite r := by
    have h (i : Fin m) := (finite_translates hw (p i) r).image (Prod.mk i)
    refine (Set.finite_iUnion h).subset ?_
    rintro ⟨i, n⟩ hn
    exact Set.mem_iUnion.mpr ⟨i, n, hn, rfl⟩

def presentation (hw : ∀ k, 0 < w k) (p : Fin m → V) : Presentation (config hw p) where
  basis := basis w
  size := m
  motif := p
  label := Equiv.refl _
  independent := independent hw
  sites _ _ := rfl

/-- The first side spans the entire row, and each other side spans one cell. -/
def sides (M : ℕ) (a : ℝ) (k : Fin 4) : ℝ :=
  a * (if k = 0 then (M : ℝ) else 1)

theorem sides_pos {M : ℕ} {a : ℝ} (hM : 0 < M) (ha : 0 < a) (k : Fin 4) :
    0 < sides M a k := by
  unfold sides
  split <;> positivity

theorem volume_row (M : ℕ) {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    volume.real (latticeFundDomain (basis (sides M (d * t)))) =
      d ^ 4 * (M * t ^ 4) := by
  have hdiag (w : Fin 4 → ℝ) : latticeMatrix (basis w) = Matrix.diagonal w := rfl
  rw [volume_real_latticeFundDomain, hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
  simp [sides, abs_of_pos hd, abs_of_pos ht]
  ring

/-! ## The geometry of padded cells -/

variable {M L s : ℕ} {b d : ℝ}

/-- Integer coordinates of the cell occupied by box `j` in period `n`. -/
def cell (j : Fin M) (n : Label) : Label :=
  fun k => if k = 0 then (j.val : ℤ) + n k * M else n k

/-- Taking the first coordinate modulo the row length recovers the box. -/
theorem cell_eq {i j : Fin M} {n : Label} (h : cell j n = cell i 0) : j = i ∧ n = 0 := by
  have h0 : (j.val : ℤ) + n 0 * M = i.val := by simpa [cell] using congrFun h 0
  have hji : j = i := by
    have hm := congrArg (fun z : ℤ => z % M) h0
    rw [Int.add_mul_emod_self_right, ← Int.natCast_emod, ← Int.natCast_emod,
      Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt i.isLt] at hm
    exact Fin.ext (by exact_mod_cast hm)
  subst j
  refine ⟨rfl, ?_⟩
  funext k
  by_cases hk : k = 0
  · subst k
    simpa [i.pos.ne'] using h0
  · simpa [cell, hk] using congrFun h k

/-- The shifted half-open cube has local coordinates in `[0,L)`. -/
theorem piece_bounds (hL : 0 < L) (s : ℕ) (x : V) (k : Fin 4) :
    0 ≤ piece L s x k ∧ piece L s x k < L := by
  have h : 0 < (L : ℝ) := by exact_mod_cast hL
  have he : ⌊(x k + s) / L⌋ = label L s x k := rfl
  obtain ⟨hl, hu⟩ := Int.floor_eq_iff.mp he
  simp only [piece, WithLp.ofLp_toLp]
  constructor
  · linarith only [(le_div_iff₀ h).mp hl]
  · linarith only [(div_lt_iff₀ h).mp hu]

/-- Place the local coordinates in a padded cell and dilate the whole array. -/
def place (L s : ℕ) (b d : ℝ) (x : V) (q : Label) : V :=
  d • (piece L s x + WithLp.toLp 2 fun k => (q k : ℝ) * (L + b))

theorem translate_place (L s : ℕ) (b d : ℝ) (x : V) (j : Fin M) (n : Label) :
    place L s b d x (cell j 0) + latticeShift (basis (sides M (d * (L + b)))) n =
      place L s b d x (cell j n) := by
  ext k
  rw [PiLp.add_apply, shift_apply]
  by_cases hk : k = 0 <;> simp [place, cell, sides, hk] <;> ring

theorem sub_place {x y : V} (h : label L s y = label L s x) (b d : ℝ) (q : Label) :
    place L s b d y q - place L s b d x q = d • (y - x) := by
  rw [place, place, ← smul_sub, add_sub_add_right_eq_sub]
  congr 1
  ext k
  simp [piece, h]

/-- A short difference along a coordinate forces the same integer cell index. -/
private theorem coordinate_eq {u v t : ℝ} {i j : ℤ}
    (hu : 0 ≤ u ∧ u < t) (hv : 0 ≤ v ∧ v < t) (hb : 0 < b) (hd : 0 < d)
    (h : |d * (u + i * (t + b)) - d * (v + j * (t + b))| < d * b) :
    i = j := by
  rw [← mul_sub, abs_mul, abs_of_pos hd] at h
  obtain ⟨hl, hr⟩ := abs_lt.mp (lt_of_mul_lt_mul_left h hd.le)
  have ht : 0 ≤ t + b := (add_pos (hu.1.trans_lt hu.2) hb).le
  rcases lt_trichotomy i j with hij | hij | hij
  · have hstep : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
    linarith only [hl, hu.2, hv.1, mul_le_mul_of_nonneg_right hstep ht]
  · exact hij
  · have hstep : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
    linarith only [hr, hv.2, hu.1, mul_le_mul_of_nonneg_right hstep ht]

theorem cell_eq_of_close (hL : 0 < L) (hb : 0 < b) (hd : 0 < d)
    {x y : V} {p q : Label}
    (h : ‖place L s b d y q - place L s b d x p‖ < d * b) : q = p := by
  funext k
  apply coordinate_eq (piece_bounds hL s y k) (piece_bounds hL s x k) hb hd
  simpa only [place, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul, WithLp.ofLp_toLp, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (place L s b d y q - place L s b d x p) k).trans_lt h

/-! ## Short tests on full periodic rows -/

/-- The contribution of a full periodic row is a finite sum over the
original occurrences in its box, including the starting occurrence. -/
theorem row_hasSum (hL : 0 < L) (hb : 0 < b) (hd : 0 < d)
    (x : Fin m → V) (a : Fin m → Fin M)
    (ha : ∀ j i, a j = a i ↔ label L s (x j) = label L s (x i))
    (f : V → ℝ) (hf : ∀ z, d * b ≤ ‖z‖ → f z = 0) (i : Fin m) :
    HasSum (fun p : Fin m × Label =>
      f (place L s b d (x p.1) (cell (a p.1) 0) +
        latticeShift (basis (sides M (d * (L + b)))) p.2 -
        place L s b d (x i) (cell (a i) 0)))
      (∑ j, if label L s (x j) = label L s (x i)
        then f (d • (x j - x i)) else 0) := by
  have hinj : Function.Injective (fun j : Fin m => (j, (0 : Label))) :=
    fun _ _ h => congrArg Prod.fst h
  refine (hinj.hasSum_iff ?_).mp ?_
  · rintro ⟨j, n⟩ hn
    rw [translate_place]
    apply hf
    refine le_of_not_gt fun h => hn ⟨j, ?_⟩
    exact Prod.ext rfl (cell_eq (cell_eq_of_close hL hb hd h)).2.symm
  · refine (hasSum_fintype (fun j => if label L s (x j) = label L s (x i)
        then f (d • (x j - x i)) else 0)).congr_fun ?_
    intro j
    simp only [Function.comp_apply, translate_place]
    split
    · rename_i h
      rw [(ha j i).mpr h, sub_place h]
    · rename_i h
      exact hf _ (le_of_not_gt fun hc => h ((ha j i).mp
        (cell_eq (cell_eq_of_close hL hb hd hc)).1))

/-- Relabelling the finite occurrences preserves their sum with multiplicity. -/
theorem sum_window {α : Type} (W : Finset α) (e : Fin W.card ≃ W) (g : α → ℝ) :
    ∑ i, g (e i) = ∑ i ∈ W, g i :=
  (e.sum_comp fun j => g j.val).trans (Finset.sum_coe_sort W g)

end PaddedRow

open PaddedRow

/-- The padded row realizes the retained pair average on every short test
and has centered half-density at the prescribed dilation. -/
theorem pack : Pack := by
  intro X r L s S b d hW hL hb hd hS hvol
  let W := X.window r
  let e : Fin W.card ≃ W := W.equivFin.symm
  let x (i : Fin W.card) := X.pos (e i)
  let box (i : Fin W.card) : S := ⟨label L s (x i), hS _ (e i).property⟩
  let a (i : Fin W.card) := S.equivFin (box i)
  have ha (j i : Fin W.card) : a j = a i ↔ label L s (x j) = label L s (x i) :=
    S.equivFin.injective.eq_iff.trans Subtype.ext_iff
  have hw : ∀ k, 0 < sides S.card (d * (L + b)) k := by
    obtain ⟨i, hi⟩ := hW
    exact sides_pos (Finset.card_pos.mpr ⟨_, hS i hi⟩) (by positivity)
  let p (i : Fin W.card) := place L s b d (x i) (cell (a i) 0)
  let Y := config hw p
  let P : Presentation Y := presentation hw p
  refine ⟨Y, P, periodic_halfDensity P ?_, rfl, ?_⟩
  · change (W.card : ℝ) / volume.real (latticeFundDomain
      (basis (sides S.card (d * (L + b))))) = 1 / 2
    have hn : (W.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hW).ne'
    rw [volume_row S.card hd (by positivity), hvol]
    field_simp
    rfl
  · intro f hf
    let g (i j : X.Site) := if label L s (X.pos j) = label L s (X.pos i)
      then f (d • (X.pos j - X.pos i)) else 0
    have hs (i : Fin W.card) : HasSum (fun j : Y.Site => f (Y.pos j - P.motif i))
        (∑ j, g (e i) (e j)) :=
      row_hasSum hL hb hd x a ha f hf i
    have hsum (i : Fin P.size) := (hs i).summable
    refine ⟨Periodic.integrable_rows P hsum, ?_⟩
    rw [Periodic.integral_rows P hsum, Presentation.rows, kept]
    refine congrArg ((W.card : ℝ)⁻¹ * ·) ?_
    calc
      _ = ∑ i : Fin W.card, ∑ j ∈ W, g (e i) j :=
        Finset.sum_congr rfl fun i _ => (hs i).tsum_eq.trans (sum_window W e (g (e i)))
      _ = _ := sum_window W e fun i => ∑ j ∈ W, g i j

end Annular.Grid
