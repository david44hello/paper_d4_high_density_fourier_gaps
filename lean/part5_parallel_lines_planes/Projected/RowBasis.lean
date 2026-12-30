-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.PlaneBasis
public import Projected.RowBounds

/-!
# A common reciprocal basis along one row
Version 1.00. Part III, §6. Short generators have intersecting occurrence sets
along the row, so the equal-area lattices agree.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps
open scoped Classical

set_option autoImplicit false

/-- The row bounds on the minimum and covolume put both reciprocal generators
strictly below the cutoff for the middle arc. -/
theorem row_short_generators {a b : Pair} {D : ℝ}
    (ha : LinearIndependent ℝ a) (hb : InPlane a b)
    (hD : 0 < D) (hu : D ≤ 25 / 48) (hv : (area b)⁻¹ = D)
    (hmin : ∀ y ∈ planeDual a b, y ≠ 0 → 0.498 ≤ ‖y‖ ^ 2) :
    ∃ d : Pair, InPlane a d ∧ area d = D ∧
      Set.range (shift₂ d) = planeDual a b ∧ ∀ k, ‖d k‖ ^ 2 < 0.670 := by
  obtain ⟨d, hd, hvol, _, hr⟩ := exists_pair_dual ha hb
  have hlength (z : Label) (hz : z ≠ 0) : Real.sqrt 0.498 ≤ ‖shift₂ d z‖ :=
    Real.sqrt_le_iff.mpr ⟨norm_nonneg _,
      hmin _ (hr ▸ Set.mem_range_self z) (shift₂_ne_zero hd.1 hz)⟩
  obtain ⟨e, harea, he, hl, h₀, h₁⟩ := exists_reduced_pair hd.1 (by positivity) hlength
  have heq := he.trans hr
  have hev : area e = D := harea.trans ((eq_inv_of_mul_eq_one_left hvol).trans hv)
  have hei := area_pos_iff.mp (show 0 < area e by rw [hev]; exact hD)
  have hmem (k : Fin 2) : e k ∈ planeDual a b := heq ▸ mem_range_shift₂ e k
  refine ⟨e, ⟨hei, fun k => (hmem k).1⟩, hev, heq, ?_⟩
  have hm (k : Fin 2) : 0.498 ≤ ‖e k‖ ^ 2 := (Real.sqrt_le_iff.mp (hl k)).2
  have hcut : D ^ 2 / 0.498 + 0.498 / 4 < 0.670 := by
    refine lt_of_le_of_lt ?_ row_basis_bound
    exact add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ hD.le hu 2)
      (by norm_num)) le_rfl
  have hdet := area_sq_det hei
  rw [hev] at hdet
  rw [Fin.forall_fin_two]
  rcases le_total (‖e 0‖ ^ 2) (‖e 1‖ ^ 2) with h | h
  · have hw := (Box.reduced_upper (by norm_num) (hm 0) h h₀ hdet).trans_lt hcut
    exact ⟨h.trans_lt hw, hw⟩
  · rw [mul_comm (‖e 0‖ ^ 2)] at hdet
    have hw := (Box.reduced_upper (by norm_num) (hm 1) h h₁ hdet).trans_lt hcut
    exact ⟨hw, h.trans_lt hw⟩

/-- A middle-arc condition on the short labels of one row gives a single
reciprocal basis for all its fibers, with both phase sequences in the arc. -/
theorem row_common_of_short_atoms {a : Pair} (ha : LinearIndependent ℝ a)
    {b : ℤ → Pair} (hb : ∀ z, InPlane a (b z))
    {D : ℝ} (hD : 0 < D) (hu : D ≤ 25 / 48)
    (hv : ∀ z, (area (b z))⁻¹ = D)
    (hmin : ∀ z, ∀ y ∈ planeDual a (b z), y ≠ 0 → 0.498 ≤ ‖y‖ ^ 2)
    (p : ℤ → E4)
    (harc : ∀ y, horizontal a y → y ≠ 0 → ‖y‖ ^ 2 < 0.670 →
      MiddleArc (fun z => if y ∈ planeDual a (b z) then phase4 (-y) (p z) else 0)) :
    ∃ d : Pair, InPlane a d ∧ area d = D ∧
      (∀ z, Set.range (shift₂ d) = planeDual a (b z)) ∧
      ∀ k, MiddleArc (fun z => phase4 (-(d k)) (p z)) := by
  choose d hd hdv hr hs using fun z => row_short_generators ha (hb z) hD hu (hv z) (hmin z)
  let A (y : E4) (z : ℤ) := if y ∈ planeDual a (b z) then phase4 (-y) (p z) else 0
  have hA (i : ℤ) (k : Fin 2) : MiddleArc (A (d i k)) :=
    harc _ ((hd i).2 k) ((hd i).1.ne_zero k) (hs i k)
  have hocc (y : E4) (z : ℤ) : A y z ≠ 0 ↔ y ∈ Set.range (shift₂ (d z)) := by
    rw [hr z]
    simp [A, phase4_nz]
  have hn (i : ℤ) (k : Fin 2) : A (d i k) i ≠ 0 :=
    (hocc _ _).mpr (mem_range_shift₂ _ _)
  have hint (i j : ℤ) (k l : Fin 2) :
      ∃ w, d i k ∈ Set.range (shift₂ (d w)) ∧ d j l ∈ Set.range (shift₂ (d w)) := by
    obtain ⟨w, hw, hw'⟩ := (hA i k).intersection (hA j l) ⟨i, hn i k⟩ ⟨j, hn j l⟩
    exact ⟨w, (hocc _ _).mp hw, (hocc _ _).mp hw'⟩
  have he (z : ℤ) := (pair_common_lattice ha hd hD hdv hint 0 z).trans (hr z)
  refine ⟨d 0, hd 0, hdv 0, he, fun k => ?_⟩
  have hm (z : ℤ) : d 0 k ∈ planeDual a (b z) := he z ▸ mem_range_shift₂ (d 0) k
  have heq : A (d 0 k) = fun z => phase4 (-(d 0 k)) (p z) :=
    funext fun z => ite_eq_left (hm z)
  exact heq ▸ hA 0 k

end Projected
