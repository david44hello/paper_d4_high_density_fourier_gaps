-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.PlaneAtoms
public import Projected.PairDual
public import Projected.PlaneTransport
public import Projected.PairCommon

/-!
# Choosing short reciprocal generators in all fibers
Version 1.00. Apply the planar box bound at a common covolume and transfer generators by simultaneous occurrence.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps
open scoped InnerProductSpace Matrix

def planeC (a : Pair) : ℝ := Real.sqrt (1-area a^2)

def shortBound (a : Pair) : ℝ := Box.B (planeC a) (area a)

theorem area_sq_det {a : Pair} (hi : LinearIndependent ℝ a) :
    ‖a 0‖^2 * ‖a 1‖^2 - ⟪a 0,a 1⟫_ℝ^2 = area a ^ 2 := by
  have hp := area_pos_iff.mpr hi
  unfold area at *
  exact (Real.sq_sqrt (Real.sqrt_pos.mp hp).le).symm

theorem planeC_bounds {a : Pair} (hl : 3/4 ≤ area a ^ 2) (hu : area a ≤ 1) :
    0 ≤ planeC a ∧ planeC a ≤ 1/2 ∧ area a ^ 2 = 1 - planeC a ^ 2 := by
  have hp : 0 ≤ area a := Real.sqrt_nonneg _
  have hn : 0 ≤ planeC a := Real.sqrt_nonneg _
  have hs : planeC a ^ 2 = 1 - area a ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hp hu))
  exact ⟨hn,by nlinarith,by linarith⟩

theorem short_generators {a b : Pair}
    (ha : LinearIndependent ℝ a) (hb : InPlane a b)
    (hv : (area b)⁻¹ = 1/(2*area a))
    (hmin : ∀ y ∈ planeDual a b, y ≠ 0 → planeRadiusSq a ≤ ‖y‖^2) :
    ∃ d : Pair, InPlane a d ∧ area d = 1/(2*area a) ∧
      Set.range (shift₂ d) = planeDual a b ∧ ∀ i, ‖d i‖^2 ≤ shortBound a := by
  obtain ⟨d,hd,hvol,_,hr⟩ := exists_pair_dual ha hb
  have hm : 0 < planeRadiusSq a := by linarith [planeRadius_lower a]
  have hlength (z : Label) (hz : z ≠ 0) : Real.sqrt (planeRadiusSq a) ≤ ‖shift₂ d z‖ := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨norm_nonneg _, hmin _ (hr ▸ Set.mem_range_self z) (shift₂_ne_zero hd.1 hz)⟩
  obtain ⟨e,harea,he,hl,h₀,h₁⟩ := exists_reduced_pair hd.1 (Real.sqrt_pos.mpr hm) hlength
  have hei : LinearIndependent ℝ e := area_pos_iff.mp (harea.symm ▸ area_pos_iff.mpr hd.1)
  have heq := he.trans hr
  have harea' : area e = 1/(2*area a) := by
    rw [harea,← hv]
    exact eq_inv_of_mul_eq_one_left hvol
  refine ⟨e, ⟨hei, fun i => (show e i ∈ planeDual a b by
    rw [← heq]; exact mem_range_shift₂ e i).1⟩, harea', heq, ?_⟩
  have hc : 0 ≤ planeC a := Real.sqrt_nonneg _
  have hmin' (i : Fin 2) : Box.m (planeC a) ≤ ‖e i‖^2 := by
    rw [Box.m_eq hc]
    exact ((Real.sqrt_le_iff).mp (hl i)).2
  have hdet := area_sq_det hei
  rw [harea'] at hdet
  rcases le_total (‖e 0‖^2) (‖e 1‖^2) with h|h
  · obtain ⟨hu,hw⟩ := Box.basis_lengths_le_B hc (hmin' 0) h h₀ hdet
    intro i
    fin_cases i
    · exact hu
    · exact hw
  · rw [mul_comm (‖e 0‖^2)] at hdet
    obtain ⟨hw,hu⟩ := Box.basis_lengths_le_B hc (hmin' 1) h h₁ hdet
    intro i
    fin_cases i
    · exact hu
    · exact hw

theorem common_of_short_atoms {a : Pair} (ha : LinearIndependent ℝ a)
    {b : Label → Pair} (hb : ∀ z, InPlane a (b z))
    (hv : ∀ z, (area (b z))⁻¹ = 1/(2*area a))
    (hmin : ∀ z, ∀ y ∈ planeDual a (b z), y ≠ 0 → planeRadiusSq a ≤ ‖y‖^2)
    (p : Label → E4)
    (hbox : ∀ y, horizontal a y → y ≠ 0 → ‖y‖^2 ≤ shortBound a → ArcBox (atomValue b a p y)) :
    ∃ d : Pair, InPlane a d ∧ area a * area d = 1/2 ∧
      (∀ z, Set.range (shift₂ d) = planeDual a (b z)) ∧
      ∀ i, ArcBox (fun z => phase4 (-(d i)) (p z)) := by
  choose d hd hdv hr hs using fun z => short_generators ha (hb z) (hv z) (hmin z)
  have hp := area_pos_iff.mpr ha
  have ha' (z : Label) (i : Fin 2) : ArcBox (atomValue b a p (d z i)) :=
    hbox _ ((hd z).2 i) ((hd z).1.ne_zero i) (hs z i)
  have hm (z : Label) (i : Fin 2) : d z i ∈ planeDual a (b z) := by
    rw [← hr z]
    exact mem_range_shift₂ _ _
  have hint (i j : Label) (k l : Fin 2) :
      ∃ w, d i k ∈ Set.range (shift₂ (d w)) ∧ d j l ∈ Set.range (shift₂ (d w)) := by
    obtain ⟨w,hw,hw'⟩ := atom_intersection (ha' i k) (ha' j l) i j (hm i k) (hm j l)
    exact ⟨w,by rw [hr]; exact hw,by rw [hr]; exact hw'⟩
  have he (z : Label) := (pair_common_lattice ha hd (by positivity : 0 < 1/(2*area a))
    hdv hint 0 z).trans (hr z)
  refine ⟨d 0,hd 0,by rw [hdv]; field_simp,he,fun i => ?_⟩
  have hmem (z : Label) : d 0 i ∈ planeDual a (b z) := by
    rw [← he z]
    exact mem_range_shift₂ _ _
  have heq : atomValue b a p (d 0 i) = fun z => phase4 (-(d 0 i)) (p z) := by
    funext z
    exact ite_eq_left (hmem z)
  exact heq ▸ ha' 0 i

end Projected
