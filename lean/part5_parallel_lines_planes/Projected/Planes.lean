-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.AtomFormula
public import Projected.PlaneClosure
public import Projected.Enumerate
public import Projected.TestLimit

/-!
# Planar Bravais fibers
Version 1.20. Vertical sampling, reciprocal area, short labels and affine phases give the common lattice.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality Filter
open scoped InnerProductSpace Topology Classical

variable {X : Config} {a : Pair} {p : E4} {f : X.Site → Label} {b : Label → Pair}

theorem atom_box_gap (hg : X.UnitGap) (ha : LinearIndependent ℝ a)
    (hf : Coordinates X a p f) (hb : ∀ z, Coset X {i | f i = z} a (b z))
    (j : ∀ z, {i // f i = z})
    (hv : ∀ z, (area (b z))⁻¹ = 1/(2*area a))
    (hmin : ∀ z, ∀ w ∈ planeDual a (b z), w ≠ 0 → planeRadiusSq a ≤ ‖w‖^2)
    {y : E4} (hy : horizontal a y) (hne : y ≠ 0) :
    BoxGap₂ (atomValue b a (fun z => X.pos (j z).val) y) (a 0) (a 1) (1-‖y‖^2) := by
  obtain ⟨u,hu⟩ := axes_exists ha
  let ε (k : ℕ) := min (min ‖y‖ (1/4)) (step k)
  let R (k : ℕ) := ‖y‖^2 + step k
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hne
  have ht (k : ℕ) : ∃ g h, Packet a u y (R k) (ε k) g h :=
    packet_exists ha hu hy (lt_add_of_pos_right _ (step_pos k))
      (lt_min (lt_min hp (by norm_num)) (step_pos k))
  choose g h hP using ht
  let B (n : ℕ) (z : Label) := planarTransform a (b z) u (X.pos (j z).val) (g n) (h n)
  have hR : Tendsto R atTop (𝓝 (‖y‖^2)) := by
    simpa [R] using (tendsto_const_nhds (x := ‖y‖^2)).add step_zero
  have hq : (↑(1/(2*area a) : ℝ) : ℂ) ≠ 0 := by
    have hp' := area_pos_iff.mpr ha
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  refine test_box_gap_limit (Aₙ := B) hg ha hf hu 0 g h
    (fun n => (hP n).compact₁) (fun n => (hP n).compact₂) hR
    (fun n => (hP n).disk)
    (fun n => (hP n).zero ((min_le_left _ _).trans (min_le_left _ _))) hq ?_ ?_ ?_
  · intro n z
    have hh := coset_sum (hb z) hu ha (j z) (g n) (h n)
    rw [hv z] at hh
    simpa only [sub_zero,B] using! hh
  · intro n z
    exact transform_bounded (by linarith [planeRadius_lower a] : 1/4 ≤ planeRadiusSq a) (hP n) ((min_le_left _ _).trans (min_le_right _ _)) (hmin z) _
  · intro z
    obtain ⟨δ,hδ,hiso⟩ := planeDual_isolate (b := b z) ha ⟨(hb z).1,(hb z).2.1⟩ hy
    apply tendsto_const_nhds.congr'
    filter_upwards [step_zero.eventually (gt_mem_nhds hδ)] with n hn
    exact (transform_isolated (hP n) (a := a) (b := b z)
      (fun w hw hdist => hiso _ hw (hdist.trans_le ((min_le_right _ _).trans hn.le))) _).symm

theorem bravais_classification : PlaneClassification := by
  intro X _ hg h
  obtain ⟨a,p,f,ha,hu,hr,ho,hf,hb⟩ := h
  choose b hcos using hb
  have hip (z) : InPlane a (b z) := ⟨(hcos z).1,(hcos z).2.1⟩
  let j (z : Label) := Classical.choice (limiting_full hg ha hu hf z).2
  have hv := fun z => coset_parameters (by linarith [planeRadius_lower a] : 0 < planeRadiusSq a) (hcos z) ha (plane_disk_gap hg ha hu hf z) (j z)
  have hcoe := integralOn_of_plane_coords hf
  have hl := plane_area_lower hg ha hcoe
  obtain ⟨hc,hc',hdet⟩ := planeC_bounds hl hu
  have hmin := gap_minimum hg (ha.ne_zero 0) (hcoe 0)
  let t (z : Label) := X.pos (j z).val
  have hbox (y) (hy : horizontal a y) (hn : y ≠ 0) (hs : ‖y‖^2 ≤ shortBound a) :
      ArcBox (atomValue b a t y) := by
    have he := atom_box_gap hg ha hf hcos j (fun z => (hv z).1) (fun z => (hv z).2) hy hn
    exact he.arcBox (fun z => atomValue_norm z y) hs hc hc' hdet
      (one_le_pow₀ hmin) ho (hr 0) (area_sq_det ha)
  obtain ⟨d,hd,hvol,he,hA⟩ := common_of_short_atoms ha hip
    (fun z => (hv z).1) (fun z => (hv z).2) t hbox
  exact atom_affine ha hd hvol hf (fun z => ⟨j z,rfl⟩)
    (fun z => (hcos z).enumerates ha hd (he z) (j z)) hA

/-- Theorem 1. Start with locally finite occurrences of centered open-ball
density 1/2. Allow arbitrary points on parallel lines indexed by a translated
three-dimensional lattice of density at most (1+√3)/2 + σ, or parallel planes
indexed by a translated planar lattice of density at most 1 + σ. Each plane
is empty or carries a single translated Bravais lattice without repetitions.
One σ > 0 and common positive bounds on displacement and Gaussian parameter
work for both classes. For all parameters in (0,a₀] and all displacements of
at most ε per occurrence, the energy is at least the checkerboard energy.
Equality for a periodic displaced configuration forces congruence to D₄. -/
theorem theorem_one : MainOne :=
  comparison_one_of_classification bravais_classification

end Projected
