-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.CommonAtom
public import Projected.SitePhase
public import Projected.FirstRange

/-!
# Independent choices in the indexed planes
Version 1.20. Parts IV and VI. A non-Bravais fiber supplies a common
normal. The affine phase then puts the whole limit on a lattice of lines.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps
open scoped InnerProductSpace Classical

set_option autoImplicit false

variable {X : Config}

theorem Mixed.lines (D : Mixed X) (z : Label) (hb : ¬ Bravais X (D.fiber z) D.a) :
    Lines 1 X := by
  obtain ⟨G⟩ := D.fiber_rows z hb
  have hs : D.Short := D.short_basis z hb G
  have hν : horizontal D.a G.normal := by simpa using G.horizontal_zsmul_normal 1
  have hp : 0 < ‖G.normal‖ := G.norm_normal.symm ▸ G.kpos
  obtain ⟨hk,hk',_⟩ := G.length_bounds D.ha (D.flat z) hb (D.disk z) D.data
  have hu : ‖G.normal‖^2 < 0.537 := by rw [G.norm_normal]; linarith
  obtain ⟨A,r,hr,hbox,hA,he⟩ := D.common_atom hs G.axes hν hp hu (D.detects_normal G hb)
  have hphase := D.site_phase G.axes hν hA hr he
  obtain ⟨t,c,d,ha⟩ := hbox.affine_normal hA hphase
  exact lines_of_affine_normal D.ha D.hu D.coord hν (norm_pos_iff.mp hp) (by nlinarith) ha

theorem mixed_classification (D : Mixed X) : Single X ∨ Lines 1 X := by
  by_cases h : ∀ z, Bravais X (D.fiber z) D.a
  · exact Or.inl (D.all_bravais h)
  · obtain ⟨z,hz⟩ := not_forall.mp h
    exact Or.inr (D.lines z hz)

theorem enlarged_step : ExtendedStep := by
  intro n Y t Z hn hy hv ht hg
  obtain ⟨a,p,f,hi,hu,hr,ho,ha,hf,hb⟩ := mixed_closure n Y t Z hn hy hv ht hg
  exact mixed_classification ⟨a,p,f,hi,hu,hr,ho,ha,hf,hb,ht,hg⟩

/-- Theorem 3. Start with locally finite occurrences of centered open-ball
density 1/2 on parallel planes indexed by a translated planar lattice of
density at most 1 + σ. Each plane independently is empty, carries a single
translated Bravais lattice without repetitions, has a nonzero period of
length at most 4 + σ, or carries arbitrary points on a translated grid of
parallel lines with nonzero normal and indexing density at most (1+√3)/2 + σ.
Directions may vary independently. Some common σ > 0 and absolute ε,a₀ > 0
give energy at least the checkerboard energy after displacements of at most ε
per occurrence for 0 < a ≤ a₀. Equality for a periodic displaced configuration
forces congruence to D₄. -/
theorem theorem_three : MainThree :=
  comparison_three_of_extension enlarged_step

end Projected
