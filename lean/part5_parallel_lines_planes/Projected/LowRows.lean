-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Planes

/-!
# Low row frequencies, Part III §5
Version 1.00. Affine row shifts give a transverse lattice to which planar classification applies.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace Matrix

set_option autoImplicit false

variable {X : Config}

/-- Reduce the transverse basis of an exact grid. The unit gap both bounds the
shortest reciprocal vector and forces each label of the reduced grid to occur. -/
theorem Planes.planeSystem (h : Planes false 0 X) (hg : X.UnitGap) : PlaneSystem X := by
  obtain ⟨a, ha, hu, hint, hB⟩ := initial_planes h
  rw [add_zero] at hu
  obtain ⟨c, he, hr, _, h₀, h₁⟩ := exists_reduced_pair ha zero_lt_one
    (fun m hm => gap_minimum hg (shift₂_ne_zero ha hm) (IntegralOn.shift₂ hint m))
  have hc : LinearIndependent ℝ c := area_pos_iff.mp (he.symm ▸ area_pos_iff.mpr ha)
  have hcu : area c ≤ 1 := he.trans_le hu
  have hred : PlanePair.Reduced c := by
    intro k
    fin_cases k
    · exact h₀
    · exact h₁
  have hcint (k) : IntegralOn X (c k) := by
    obtain ⟨m, hm⟩ := hr.subset (mem_range_shift₂ c k)
    rw [← hm]
    exact IntegralOn.shift₂ hint m
  obtain ⟨j⟩ := gap_site hg
  obtain ⟨f, hf⟩ := coordinates_of_integral hcint j
  refine planeSystem_sort hc hcu hred hf ?_
  intro z
  obtain ⟨⟨i, rfl⟩⟩ := (limiting_full hg hc hcu hf z).2
  have heq : {x | f x = f i} = fiberAt X a (X.pos i) := by
    rw [hf.fiber_eq]
    exact Set.ext fun _ =>
      ⟨horizontal_of_range hr.symm.subset, horizontal_of_range hr.subset⟩
  rw [heq]
  rcases hB (X.pos i) with hempty | ⟨u, hi, ho, hs⟩
  · exact absurd hempty (Set.Nonempty.ne_empty ⟨i, sameFiber.refl _ _⟩)
  · exact ⟨u, hi, fun k => horizontal_of_range hr.subset (ho k), hs⟩

variable {a : Pair} {p : E4} {f : X.Site → Label} {d b t₀ s z₀ : ℝ}

/-- Reciprocal basis to the steps with coordinates (d,0) and (s,b). -/
private def rowDual (a : Pair) (d b s : ℝ) : Pair :=
  ![d⁻¹ • (a 0 - (s / b) • a 1), b⁻¹ • a 1]

private theorem rowDual_area (ha : Orthonormal ℝ a) (hd : 0 < d) (hb : 0 < b) :
    area (rowDual a d b s) = 1 / (b * d) := by
  rw [area, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← Real.sqrt_sq (show 0 ≤ 1 / (b * d) by positivity)]
  congr 1
  simp only [rowDual, Matrix.cons_val_zero, Matrix.cons_val_one, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp ha]
  simp
  ring

variable (ha : Orthonormal ℝ a) (hd : 0 < d) (hb : 0 < b) (hu : 1 / (b * d) ≤ 1)
  (hf : ∀ i, ⟪a 0, X.pos i - p⟫_ℝ = d * ((f i).1 : ℝ) + t₀ + s * ((f i).2 : ℝ) ∧
             ⟪a 1, X.pos i - p⟫_ℝ = b * ((f i).2 : ℝ) + z₀)
  (hB : ∀ z, {i | f i = z} = ∅ ∨ Bravais X {i | f i = z} a)

include ha hd hb hf in
private theorem rowDual_coordinates :
    Coordinates X (rowDual a d b s) (p + (t₀ • a 0 + z₀ • a 1)) f := by
  intro i
  obtain ⟨hx, hy⟩ := hf i
  rw [inner_sub_right] at hx hy
  simp only [rowDual, Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_smul_left,
    inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_right]
  simp [orthonormal_iff_ite.mp ha, ha.norm_eq_one]
  rw [sub_eq_iff_eq_add.mp hx, sub_eq_iff_eq_add.mp hy]
  constructor <;> field_simp <;> ring

include ha hd hb hu hf hB

/-- The row and height indices are already integral coordinates in the
reciprocal basis. Empty fibers are allowed at this stage. -/
theorem lowRows_planes : Planes false 0 X := by
  have he := rowDual_area (s := s) ha hd hb
  have hi : LinearIndependent ℝ (rowDual a d b s) := by
    rw [← area_pos_iff, he]
    positivity
  refine ⟨rowDual a d b s, _, f, hi, by simpa only [add_zero, he] using hu,
    rowDual_coordinates ha hd hb hf, ?_⟩
  intro z
  rcases hB z with h | ⟨u, hi, ho, hs⟩
  · exact Or.inl h
  refine Or.inr (Or.inl ⟨u, hi, ?_, hs⟩)
  intro k l
  fin_cases l <;> simp [rowDual, real_inner_smul_left, inner_sub_left, ho k 0, ho k 1]

/-- A unit gap suffices to pass from the affine grid to a reduced plane system. -/
theorem lowRows_planeSystem (hg : X.UnitGap) : PlaneSystem X :=
  (lowRows_planes ha hd hb hu hf hB).planeSystem hg

/-- After the height and shift progressions have been established, the
low-frequency case follows from the planar Bravais classification. -/
theorem lowRows_single (ht : X.TranslationBounded) (hg : X.UnitGap) : Single X :=
  bravais_classification X ht hg (lowRows_planeSystem ha hd hb hu hf hB hg)

end Projected
