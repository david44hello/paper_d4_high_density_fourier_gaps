-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.PlaneGap
public import Projected.CosetLimit
public import Projected.FiberFull

/-!
# Following planar labels through a change of basis
Version 1.00. Coordinates and fibers under translation, lattice reduction and passage to a nonempty limit.
-/
@[expose] public section
noncomputable section
namespace Projected

open FourierGaps D4GaussianOptimality Filter
open scoped InnerProductSpace Topology Classical

variable {X : Config} {a b : Pair} {p : E4} {f : X.Site → Label}

theorem Coordinates.same (hf : Coordinates X a p f) (i j : X.Site) :
    sameFiber a (X.pos i) (X.pos j) ↔ f i = f j := by
  have he (k : Fin 2) : ⟪a k,X.pos i-X.pos j⟫_ℝ =
      ⟪a k,X.pos i-p⟫_ℝ - ⟪a k,X.pos j-p⟫_ℝ := by
    rw [← inner_sub_right,sub_sub_sub_cancel_right]
  constructor
  · intro h
    apply Prod.ext
    · have hr := h 0
      rw [he, (hf i).1, (hf j).1, sub_eq_zero] at hr
      exact Int.cast_injective (α := ℝ) hr
    · have hr := h 1
      rw [he, (hf i).2, (hf j).2, sub_eq_zero] at hr
      exact Int.cast_injective (α := ℝ) hr
  intro h k
  rw [he]
  fin_cases k
  · change ⟪a 0,X.pos i-p⟫_ℝ - ⟪a 0,X.pos j-p⟫_ℝ = 0
    rw [(hf i).1, (hf j).1, h, sub_self]
  · change ⟪a 1,X.pos i-p⟫_ℝ - ⟪a 1,X.pos j-p⟫_ℝ = 0
    rw [(hf i).2, (hf j).2, h, sub_self]

theorem Coordinates.fiber_eq (hf : Coordinates X a p f) (i : X.Site) :
    {j | f j = f i} = fiberAt X a (X.pos i) :=
  Set.ext fun j => (hf.same j i).symm

theorem coordinates_of_integral (ha : ∀ k, IntegralOn X (a k)) (j : X.Site) :
    ∃ f, Coordinates X a (X.pos j) f := by
  choose m hm using fun i => ha 0 i j
  choose n hn using fun i => ha 1 i j
  exact ⟨fun i => (m i,n i),fun i => ⟨hm i, hn i⟩⟩

theorem horizontal_of_range (hr : Set.range (shift₂ b) ⊆ Set.range (shift₂ a))
    {w : E4} (hw : horizontal a w) : horizontal b w := by
  intro k
  obtain ⟨m,he⟩ := hr (mem_range_shift₂ b k)
  rw [← he]
  simp [shift₂,inner_add_left,real_inner_smul_left,hw 0,hw 1]

theorem BravaisFibers.of_coords (hf : Coordinates X a p f)
    (hb : ∀ z, FiberAllowed X {i | f i = z} a false 0) : BravaisFibers X a := by
  intro y
  rcases (fiberAt X a y).eq_empty_or_nonempty with h|⟨j,hj⟩
  · exact Or.inl h
  have hsame : fiberAt X a y = {i | f i = f j} := by
    ext i
    change sameFiber a (X.pos i) y ↔ f i = f j
    rw [← hf.same]
    constructor
    · exact fun hi => hi.sub hj
    · intro hi
      change sameFiber a (X.pos j) y at hj
      intro k
      rw [← sub_add_sub_cancel (X.pos i) (X.pos j) y,inner_add_right,hi k,hj k,add_zero]
  rw [hsame]
  rcases hb (f j) with he|hc|⟨h,_⟩
  · exact Or.inl he
  · exact Or.inr hc
  · contradiction

theorem BravaisFibers.transport (h : BravaisFibers X a) (s : E4)
    (hr : Set.range (shift₂ b) = Set.range (shift₂ a)) :
    BravaisFibers (X.translate s) b := by
  intro y
  have he : fiberAt (X.translate s) b y = fiberAt X a (y-s) := by
    ext i
    change horizontal b (X.pos i + s - y) ↔ horizontal a (X.pos i - (y-s))
    rw [show X.pos i + s - y = X.pos i - (y-s) by abel]
    exact ⟨horizontal_of_range hr.symm.subset, horizontal_of_range hr.subset⟩
  rcases h (y-s) with hz|⟨d,hi,ho,z,e,hz⟩
  · exact Or.inl (he.trans hz)
  right
  rw [he]
  refine ⟨d,hi,fun k => horizontal_of_range hr.subset (ho k),z+s,e,fun w => ?_⟩
  change X.pos (e w).val + s = _
  rw [hz,add_right_comm]

theorem initial_planes {σ : ℝ} (h : Planes false σ X) :
    ∃ a : Pair, LinearIndependent ℝ a ∧ area a ≤ 1+σ ∧
      (∀ k, IntegralOn X (a k)) ∧ BravaisFibers X a := by
  obtain ⟨a,p,f,ha,hu,hf,hb⟩ := h
  refine ⟨a,ha,hu,integralOn_of_plane_coords hf,BravaisFibers.of_coords hf ?_⟩
  intro z
  rcases hb z with he|hc|⟨h,_⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl hc)
  · contradiction

theorem limiting_full (hg : X.UnitGap) (ha : LinearIndependent ℝ a) (hu : area a ≤ 1)
    (hf : Coordinates X a p f) (z : Label) :
    FullFiber X {i | f i = z} a ∧ Nonempty {i // f i = z} := by
  have hp := area_pos_iff.mpr ha
  exact (plane_disk_gap hg ha hu hf z).fullFiber_and_nonempty (by positivity)
    (by linarith [planeRadius_lower a]) ha

end Projected
