-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.RankSlice
public import Projected.RankGeometry
public import Projected.RankWave

/-!
# The sequence lemma by successive projections
Version 1.00. Part V, Section 1. All finite ranks are allowed. The
inequality is tested separately on each Gram–Schmidt length to avoid
a nonempty-index assumption in the induction.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps FourierGaps.Line
open scoped InnerProductSpace Classical

set_option autoImplicit false

namespace Rank
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {b : Fin n → E} {d : Fin n → ℝ} {R : ℝ} {A : (Fin n → ℤ) → ℂ}

theorem Gap.character (h : Gap b R A) (hs : Steps n b d)
    (hu : ∀ z, ‖A z‖ = 1) (hr : ∀ i, (∑ j, d j) / 4 - 3/16 * d i < R) :
    Character A := by
  induction n generalizing R with
  | zero =>
    refine ⟨0,fun i => Fin.elim0 i,fun k => ?_⟩
    rw [Subsingleton.elim k 0]
    simp [Mode]
  | succ n ih =>
    have ht := hs
    rw [Steps] at ht
    have hl (m : ℤ) : Character (fun k => A (cons m k)) := by
      have hg := h.slice (r := R - d 0 / 4) (fun _ hnear t => hs.lift hnear t) m
      apply ih hg ht.2.2 (fun _ => hu _)
      intro i
      have h' := hr i.succ
      rw [Fin.sum_univ_succ] at h'
      linarith only [h']
    unfold Character at hl
    choose η hη he using hl
    apply assemble η hη hu he
    intro s hcan
    obtain ⟨a,ha⟩ := hs.quarter (hr 0) s
    exact ⟨a,fun t hw => ha t (h.label_wave hu η hη he s hcan t hw)⟩

/-- Formula (10). The argument R is the squared exclusion radius. -/
theorem Gap.character_of_min [Nonempty (Fin n)] (h : Gap b R A)
    (hs : Steps n b d) (hu : ∀ z, ‖A z‖ = 1)
    (hr : (∑ i, d i) / 4 - 3/16 * Finset.univ.inf' Finset.univ_nonempty d < R) :
    Character A := by
  apply h.character hs hu
  intro i
  have hv := Finset.inf'_le d (Finset.mem_univ i)
  linarith only [hr,hv]

end Rank

end Projected
