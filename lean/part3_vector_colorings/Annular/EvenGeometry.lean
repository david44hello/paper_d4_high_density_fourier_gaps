-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# Even distances and the group of differences

The group is based at one occurrence. Integrality and evenness do not require any
density assumption. In particular the discrete topology is available before proving
that the real span is the whole space.
-/

@[expose] public section
noncomputable section

namespace Annular

open FourierGaps Real
open scoped InnerProductSpace

/-- The condition is imposed on distinct labels, so it excludes multiplicity. -/
def EvenDistances (X : Config) : Prop :=
  ∀ i j : X.Site, i ≠ j → Shell (‖X.pos i - X.pos j‖ ^ 2)

/-- The additive group generated after translating the occurrence `o` to the origin,
viewed as an integer submodule. -/
def siteSpan (X : Config) (o : X.Site) : Submodule ℤ V :=
  (AddSubgroup.closure (Set.range fun i => X.pos i - X.pos o)).toIntSubmodule

variable {X : Config}

theorem sub_base_mem (o i : X.Site) : X.pos i - X.pos o ∈ siteSpan X o :=
  AddSubgroup.subset_closure (Set.mem_range_self i)

theorem sub_mem_siteSpan (o i j : X.Site) : X.pos i - X.pos j ∈ siteSpan X o := by
  simpa using (siteSpan X o).sub_mem (sub_base_mem o i) (sub_base_mem o j)

namespace EvenDistances

theorem injective (h : EvenDistances X) : Function.Injective X.pos := by
  intro i j he
  by_contra hij
  obtain ⟨n, hn, heq⟩ := h i j hij
  rw [he, sub_self, norm_zero] at heq
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  linarith

theorem sub_sq (h : EvenDistances X) (i j : X.Site) :
    ∃ n : ℤ, ‖X.pos i - X.pos j‖ ^ 2 = 2 * n := by
  by_cases hij : i = j
  · exact ⟨0, by simp [hij]⟩
  obtain ⟨n, _, heq⟩ := h i j hij
  exact ⟨n, by simpa using heq⟩

/-- Polarization at the chosen origin. -/
theorem inner_sub (h : EvenDistances X) (o i j : X.Site) :
    ∃ m : ℤ, ⟪X.pos i - X.pos o, X.pos j - X.pos o⟫_ℝ = m := by
  obtain ⟨a, ha⟩ := h.sub_sq i o
  obtain ⟨b, hb⟩ := h.sub_sq j o
  obtain ⟨c, hc⟩ := h.sub_sq i j
  have hp := norm_sub_sq_real (X.pos i - X.pos o) (X.pos j - X.pos o)
  rw [sub_sub_sub_cancel_right, ha, hb, hc] at hp
  exact ⟨a + b - c, by push_cast; linarith⟩

/-- All pairings in the generated group are integral. -/
theorem integral_inner (h : EvenDistances X) (o : X.Site) {x y : V}
    (hx : x ∈ siteSpan X o) (hy : y ∈ siteSpan X o) : ∃ m : ℤ, ⟪x, y⟫_ℝ = m := by
  refine AddSubgroup.closure_induction₂
    (k := Set.range fun i => X.pos i - X.pos o)
    (p := fun x y _ _ => ∃ m : ℤ, ⟪x, y⟫_ℝ = m) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact h.inner_sub o i j
  · exact fun _ _ => ⟨0, by simp⟩
  · exact fun _ _ => ⟨0, by simp⟩
  · rintro x y z _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [inner_add_left, ha, hb, Int.cast_add]⟩
  · rintro x y z _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [inner_add_right, ha, hb, Int.cast_add]⟩
  · rintro x y _ _ ⟨a, ha⟩
    exact ⟨-a, by rw [inner_neg_left, ha, Int.cast_neg]⟩
  · rintro x y _ _ ⟨a, ha⟩
    exact ⟨-a, by rw [inner_neg_right, ha, Int.cast_neg]⟩

theorem even_sq (h : EvenDistances X) (o : X.Site) {x : V} (hx : x ∈ siteSpan X o) :
    ∃ n : ℤ, ‖x‖ ^ 2 = 2 * n := by
  refine AddSubgroup.closure_induction (k := Set.range fun i => X.pos i - X.pos o)
    (p := fun x _ => ∃ n : ℤ, ‖x‖ ^ 2 = 2 * n) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    exact h.sub_sq i o
  · exact ⟨0, by simp⟩
  · rintro x y hx hy ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨c, hc⟩ := h.integral_inner o hx hy
    exact ⟨a + c + b, by rw [norm_add_sq_real, ha, hb, hc]; push_cast; ring⟩
  · rintro x _ ⟨a, ha⟩
    exact ⟨a, by rw [norm_neg, ha]⟩

theorem shell (h : EvenDistances X) (o : X.Site) {x : V}
    (hx : x ∈ siteSpan X o) (hne : x ≠ 0) : Shell (‖x‖ ^ 2) := by
  obtain ⟨n, hn⟩ := h.even_sq o hx
  have hp : (0 : ℝ) < n := by linarith [pow_pos (norm_pos_iff.mpr hne) 2]
  have hn' : 0 < n := by exact_mod_cast hp
  exact ⟨n.toNat, by omega, by rw [hn, ← Int.cast_natCast, Int.toNat_of_nonneg hn'.le]⟩

theorem minimum (h : EvenDistances X) (o : X.Site) {x : V}
    (hx : x ∈ siteSpan X o) (hne : x ≠ 0) : √2 ≤ ‖x‖ := by
  obtain ⟨n, hn, he⟩ := h.shell o hx hne
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, by linarith⟩

theorem discrete (h : EvenDistances X) (o : X.Site) : DiscreteTopology (siteSpan X o) := by
  apply discreteTopology_of_isOpen_singleton_zero
  have he : ({0} : Set (siteSpan X o)) = Metric.ball 0 (√2) := by
    ext x
    rw [Set.mem_singleton_iff, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro rfl
      rw [norm_zero]
      positivity
    · intro hx
      by_contra hn
      exact (h.minimum o x.property (fun he => hn (Subtype.ext he))).not_gt hx
  rw [he]
  exact Metric.isOpen_ball

end EvenDistances
end Annular
