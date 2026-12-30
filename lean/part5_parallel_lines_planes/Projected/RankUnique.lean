-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.RankGeometry

/-!
# Uniqueness modulo integers at fixed doubled frequency
Version 1.00. Supplement to Part I, §3. After matching the tails modulo
integers, both first coordinates lie in the same open half-circle.
-/

@[expose] public section
noncomputable section
namespace Projected

set_option autoImplicit false

namespace Rank

private theorem far_of_sub_int {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : Fin n → E} {R : ℝ} {s t : Fin n → ℝ}
    (ht : ¬ Near b R t) (he : ∀ i, ∃ m : ℤ, s i - t i = m) : ¬ Near b R s := by
  choose m hm using he
  rintro ⟨k, hk⟩
  apply ht
  refine ⟨k - m, ?_⟩
  have hv : vector b t (k - m) = vector b s k := by
    unfold vector
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.sub_apply, Int.cast_sub, ← hm i]
    congr 1
    ring
  rwa [hv]

-- An odd doubled difference would put the second point in the excluded quarter.
private theorem unique_in_half {a x y : ℝ}
    (hx : ∀ j : ℤ, 1/4 < |x - a - (j : ℝ)|)
    (hy : ∀ j : ℤ, 1/4 < |y - a - (j : ℝ)|)
    (he : ∃ m : ℤ, 2 * (x - y) = m) : ∃ m : ℤ, x - y = m := by
  obtain ⟨m, hm⟩ := he
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨k, ?_⟩
    push_cast at hm
    linarith only [hm]
  · let j := ⌊x - a⌋
    have hl := hx j
    have hu := hx (j + 1)
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le (x - a)))] at hl
    rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one (x - a)))] at hu
    exfalso
    apply (hy (j - k)).not_ge
    rw [Int.cast_sub]
    push_cast at hm
    exact abs_le.mpr ⟨by linarith only [hl, hm], by linarith only [hu, hm]⟩

/-- Outside the gap, doubling is injective modulo the lattice. -/
theorem Steps.unique_half {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : Fin n → E} {d : Fin n → ℝ} {R : ℝ}
    (h : Steps n b d) (hr : ∀ i, (∑ j, d j) / 4 - 3/16 * d i < R)
    {s t : Fin n → ℝ} (hs : ¬ Near b R s) (ht : ¬ Near b R t)
    (he : ∀ i, ∃ m : ℤ, 2 * (s i - t i) = m) : ∀ i, ∃ m : ℤ, s i - t i = m := by
  induction n generalizing R with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    have hcons (x : Fin (n+1) → ℝ) : cons (x 0) (fun i : Fin n => x i.succ) = x := by
      funext i
      cases i using Fin.cases <;> rfl
    have hdrop (x : Fin (n+1) → ℝ) (hx : ¬ Near b R x) :
        ¬ Near (drop b) (R - d 0 / 4) (fun i => x i.succ) := by
      intro hnear
      apply hx
      rw [← hcons x]
      exact h.lift hnear (x 0)
    have hstep := h
    rw [Steps] at hstep
    have htail : ∀ i : Fin n, ∃ m : ℤ, s i.succ - t i.succ = m := by
      refine ih hstep.2.2 ?_ (hdrop s hs) (hdrop t ht) (fun i => he i.succ)
      intro i
      have hi := hr i.succ
      rw [Fin.sum_univ_succ] at hi
      linarith only [hi]
    intro i
    cases i using Fin.cases with
    | succ j => exact htail j
    | zero =>
      obtain ⟨a, ha⟩ := h.quarter (hr 0) (fun j => s j.succ)
      refine unique_in_half (ha (s 0) ?_) (ha (t 0) ?_) (he 0)
      · rwa [hcons]
      · apply far_of_sub_int ht
        intro j
        cases j using Fin.cases with
        | zero => exact ⟨0, by simp⟩
        | succ k => exact htail k

end Rank

end Projected
