-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Definitions
public import FourierGaps.PeriodOrbits
public import BallRigidity.MotifCover

@[expose] public section
noncomputable section
namespace BallRigidity

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

set_option autoImplicit false

/-- A period transports either local test, preserving the labels of
distinct occurrences through the period permutation. -/
theorem tested_period {X : Config} {e r b R : ℝ} (x t : E4)
    (hp : IsPeriod X t) (hx : Tested X e r b R x) : Tested X e r b R (x+t) := by
  obtain ⟨σ, hσ⟩ := hp
  have hcenter (i : X.Site) :
      dist (X.pos (σ i)) (x + t) = dist (X.pos i) x := by
    rw [hσ i, dist_add_right]
  have hdist (i j : X.Site) :
      dist (X.pos (σ i)) (X.pos (σ j)) = dist (X.pos i) (X.pos j) := by
    rw [hσ i, hσ j, dist_add_right]
  unfold Tested at hx ⊢
  rcases hx with hw | hs
  · left
    intro k hk
    obtain ⟨i, rfl⟩ := σ.surjective k
    rw [hcenter i] at hk
    obtain ⟨hmin, F, hc, hi, hmax⟩ := hw i hk
    have hmem (j : X.Site) :
        σ j ∈ F.map σ.toEmbedding ↔ j ∈ F :=
      Finset.mem_map' (a := j) (s := F) σ.toEmbedding
    refine ⟨?_, F.map σ.toEmbedding, by rw [Finset.card_map, hc], ?_, ?_⟩
    · intro k hki
      obtain ⟨j, rfl⟩ := σ.surjective k
      rw [hdist i j]
      exact hmin j (fun h => hki (congrArg σ h))
    · intro h
      exact hi ((hmem i).mp h)
    · intro k hkF
      obtain ⟨j, rfl⟩ := σ.surjective k
      rw [hdist i j]
      exact hmax j ((hmem j).mp hkF)
  · right
    intro k l hkl hk hl
    obtain ⟨i, rfl⟩ := σ.surjective k
    obtain ⟨j, rfl⟩ := σ.surjective l
    rw [hcenter i] at hk
    rw [hcenter j] at hl
    rw [hdist i j]
    exact hs i j (fun h => hkl (congrArg σ h)) hk hl

/-- Both recurrence and a bounded motif with one tested center give
a tested center within a uniform multiple of the admissibility scale. -/
theorem tested_admissible {X : Config} {e r b R S : ℝ} (h : Admissible X e r b R S)
    (hr : 0 < r) (_hR : 0 < R) (hs : 1 ≤ S) (z : E4) :
    ∃ x, dist x z ≤ (8 * radius r R + 1) * S ∧ Tested X e r b R x := by
  have hrad : 0 < radius r R := by
    unfold radius
    linarith only [hr, le_max_left r R]
  have hS : 0 ≤ S := zero_le_one.trans hs
  rcases h with hrec | ⟨⟨P, hP⟩, hne⟩
  · obtain ⟨x, hxz, hx⟩ := hrec z
    refine ⟨x, ?_, hx⟩
    linarith only [hxz, hrad, mul_nonneg hrad.le hS]
  · have hempty : ∀ x : E4, (∀ i : X.Site, radius r R ≤ dist (X.pos i) x) →
        Tested X e r b R x := by
      intro x hx
      left
      intro i hi
      exact (not_lt_of_ge (hx i) hi).elim
    obtain ⟨x, hxz, hx⟩ :=
      motif_cover P hrad (Tested X e r b R) tested_period hempty hne z
    refine ⟨x, hxz.trans ?_, hx⟩
    calc
      (4 * radius r R) * ((P.size : ℝ) + 1)
          ≤ (4 * radius r R) * (S + S) :=
        mul_le_mul_of_nonneg_left (add_le_add hP hs) (by positivity)
      _ = (8 * radius r R) * S := by ring
      _ ≤ (8 * radius r R + 1) * S :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hS

end BallRigidity
