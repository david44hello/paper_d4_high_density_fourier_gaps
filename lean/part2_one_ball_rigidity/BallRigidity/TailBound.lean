-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.GapShift
public import FourierGaps.WindowGrowth

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

/-- The unit gap gives a polynomial window bound uniform in the center. -/
private theorem translated_window_growth {X : Config} (hu : X.UnitGap) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : E4) (n : ℕ),
      (((X.translate (-x)).window n).card : ℝ) ≤
        C * (1 + (n : ℝ)) ^ 12 := by
  obtain ⟨N, hN⟩ := gap_window_bound
  obtain ⟨C, hC, hcount⟩ :=
    window_growth (K := ((N : ℝ) + 1) ^ 2) (by positivity)
  have hg : Gap X 0 := (gap_zero X).mpr hu
  refine ⟨C, hC, ?_⟩
  intro x n
  apply hcount
  intro p
  have hlocal :
      ((((X.translate (-x)).translate (-p)).window 3).card : ℝ) ≤
        (N : ℝ) + 1 := by
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    exact Nat.cast_le.mpr
      (hN (X.translate (-x)) 0 (by norm_num) (hg.translate (-x)) (-p))
  refine (pow_le_pow_left₀ (by positivity) hlocal 2).trans ?_
  exact le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (by positivity))

/-- Every fixed radius admits a positive integer bound on the number
of occurrences in any translated window. -/
theorem uniform_window {X : Config} (hu : X.UnitGap) (r : ℝ) :
    ∃ M : ℕ, 0 < M ∧ ∀ x : E4, ((X.translate (-x)).window r).card ≤ M := by
  obtain ⟨C, hC, hcount⟩ := translated_window_growth hu
  obtain ⟨n, hn⟩ := exists_nat_gt r
  obtain ⟨M, hM⟩ := exists_nat_gt (C * (1 + (n : ℝ)) ^ 12)
  have hpos : (0 : ℝ) < M := lt_trans (by positivity) hM
  refine ⟨M, by exact_mod_cast hpos, ?_⟩
  intro x
  have hsub : (X.translate (-x)).window r ⊆
      (X.translate (-x)).window (n : ℝ) := by
    intro j hj
    exact Config.mem_window.mpr ((Config.mem_window.mp hj).trans hn)
  refine (Finset.card_le_card hsub).trans ?_
  exact_mod_cast ((hcount x n).trans hM.le)

/-- The polynomial shell count times the exponential decay is summable. -/
private theorem gaussian_shell_summable (C : ℝ) :
    Summable (fun n : ℕ =>
      C * (2 + (n : ℝ)) ^ 12 * Real.exp (-(n : ℝ))) := by
  have hs := summable_nat_pow_mul_exp (c := 1) zero_lt_one 12
  have ht := (summable_nat_add_iff 1
    (f := fun n : ℕ =>
      ((n : ℝ) + 1) ^ 12 * Real.exp (-1 * (n : ℝ)))).mpr hs
  refine (ht.mul_left (C * Real.exp 1)).congr fun n => ?_
  simp only [Nat.cast_add, Nat.cast_one]
  rw [mul_mul_mul_comm C (Real.exp 1), ← Real.exp_add,
    show (n : ℝ) + 1 + 1 = 2 + (n : ℝ) by ring,
    show (1 : ℝ) + -1 * ((n : ℝ) + 1) = -(n : ℝ) by ring]

/-- Bound the Gaussian sum over a finite subset of the shell
`n ≤ dist x (X.pos j) < n + 1`. -/
private theorem gaussian_shell_le {X : Config} {C : ℝ} (x : E4)
    (hcount : ∀ n : ℕ, (((X.translate (-x)).window n).card : ℝ) ≤
      C * (1 + (n : ℝ)) ^ 12)
    (n : ℕ) (s : Finset X.Site)
    (hs : ∀ j ∈ s, ⌊dist x (X.pos j)⌋₊ = n) :
    (∑ j ∈ s, Real.exp (-(dist x (X.pos j)) ^ 2)) ≤
      C * (2 + (n : ℝ)) ^ 12 * Real.exp (-(n : ℝ)) := by
  have hsub : s ⊆ (X.translate (-x)).window ((n + 1 : ℕ) : ℝ) := by
    intro j hj
    refine (Config.mem_window (X := X.translate (-x))
      (r := ((n + 1 : ℕ) : ℝ)) (i := j)).mpr ?_
    change ‖X.pos j + -x‖ < ((n + 1 : ℕ) : ℝ)
    rw [← sub_eq_add_neg, ← dist_eq_norm, dist_comm,
      Nat.cast_add, Nat.cast_one, ← hs j hj]
    exact Nat.lt_floor_add_one (dist x (X.pos j))
  have hcard : (s.card : ℝ) ≤ C * (2 + (n : ℝ)) ^ 12 := by
    have hbase : 2 + (n : ℝ) = 1 + ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [hbase]
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (hcount (n + 1))
  have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hn : n ≤ n ^ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [sq]
        simpa only [mul_one] using Nat.mul_le_mul_left n (show 1 ≤ n from hn)
    exact_mod_cast hn
  have hpoint (j : X.Site) (hj : j ∈ s) :
      Real.exp (-(dist x (X.pos j)) ^ 2) ≤ Real.exp (-(n : ℝ)) := by
    have hd : (n : ℝ) ≤ dist x (X.pos j) := by
      rw [← hs j hj]
      exact Nat.floor_le dist_nonneg
    exact Real.exp_le_exp.mpr
      (neg_le_neg (hsq.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hd 2)))
  calc
    (∑ j ∈ s, Real.exp (-(dist x (X.pos j)) ^ 2)) ≤
        ∑ _j ∈ s, Real.exp (-(n : ℝ)) :=
      Finset.sum_le_sum hpoint
    _ = (s.card : ℝ) * Real.exp (-(n : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * (2 + (n : ℝ)) ^ 12 * Real.exp (-(n : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

/-- At Gaussian scale one, all finite row sums are uniformly bounded
over centers and finite sets of occurrences. -/
theorem gaussian_rows {X : Config} (hu : X.UnitGap) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : E4) (F : Finset X.Site),
      (∑ j ∈ F, Real.exp (-(dist x (X.pos j)) ^ 2)) ≤ C := by
  obtain ⟨C, hC, hcount⟩ := translated_window_growth hu
  let q : ℕ → ℝ := fun n =>
    C * (2 + (n : ℝ)) ^ 12 * Real.exp (-(n : ℝ))
  have hq : Summable q := gaussian_shell_summable C
  have hqpos (n : ℕ) : 0 < q n := by
    unfold q
    positivity
  have hpos : 0 < ∑' n, q n :=
    (hqpos 0).trans_le (hq.le_tsum 0 (fun n _ => (hqpos n).le))
  refine ⟨∑' n, q n, hpos, ?_⟩
  intro x F
  let k : X.Site → ℕ := fun j => ⌊dist x (X.pos j)⌋₊
  let J : Finset ℕ := F.image k
  calc
    (∑ j ∈ F, Real.exp (-(dist x (X.pos j)) ^ 2)) =
        ∑ n ∈ J, ∑ j ∈ F.filter (fun j => k j = n),
          Real.exp (-(dist x (X.pos j)) ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := k)
        (fun j hj => Finset.mem_image_of_mem k hj)]
    _ ≤ ∑ n ∈ J, q n := by
      refine Finset.sum_le_sum fun n _ => ?_
      refine gaussian_shell_le (X := X) x (hcount x) n
        (F.filter (fun j => k j = n)) ?_
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    _ ≤ ∑' n, q n := hq.sum_le_tsum J (fun n _ => (hqpos n).le)

end BallRigidity

end

end
