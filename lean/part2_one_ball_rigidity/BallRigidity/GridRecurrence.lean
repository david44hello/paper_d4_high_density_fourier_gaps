-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Exceptional
public import BallRigidity.GridOffset

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem sparse_recurrence {N : ℕ} (hn : 1 ≤ N) {r : ℝ} (hr : 0 < r)
    {X : Config} {e M : ℝ} (hs : SparseAt X e (5*r*(N:ℝ)) M) (hm : M < (N:ℝ)^4) :
    Recurs (5*r*(N:ℝ)) r (Window X e r) := by
  intro y
  have hN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have hfit (a : Fin 4 → Fin N) :
      dist (y + gridOffset r a) y + r ≤ 5*r*(N:ℝ) := by
    rw [dist_eq_norm, add_sub_cancel_left]
    calc
      ‖gridOffset r a‖ + r ≤ 4*r*(N:ℝ) + r*(N:ℝ) :=
        add_le_add (grid_bound hr a) (le_mul_of_one_le_right hr.le hN)
      _ = 5*r*(N:ℝ) := by ring
  by_contra h
  have hbad (a : Fin 4 → Fin N) :
      ∃ i : X.Site, dist (X.pos i) (y + gridOffset r a) < r ∧ ¬ RegularAt X e i := by
    have hw : ¬ Window X e r (y + gridOffset r a) :=
      fun hw => h ⟨_, hfit a, hw⟩
    unfold Window at hw
    push Not at hw
    exact hw
  choose f hnear hirreg using hbad
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have ha := hnear a
    rw [hab, dist_comm] at ha
    have hd := (dist_triangle (y + gridOffset r a) (X.pos (f b))
      (y + gridOffset r b)).trans_lt (add_lt_add ha (hnear b))
    rw [dist_add_left, ← two_mul] at hd
    exact (not_lt_of_ge (grid_separated hr hne)) hd
  have hc : (Finset.univ : Finset (Fin 4 → Fin N)).card ≤
      exceptionalCount X e y (5*r*(N:ℝ)) := by
    unfold exceptionalCount
    refine Finset.card_le_card_of_injOn f ?_ hinj.injOn
    intro a _
    refine Finset.mem_filter.mpr ⟨?_, hirreg a⟩
    refine (Config.mem_window (X := X.translate (-y))
      (r := 5*r*(N:ℝ)) (i := f a)).mpr ?_
    change ‖X.pos (f a) + -y‖ < 5*r*(N:ℝ)
    rw [← sub_eq_add_neg, ← dist_eq_norm]
    apply (dist_triangle (X.pos (f a)) (y + gridOffset r a) y).trans_lt
    linarith only [hnear a, hfit a]
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc
  apply (not_le_of_gt hm)
  refine le_trans ?_ (hs y)
  exact_mod_cast hc

end BallRigidity
