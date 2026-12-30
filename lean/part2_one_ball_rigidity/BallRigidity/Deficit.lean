-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Definitions
public import FourierGaps.Counting

@[expose] public section
noncomputable section

namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

set_option autoImplicit false

theorem deficit {X : Config} (hd : X.HalfDensity) {r e : ℝ}
    (hbad : ¬ ∃ x, Window X e r x)
    {M : ℕ} (hm : 0 < M) (hu : ∀ x : E4, ((X.translate (-x)).window r).card ≤ M) :
    ∀ᶠ s : ℝ in atTop, 0 < (X.window s).card ∧
      ((X.window s).card : ℝ) / (2 * M) ≤
        (((X.window s).filter (fun i => ¬ RegularAt X e i)).card : ℝ) := by
  classical
  filter_upwards [(hd.count_ratio r).eventually
    (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with s hs
  change (1 : ℝ) / 2 < ((X.window (s - r)).card : ℝ) / (X.window s).card at hs
  have hpos : 0 < (X.window s).card := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.cast_zero, div_zero] at hs
    norm_num at hs
  refine ⟨hpos, ?_⟩
  let B : Finset X.Site := (X.window s).filter (fun i => ¬ RegularAt X e i)
  let U : X.Site → Finset X.Site := fun j => (X.translate (-(X.pos j))).window r
  have hcover : X.window (s - r) ⊆ B.biUnion U := by
    intro i hi
    have hi' : ‖X.pos i‖ < s - r := Config.mem_window.mp hi
    have hfail : ¬ Window X e r (X.pos i) := fun hw => hbad ⟨X.pos i, hw⟩
    unfold Window at hfail
    push Not at hfail
    obtain ⟨j, hji, hj⟩ := hfail
    have hjs : j ∈ X.window s := by
      rw [Config.mem_window]
      calc
        ‖X.pos j‖ = dist (X.pos j) 0 := (dist_zero_right _).symm
        _ ≤ dist (X.pos j) (X.pos i) + dist (X.pos i) 0 := dist_triangle _ _ _
        _ < s := by
          rw [dist_zero_right]
          linarith only [hi', hji]
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hjs, hj⟩, ?_⟩
    refine (Config.mem_window (X := X.translate (-(X.pos j)))
      (r := r) (i := i)).mpr ?_
    change ‖X.pos i + -(X.pos j)‖ < r
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg] at hji
    exact hji
  have hcount : (X.window (s - r)).card ≤ B.card * M := by
    calc
      (X.window (s - r)).card ≤ (B.biUnion U).card := Finset.card_le_card hcover
      _ ≤ ∑ j ∈ B, (U j).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ B, M := Finset.sum_le_sum fun j _ => hu (X.pos j)
      _ = B.card * M := by simp
  have hpos' : 0 < ((X.window s).card : ℝ) := by exact_mod_cast hpos
  have hlower := (lt_div_iff₀ hpos').mp hs
  have hupper : ((X.window (s - r)).card : ℝ) ≤ (B.card : ℝ) * M := by
    exact_mod_cast hcount
  change ((X.window s).card : ℝ) / (2 * M) ≤ (B.card : ℝ)
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) * M)).mpr
  linarith only [hlower, hupper]

end BallRigidity
