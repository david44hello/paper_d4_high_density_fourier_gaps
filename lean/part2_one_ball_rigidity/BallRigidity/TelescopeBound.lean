-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Telescoping

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

set_option autoImplicit false

theorem telescope_bound {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N)
    (ψ : ℕ → Probe4) {J : ℕ} {B E : ℝ}
    (hJ : Summable (sumTerm D D.root.val (ψ J) ((2:ℝ)^J) D.root.val) ∧
      |∑' x, sumTerm D D.root.val (ψ J) ((2:ℝ)^J) D.root.val x| ≤ B)
    (hstep : ∀ j : ℕ, j < J → ∃ b : Probe4,
      (∀ x : E4, deltaAt (ψ j) ((2:ℝ)^j) D.root.val x =
        deltaAt b ((2:ℝ)^j) D.root.val x + deltaAt (ψ (j+1)) ((2:ℝ)^(j+1)) D.root.val x) ∧
      Summable (sumTerm D D.root.val b ((2:ℝ)^j) D.root.val) ∧
      |∑' x, sumTerm D D.root.val b ((2:ℝ)^j) D.root.val x| ≤ E) :
    Summable (sumTerm D D.root.val (ψ 0) 1 D.root.val) ∧
    |∑' x, sumTerm D D.root.val (ψ 0) 1 D.root.val x| ≤ B + (J:ℝ)*E := by
  have aux : ∀ k j : ℕ, j + k = J →
      Summable (sumTerm D D.root.val (ψ j) ((2:ℝ)^j) D.root.val) ∧
      |∑' x, sumTerm D D.root.val (ψ j) ((2:ℝ)^j) D.root.val x| ≤ B + (k:ℝ)*E := by
    intro k
    induction k with
    | zero =>
      intro j hj
      rw [Nat.add_zero] at hj
      subst j
      simpa only [Nat.cast_zero, zero_mul, add_zero] using hJ
    | succ k ih =>
      intro j hj
      obtain ⟨b, hb, sb, bb⟩ := hstep j (by omega)
      obtain ⟨sn, bn⟩ := ih (j+1) (by omega)
      have hid : sumTerm D D.root.val (ψ j) ((2:ℝ)^j) D.root.val =
          (fun x => sumTerm D D.root.val b ((2:ℝ)^j) D.root.val x +
            sumTerm D D.root.val (ψ (j+1)) ((2:ℝ)^(j+1)) D.root.val x) := by
        funext x
        simp only [sumTerm, hb, mul_add]
      rw [hid]
      refine ⟨sb.add sn, ?_⟩
      rw [sb.tsum_add sn]
      refine (abs_add_le _ _).trans ((add_le_add bb bn).trans_eq ?_)
      rw [Nat.cast_succ]
      ring
  simpa only [pow_zero] using aux J 0 (Nat.zero_add J)

end BallRigidity
