-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Ray

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

private theorem paired_comp {g f h : E4 ≃ᵢ E4} {x : E4} {R S a b c : ℝ}
    (hp : Paired g f x (R-a) a) (hq : Paired f h x S b)
    (hr : R ≤ S) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a+b ≤ c) :
    Paired g h x (R-c) c := by
  constructor
  · intro u hu
    obtain ⟨v, hv⟩ := hp.1 u (by linarith)
    obtain ⟨w, hw⟩ := hq.1 v (by
      linarith [dist_triangle (f v.val) (g u.val) x,
        dist_comm (g u.val) (f v.val)])
    exact ⟨w, (dist_triangle (g u.val) (f v.val) (h w.val)).trans
      ((add_le_add hv hw).trans hc)⟩
  · intro w hw
    obtain ⟨v, hv⟩ := hq.2 w (by linarith)
    obtain ⟨u, hu⟩ := hp.2 v (by
      linarith [dist_triangle (f v.val) (h w.val) x,
        dist_comm (h w.val) (f v.val)])
    exact ⟨u, by linarith [dist_triangle (h w.val) (f v.val) (g u.val)]⟩

theorem ray_sum {g : ℕ → E4 ≃ᵢ E4} {x : E4} {C : ℝ} {k : ℕ}
    (hc : 1 ≤ C) (hs : 64 ≤ spatial k) (ht : C*tolerance k ≤ 1)
    (h : ∀ j ≥ k, Paired (g j) (g (j+1)) x (spatial j) (C*tolerance j)) :
    ∀ j ≥ k, Paired (g k) (g j) x (spatial k/2) (2*C*tolerance k) := by
  let B : ℕ → ℝ := fun j => 2*C*(tolerance k - tolerance j)
  have hC : 0 ≤ C := by linarith only [hc]
  have hstep (j : ℕ) (hj : k ≤ j)
      (ih : Paired (g k) (g j) x (spatial k - B j) (B j)) :
      Paired (g k) (g (j+1)) x (spatial k - B (j+1)) (B (j+1)) := by
    have ha : 0 ≤ B j :=
      mul_nonneg (mul_nonneg (by norm_num) hC)
        (sub_nonneg.mpr (tolerance_anti hj))
    have hb : 0 ≤ C*tolerance j := mul_nonneg hC (tolerance_pos j).le
    have he : B j + C*tolerance j ≤ B (j+1) := by
      calc
        _ ≤ B j + C*tolerance j + (7/8)*(C*tolerance j) :=
          le_add_of_nonneg_right (mul_nonneg (by norm_num) hb)
        _ = B (j+1) := by
          unfold B
          rw [tolerance_succ]
          ring
    exact paired_comp ih (h j hj) (spatial_mono hj) ha hb he
  have hiter (n : ℕ) :
      Paired (g k) (g (k+n)) x (spatial k - B (k+n)) (B (k+n)) := by
    induction n with
    | zero =>
      have hzero : B k = 0 := by simp [B]
      rw [Nat.add_zero, hzero, sub_zero]
      have hself : Tracks (g k) (g k) x (spatial k) 0 := by
        intro u _
        exact ⟨u, (dist_self _).le⟩
      exact ⟨hself, hself⟩
    | succ n ih =>
      exact hstep (k+n) (Nat.le_add_right k n) ih
  intro j hj
  have hp : Paired (g k) (g j) x (spatial k - B j) (B j) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hiter n
  have herr : B j ≤ 2*C*tolerance k :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (tolerance_pos j).le)
      (mul_nonneg (by norm_num) hC)
  have hsmall : B j ≤ 2 := by
    refine herr.trans ?_
    rw [mul_assoc]
    linarith only [ht]
  have hr : dist x x + spatial k/2 ≤ spatial k - B j := by
    rw [dist_self]
    linarith only [hs, hsmall]
  exact ⟨hp.1.restrict hr herr, hp.2.restrict hr herr⟩

theorem fits_transfer {X : Config} {g h : E4 ≃ᵢ E4} {x : E4} {R a b : ℝ}
    (hf : Fits X g x R a) (hp : Paired g h x (R/4) b)
    (hr : 64 ≤ R) (ha : 0 < a) (ha' : a ≤ 1) (hb : b ≤ 4) :
    Fits X h x (R/8) (a+b) := by
  constructor
  · intro i hi
    obtain ⟨v, hv⟩ := hf.1 i (by linarith)
    obtain ⟨w, hw⟩ := hp.1 v (by
      linarith [dist_triangle (g v.val) (X.pos i) x,
        dist_comm (X.pos i) (g v.val)])
    exact ⟨w, by linarith [dist_triangle (X.pos i) (g v.val) (h w.val)]⟩
  · intro w hw
    obtain ⟨v, hv⟩ := hp.2 w (by linarith)
    rw [dist_comm] at hv
    obtain ⟨i, hi⟩ := hf.2 v (by
      linarith [dist_triangle (g v.val) (h w.val) x])
    exact ⟨i, by linarith [dist_triangle (X.pos i) (g v.val) (h w.val)]⟩

end BallRigidity
