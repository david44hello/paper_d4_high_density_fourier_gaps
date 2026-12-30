-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.BootstrapData

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

def depthCenter (n : E4) (A : ℝ) (k : ℕ) (x : E4) : E4 :=
  x + max (A*spatial k - ⟪x,n⟫_ℝ) 0 • n

def Paired (g h : E4 ≃ᵢ E4) (x : E4) (R a : ℝ) : Prop :=
  Tracks g h x R a ∧ Tracks h g x R a

theorem spatial_pos (k : ℕ) : 0 < spatial k := by unfold spatial; positivity
theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by unfold tolerance; positivity

theorem tolerance_succ (k : ℕ) : tolerance (k+1) = tolerance k / 16 := by
  rw [tolerance, tolerance, Nat.mul_add, Nat.mul_one, pow_add]
  norm_num
  ring

theorem spatial_succ (k : ℕ) : spatial (k+1) = 65536 * spatial k := by
  rw [spatial, spatial, Nat.mul_add, Nat.mul_one, pow_add]
  ring

theorem spatial_mono : Monotone spatial := by
  apply monotone_nat_of_le_succ
  intro n
  rw [spatial_succ]
  linarith [spatial_pos n]

theorem tolerance_anti : Antitone tolerance := by
  apply antitone_nat_of_succ_le
  intro n
  rw [tolerance_succ]
  linarith [tolerance_pos n]

theorem spatial_top : Tendsto spatial atTop atTop := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2^16 by norm_num)
  change Tendsto (fun k : ℕ => (2:ℝ)^(16*k)) atTop atTop
  simp only [pow_mul]
  exact h

theorem tolerance_zero : Tendsto tolerance atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2^4 by norm_num)
  change Tendsto (fun k : ℕ => ((2:ℝ)^(4*k))⁻¹) atTop (𝓝 0)
  simp only [pow_mul]
  exact h.inv_tendsto_atTop

theorem center_depth {n : E4} (hv : ‖n‖ = 1) (A : ℝ) (k : ℕ) (x : E4) :
    A * spatial k ≤ ⟪depthCenter n A k x,n⟫_ℝ := by
  rw [depthCenter, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
  linarith [le_max_left (A * spatial k - ⟪x,n⟫_ℝ) 0]

theorem center_fix {n x : E4} {A : ℝ} {k : ℕ} (h : A * spatial k ≤ ⟪x,n⟫_ℝ) :
    depthCenter n A k x = x := by
  rw [depthCenter, max_eq_right (sub_nonpos.mpr h), zero_smul, add_zero]

theorem center_dist {n x : E4} (hv : ‖n‖ = 1) {A : ℝ} (hA : 0 ≤ A) (k : ℕ)
    (hx : 0 ≤ ⟪x,n⟫_ℝ) : dist (depthCenter n A k x) x ≤ A*spatial k := by
  rw [depthCenter, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
    Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ hx) (mul_nonneg hA (spatial_pos k).le)

theorem Paired.symm {g h : E4 ≃ᵢ E4} {x : E4} {R a : ℝ}
    (hp : Paired g h x R a) : Paired h g x R a := ⟨hp.2,hp.1⟩

theorem Tracks.restrict {g h : E4 ≃ᵢ E4} {x y : E4} {R r a b : ℝ}
    (ht : Tracks g h x R a) (hr : dist y x + r ≤ R) (ha : a ≤ b) :
    Tracks g h y r b := by
  intro v hv
  obtain ⟨w, hw⟩ := ht v (by linarith [dist_triangle (g v.val) y x])
  exact ⟨w, hw.trans ha⟩

end BallRigidity
