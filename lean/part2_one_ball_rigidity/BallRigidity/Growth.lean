-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Directions

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

private theorem growth_index (k : ℕ) :
    1 + (k : ℝ) ≤ (2 : ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith only [ih, show 0 ≤ (k : ℝ) by positivity]

/-- The least dyadic radius covering a nonnegative real number. -/
private theorem growth_scale (r : ℝ) (hr : 0 ≤ r) :
    ∃ k : ℕ, r ≤ (2 : ℝ)^k ∧ (2 : ℝ)^k ≤ 2 * (1 + r) := by
  have hex : ∃ k : ℕ, r ≤ (2 : ℝ)^k := by
    obtain ⟨k, hk⟩ := exists_nat_gt r
    exact ⟨k, by linarith only [hk, growth_index k]⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases h : Nat.find hex with
  | zero =>
    rw [pow_zero]
    linarith only [hr]
  | succ k =>
    have hprev : (2 : ℝ)^k < r := by
      apply lt_of_not_ge
      intro hk
      have hmin : Nat.find hex ≤ k := Nat.find_min' hex hk
      omega
    calc
      (2 : ℝ)^(k+1) ≤ 2 * r := by
        rw [pow_succ]
        linarith only [hprev]
      _ ≤ 2 * (1 + r) := by linarith

/-- Increasing the fitting radius by a factor of `2^k` costs at most
a factor of `2^(2*k)` in the displacement bound. -/
private theorem displacement_dyadic {e δ f : ℝ} {N : ℕ}
    (D : Normalized e δ f N) (he : 0 ≤ e) {j : ℕ} (hj : j ≤ 2*N)
    (k : ℕ) (x : D4) (hx : ‖x.val‖ ≤ (2 : ℝ)^(j+k)) :
    ‖D.u x‖ ≤ 5000000 * e * ((N : ℝ)+1) * (2 : ℝ)^j * ((2 : ℝ)^k)^2 := by
  have hd : Nat.dist (j+k) N ≤ N + k := by
    unfold Nat.dist
    omega
  have hd' : (Nat.dist (j+k) N : ℝ) ≤ (N : ℝ) + (k : ℝ) := by
    exact_mod_cast hd
  have hfactor :
      1 + (Nat.dist (j+k) N : ℝ) ≤ ((N : ℝ)+1) * (2 : ℝ)^k := by
    calc
      _ ≤ ((N : ℝ)+1) * (1 + (k : ℝ)) := by
        rw [add_mul, one_mul, mul_add, mul_one]
        linarith only [hd', show 0 ≤ (N : ℝ) * (k : ℝ) by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left (growth_index k) (by positivity)
  have hc : 8000 * (336 * e) ≤ 5000000 * e := by
    linarith only [he]
  calc
    ‖D.u x‖ ≤ 8000 * (336 * e) * (2 : ℝ)^(j+k) *
        (1 + (Nat.dist (j+k) N : ℝ)) := D.fit (j+k) x hx
    _ ≤ 5000000 * e * (2 : ℝ)^(j+k) * (((N : ℝ)+1) * (2 : ℝ)^k) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity))
        hfactor (by positivity) (by positivity)
    _ = _ := by
      rw [pow_add]
      ring

theorem displacement_growth {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N)
    (he : 0 ≤ e) (j : ℕ) (hj : j ≤ 2*N) (x : D4) :
    ‖D.u x‖ ≤ 20000000 * e * ((N:ℝ)+1) * (2:ℝ)^j * (1 + ‖x.val‖/(2:ℝ)^j)^2 := by
  obtain ⟨k, hk, hk'⟩ := growth_scale (‖x.val‖ / (2 : ℝ)^j) (by positivity)
  have hx : ‖x.val‖ ≤ (2 : ℝ)^(j+k) := by
    rw [pow_add, mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^j)).mp hk
  calc
    ‖D.u x‖ ≤ 5000000 * e * ((N : ℝ)+1) * (2 : ℝ)^j * ((2 : ℝ)^k)^2 :=
      displacement_dyadic D he hj k x hx
    _ ≤ 5000000 * e * ((N : ℝ)+1) * (2 : ℝ)^j *
        (2 * (1 + ‖x.val‖ / (2 : ℝ)^j))^2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hk' 2) (by positivity)
    _ = _ := by ring

theorem displacement_square {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N)
    (he : 0 ≤ e) : ‖D.u D.vertex‖^2 ≤ 10^17 * e^2 * ((N:ℝ)+1)^2 := by
  have hnorm : ‖D.vertex.val‖ = Real.sqrt 2 := by
    rw [D.vertex_eq]
    have hsq : ‖D.root.val‖^2 = 2 := by
      simpa using (mem_d4Shell_iff.mp D.root.property).2
    rw [← Real.sqrt_sq (norm_nonneg D.root.val), hsq]
  have hx : ‖D.vertex.val‖ ≤ (2 : ℝ)^1 := by
    rw [hnorm, pow_one, Real.sqrt_le_iff]
    norm_num
  have hu : ‖D.u D.vertex‖ ≤ 20000000 * e * ((N : ℝ)+1) := by
    exact (displacement_dyadic D he (Nat.zero_le (2*N)) 1 D.vertex hx).trans_eq
      (by ring)
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg e)) (sq_nonneg _)

end BallRigidity
