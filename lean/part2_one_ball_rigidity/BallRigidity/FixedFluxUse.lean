-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.FixedData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

namespace Fixed

variable {X : Config} {n : E4}

private theorem div_pow_mul_pow_le {x a : ℝ} {p q r : ℕ}
    (hx : 1 ≤ x) (ha : 0 ≤ a) (h : p + q ≤ r) :
    a / x ^ r * x ^ q ≤ a / x ^ p := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hx0 r) (pow_pos hx0 p),
    mul_assoc, ← pow_add, Nat.add_comm q p]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx h) ha

theorem ball_of_flux (D : Fixed X n) (hf : D.Flux) {m b : ℕ}
    (h : D.PointDecay m) (hm : b+4 ≤ 2*m) (hb : b ≤ 270) : D.BallDecay b := by
  obtain ⟨A, hA, hflux⟩ := hf
  obtain ⟨C, hC, hpoint⟩ := h
  refine ⟨A * (C ^ 2 + 1), by positivity, ?_⟩
  filter_upwards [hflux, hpoint] with k hk hp
  intro y hy s hs F hF
  have ht := unitScale_pos k
  have hL : 0 ≤ C / unitScale k ^ m :=
    div_nonneg hC.le (pow_pos ht m).le
  refine (hk y hy s hs _ hL (fun i hi => hp i (hs.trans hi)) F hF).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ((bigScale_pos k).le.trans hs) 4)
  rw [mul_div_assoc, add_div]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hA.le
  · rw [mul_comm (unitScale k ^ 4), div_pow, ← pow_mul (unitScale k) m 2,
      Nat.mul_comm m 2]
    exact div_pow_mul_pow_le (unitScale_one k) (sq_nonneg C) hm
  · exact div_le_div_of_nonneg_left zero_le_one (pow_pos ht b)
      (pow_le_pow_right₀ (unitScale_one k) hb)

theorem rigid_of_ball (D : Fixed X n) {m : ℕ} (hm : 256 < m)
    (h : D.BallDecay m) : X.Rigid := by
  obtain ⟨C, hC, hball⟩ := h
  have hlim : Tendsto (fun k : ℕ => C / unitScale k) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := C)).div_atTop unitScale_top
  refine rigid_of_contained D.gap (IsometryEquiv.refl E4) ?_
  intro i
  change X.pos i ∈ D4
  apply lattice_zero.mp
  rw [D.nearest i]
  change ‖D.u i‖ = 0
  apply sq_eq_zero_iff.mp
  refine le_antisymm (ge_of_tendsto hlim ?_) (sq_nonneg _)
  filter_upwards [hball, bigScale_top.eventually (eventually_ge_atTop ‖X.pos i‖)]
    with k hk hi
  have hsingle := hk 0 (by simp) (bigScale k) le_rfl {i} (by
    intro j hj
    rw [Finset.mem_singleton.mp hj, sub_zero]
    exact hi)
  rw [Finset.sum_singleton] at hsingle
  refine hsingle.trans ?_
  rw [bigScale, ← pow_mul (unitScale k) 64 4]
  simpa only [pow_one] using
    (div_pow_mul_pow_le (unitScale_one k) hC.le
      (show 1 + 64 * 4 ≤ m by omega))

end Fixed

end BallRigidity

end

end
