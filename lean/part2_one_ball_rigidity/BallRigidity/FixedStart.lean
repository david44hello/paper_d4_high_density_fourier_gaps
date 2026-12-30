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

theorem first_decay (D : Fixed X n) (ha : Aligned X n (IsometryEquiv.refl E4)) :
    D.PointDecay 16 := by
  obtain ⟨A, hA, hfit⟩ := ha
  obtain ⟨b, hb⟩ := (spatial_top.eventually (eventually_ge_atTop A)).exists
  obtain ⟨K, hK⟩ := eventually_atTop.mp hfit
  refine ⟨A * (2 : ℝ)^(4*b), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (K + b)] with k hk
  let k' := 4*k - b
  have hsum : k' + b = 4*k := by
    unfold k'
    omega
  have hk' : K ≤ k' := by omega
  have hscale : A * spatial k' ≤ bigScale k := by
    calc
      A * spatial k' ≤ spatial b * spatial k' :=
        mul_le_mul_of_nonneg_right hb (spatial_pos k').le
      _ = bigScale k := by
        unfold spatial bigScale unitScale
        rw [← pow_add, ← pow_mul, show 16*b + 16*k' = k*64 by omega]
  have htol : tolerance k' = (2 : ℝ)^(4*b) / (unitScale k)^16 := by
    rw [eq_div_iff (pow_pos (unitScale_pos k) 16).ne']
    unfold tolerance unitScale
    rw [← pow_mul, show k*16 = 4*k' + 4*b by omega, pow_add,
      inv_mul_cancel_left₀ (pow_pos (by norm_num : (0 : ℝ) < 2) (4*k')).ne']
  intro i hi
  have hf := hK k' hk' (X.pos i) (hscale.trans hi)
  obtain ⟨v, hv⟩ := hf.1 i (by
    rw [dist_self]
    exact div_pos (spatial_pos k') (by norm_num))
  calc
    ‖D.u i‖ = latticeDist (X.pos i) := (D.nearest i).symm
    _ ≤ dist (X.pos i) v.val := by
      unfold latticeDist
      apply Metric.infDist_le_dist_of_mem
      exact v.property
    _ ≤ A * tolerance k' := hv.le
    _ = A * (2 : ℝ)^(4*b) / (unitScale k)^16 := by
      rw [htol, ← mul_div_assoc]

end Fixed

end BallRigidity
