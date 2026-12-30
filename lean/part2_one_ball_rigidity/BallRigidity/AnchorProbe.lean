-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.MatchedWindow
public import FourierGaps.Propagate

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace Matrix

private theorem anchor_probe_grid_norm (i : Fin 4) : ‖gridBasis i‖ = 1 := by
  have hinner (z : E4) : ⟪gridBasis i, z⟫_ℝ = z i := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp [gridBasis]
    · intro j _ hji
      simp [gridBasis, Matrix.one_apply, hji]
    · simp
  have hsq : ‖gridBasis i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hinner]
    simp [gridBasis, Matrix.one_apply]
  rw [← Real.sqrt_sq (norm_nonneg (gridBasis i)), hsq, Real.sqrt_one]

-- Replacing an actual anchor by its fitted position costs at most
-- 147δ in squared distance.
private theorem anchor_probe_replace {δ : ℝ} (hs : δ ≤ 1/50000)
    {y u v z : E4} (hv : ‖v - u‖ ≤ 21 * δ)
    (hd : |‖y - v‖ ^ 2 - ‖z‖ ^ 2| ≤ δ) (hz : ‖z‖ ≤ 2) :
    |‖y - u‖ ^ 2 - ‖z‖ ^ 2| ≤ 148 * δ := by
  have hb : ‖y - v‖ ≤ 3 := by
    apply (sq_le_sq₀ (norm_nonneg (y - v)) (by norm_num : (0 : ℝ) ≤ 3)).mp
    linarith only [(abs_le.mp hd).2, pow_le_pow_left₀ (norm_nonneg z) hz 2, hs]
  have hdiff : |‖y - u‖ - ‖y - v‖| ≤ 21 * δ := by
    refine (abs_norm_sub_norm_le (y - u) (y - v)).trans ?_
    rw [show y - u - (y - v) = v - u by abel]
    exact hv
  have hsum : ‖y - u‖ + ‖y - v‖ ≤ 7 := by
    linarith only [(abs_le.mp hdiff).2, hb, hs]
  have herr : |‖y - u‖ ^ 2 - ‖y - v‖ ^ 2| ≤ 147 * δ := by
    rw [sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg (y - u)) (norm_nonneg (y - v)))]
    calc
      _ ≤ 7 * (21 * δ) := mul_le_mul hsum hdiff (abs_nonneg _) (by norm_num)
      _ = 147 * δ := by ring
  refine (abs_sub_le (‖y - u‖ ^ 2) (‖y - v‖ ^ 2) (‖z‖ ^ 2)).trans ?_
  exact (add_le_add herr hd).trans_eq (by ring)

theorem anchor_probe {δ : ℝ} (h0 : 0 ≤ δ) (hs : δ ≤ 1/50000)
    (v : Fin 4 → Bool → E4) (O : E4 ≃ₗᵢ[ℝ] E4) (p : E4)
    (hv : ∀ i (σ : Bool), ‖v i σ - (p + (if σ then (1:ℝ) else -1) • O (gridBasis i))‖ ≤ 21 * δ)
    (x y : E4) (hx : ‖x‖ ≤ 1)
    (hd : ∀ i : Fin 4, ∀ σ : Bool,
      |‖y - v i σ‖^2 - ‖x - (if σ then (1:ℝ) else -1) • gridBasis i‖^2| ≤ δ) :
    ‖y - (p + O x)‖ ≤ 200 * δ := by
  have hfit (i : Fin 4) (σ : Bool) :
      |‖y - p - (if σ then (1:ℝ) else -1) • O (gridBasis i)‖ ^ 2 -
        ‖x - (if σ then (1:ℝ) else -1) • gridBasis i‖ ^ 2| ≤ 148 * δ := by
    rw [← sub_add_eq_sub_sub]
    refine anchor_probe_replace hs (hv i σ) (hd i σ) ?_
    have hu : ‖(if σ then (1:ℝ) else -1) • gridBasis i‖ = 1 := by
      cases σ <;> simp [anchor_probe_grid_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [hu]
    linarith only [hx]
  -- Subtract the squared-distance estimates for opposite anchors.
  have hcoord (i : Fin 4) :
      |⟪O (gridBasis i), y - p - O x⟫_ℝ| ≤ 74 * δ := by
    have hp : |‖y - p - O (gridBasis i)‖ ^ 2 -
        ‖x - gridBasis i‖ ^ 2| ≤ 148 * δ := by
      simpa using hfit i true
    have hm : |‖y - p + O (gridBasis i)‖ ^ 2 -
        ‖x + gridBasis i‖ ^ 2| ≤ 148 * δ := by
      simpa [sub_neg_eq_add] using hfit i false
    rw [norm_sub_sq_real (y - p) (O (gridBasis i)),
      norm_sub_sq_real x (gridBasis i)] at hp
    rw [norm_add_sq_real (y - p) (O (gridBasis i)),
      norm_add_sq_real x (gridBasis i)] at hm
    rw [real_inner_comm, inner_sub_left, O.inner_map_map]
    rw [abs_le] at hp hm ⊢
    constructor
    · linarith only [hp.2, hm.1]
    · linarith only [hp.1, hm.2]
  rw [sub_add_eq_sub_sub]
  exact (axis_norm_control O (y - p - O x) (74 * δ)
    (by positivity) hcoord).trans (by linarith only [h0])

end BallRigidity
