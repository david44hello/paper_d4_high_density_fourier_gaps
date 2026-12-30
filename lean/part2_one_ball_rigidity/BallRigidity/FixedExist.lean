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

private theorem eq_of_dist_lt_one {i j : X.Site} (hr : RegularAt X 1 i)
    (hd : dist (X.pos i) (X.pos j) < 1) : j = i := by
  by_contra hji
  have hl : 1 ≤ dist (X.pos i) (X.pos j) := by
    refine le_of_sq_le_sq ?_ dist_nonneg
    linarith only [hr.1 j hji]
  exact (not_lt_of_ge hl) hd

theorem from_alignment (hu : X.UnitGap) (hv : ‖n‖ = 1)
    (hr : ∃ d : ℝ, ∀ i : X.Site, d < ⟪X.pos i,n⟫_ℝ → RegularAt X 1 i)
    (ha : Aligned X n (IsometryEquiv.refl E4)) : Nonempty (Fixed X n) := by
  obtain ⟨d, hreg⟩ := hr
  obtain ⟨A, _, hfit⟩ := ha
  have hlim : Tendsto (fun k : ℕ => A * tolerance k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tolerance_zero.const_mul A
  have hsmall : ∀ᶠ k : ℕ in atTop, A * tolerance k < 1/8 :=
    hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/8 by norm_num))
  obtain ⟨k, hk, hs⟩ := (hfit.and hsmall).exists
  have hcenter (z : E4) : dist z z < spatial k / 8 := by
    rw [dist_self]
    exact div_pos (spatial_pos k) (by norm_num)
  choose p hp hp1 using fun i : X.Site => lattice_nearest (X.pos i)
  have hmin (i : X.Site) (x : D4) :
      dist (X.pos i) (p i).val ≤ dist (X.pos i) x.val := by
    rw [dist_eq_norm, ← hp i]
    unfold latticeDist
    apply Metric.infDist_le_dist_of_mem
    exact x.property
  have hclose (i : X.Site) (hi : A * spatial k ≤ ⟪X.pos i,n⟫_ℝ) :
      dist (X.pos i) (p i).val < 1/8 := by
    obtain ⟨x, hx⟩ := (hk (X.pos i) hi).1 i (hcenter (X.pos i))
    change dist (X.pos i) x.val < A * tolerance k at hx
    exact (hmin i x).trans_lt (hx.trans hs)
  refine ⟨⟨hu, hv, p, hp, ?_, ?_⟩⟩
  · refine ⟨max (d + 1) (A * spatial k + 2), ?_⟩
    intro i hi j hji
    have hd : d + 1 ≤ ⟪X.pos i,n⟫_ℝ := (le_max_left _ _).trans hi
    have hi' : A * spatial k + 2 ≤ ⟪X.pos i,n⟫_ℝ :=
      (le_max_right _ _).trans hi
    have hpi := hclose i (by linarith only [hi'])
    -- The global nearest-point bound brings j into the fitted region.
    have hpj1 : dist (X.pos j) (p i).val ≤ 1 := by
      rw [← hji, dist_eq_norm]
      exact hp1 j
    have ht := dist_triangle_right (X.pos i) (X.pos j) (p i).val
    have hj : A * spatial k ≤ ⟪X.pos j,n⟫_ℝ := by
      have hb := real_inner_le_norm (X.pos i - X.pos j) n
      rw [inner_sub_left, hv, mul_one, ← dist_eq_norm] at hb
      linarith only [hi', hb, ht, hpi, hpj1]
    have hpj := hclose j hj
    rw [hji] at hpj
    refine eq_of_dist_lt_one (hreg i (by linarith only [hd])) ?_
    linarith only [ht, hpi, hpj]
  · refine ⟨A * spatial k, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := (hk x.val hx).2 x (hcenter x.val)
    change dist (X.pos i) x.val < A * tolerance k at hi
    have hix := hi.trans hs
    refine ⟨i, eq_of_dist_lt_one (X := checkerboard) (i := x) (j := p i)
      ((rigid_regular checkerboard_rigid x).mono zero_le_one) ?_⟩
    change dist x.val (p i).val < 1
    linarith only [hix, hmin i x, dist_triangle x.val (X.pos i) (p i).val,
      dist_comm x.val (X.pos i)]

end Fixed

end BallRigidity
