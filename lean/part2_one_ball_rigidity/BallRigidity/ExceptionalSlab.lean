-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Exceptional

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem slab_support {X : Config} {e R : ℝ} (hr : 0 < R) {n : E4} (hn : ‖n‖ = 1)
    {a b : ℝ} (h : ∀ i, ¬ RegularAt X e i → a ≤ ⟪X.pos i,n⟫_ℝ ∧ ⟪X.pos i,n⟫_ℝ ≤ b) :
    SupportedAt X e R (fun _ => b-a) := by
  intro i hi
  refine ⟨n, hn, ?_⟩
  intro j _ hj _
  rw [inner_sub_left]
  exact (sub_le_sub (h j hj).2 (h i hi).1).trans
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hr.le))

theorem convex_support {X : Config} {e R : ℝ} (hr : 0 < R)
    (h : ∀ i, ¬ RegularAt X e i → ∃ n : E4, ‖n‖ = 1 ∧ ∀ j, ¬ RegularAt X e j →
      ⟪X.pos j,n⟫_ℝ ≤ ⟪X.pos i,n⟫_ℝ) : SupportedAt X e R (fun _ => 0) := by
  intro i hi
  obtain ⟨n, hn, hplane⟩ := h i hi
  refine ⟨n, hn, ?_⟩
  intro j _ hj _
  rw [inner_sub_left]
  exact (sub_nonpos.mpr (hplane j hj)).trans
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hr.le))

/-- Moving from a nearest point along any segment in the convex set
gives the variational inequality for the displacement vector. -/
private theorem nearest_inner_nonpos {C : Set E4} (hc : Convex ℝ C)
    {x q : E4} (hq : q ∈ C) (hmin : ∀ z ∈ C, ‖x - q‖ ≤ ‖x - z‖)
    {y : E4} (hy : y ∈ C) : ⟪x - q, y - q⟫_ℝ ≤ 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hbound : 2 * ⟪x - q, y - q⟫_ℝ ≤ (0 : ℝ) * ‖y - q‖ ^ 2 := by
    refine ge_of_tendsto (ht.mul_const (‖y - q‖ ^ 2)) ?_
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hpos, hsmall] with t ht0 ht1
    have hseg : (1 - t) • q + t • y ∈ C :=
      hc hq hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hmin _ hseg) 2
    have hvec : x - ((1 - t) • q + t • y) = x - q - t • (y - q) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hvec, norm_sub_sq_real (x - q) (t • (y - q)), norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right] at hsq
    change 2 * ⟪x - q, y - q⟫_ℝ ≤ t * ‖y - q‖ ^ 2
    apply le_of_mul_le_mul_left _ ht0
    nlinarith only [hsq]
  linarith only [hbound]

/-- An exterior point admits a unit separating normal obtained from
a nearest point of the closed convex set. -/
private theorem exterior_unit_normal {C : Set E4} (hC : IsClosed C)
    (hc : Convex ℝ C) {p x : E4} (hp : p ∈ C) (hx : x ∉ C) :
    ∃ n : E4, ‖n‖ = 1 ∧ ∀ y ∈ C, ⟪y,n⟫_ℝ ≤ ⟪x,n⟫_ℝ := by
  let K : Set E4 := Metric.closedBall x (dist p x) ∩ C
  have hK : IsCompact K :=
    (isCompact_closedBall x (dist p x)).of_isClosed_subset
      (Metric.isClosed_closedBall.inter hC) (fun _ hz => hz.1)
  have hne : K.Nonempty := ⟨p, Metric.mem_closedBall.mpr le_rfl, hp⟩
  have hcont : Continuous (fun z : E4 => ‖x - z‖) :=
    (continuous_const.sub continuous_id).norm
  obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hbest (z : E4) (hz : z ∈ C) : ‖x - q‖ ≤ ‖x - z‖ := by
    by_cases h : dist z x ≤ dist p x
    · exact hmin (show z ∈ K from ⟨Metric.mem_closedBall.mpr h, hz⟩)
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm x q, dist_comm x z]
    exact (Metric.mem_closedBall.mp hq.1).trans (le_of_not_ge h)
  have hxq : x ≠ q := by
    intro he
    apply hx
    rw [he]
    exact hq.2
  have hpos : 0 < ‖x - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxq)
  refine ⟨‖x - q‖⁻¹ • (x - q), ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']
  intro y hy
  have hproj := nearest_inner_nonpos hc hq.2 hbest hy
  rw [real_inner_comm, inner_sub_left] at hproj
  have hself : 0 ≤ ⟪x - q, x - q⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  rw [inner_sub_left] at hself
  rw [real_inner_smul_right, real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left
    ((sub_nonpos.mp hproj).trans (sub_nonneg.mp hself))
    (inv_nonneg.mpr hpos.le)

/-- Every frontier point of a closed convex set in four-dimensional
Euclidean space has a supporting plane with a unit normal. -/
theorem supporting_plane_of_mem_frontier {C : Set E4} (hC : IsClosed C)
    (hc : Convex ℝ C) {p : E4} (hp : p ∈ frontier C) :
    ∃ n : E4, ‖n‖ = 1 ∧ ∀ y ∈ C, ⟪y,n⟫_ℝ ≤ ⟪p,n⟫_ℝ := by
  have hmem : p ∈ C := by
    rw [← hC.closure_eq]
    exact hp.1
  have hout : p ∈ closure (Cᶜ) := by
    rw [closure_compl]
    exact hp.2
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp hout
  choose u hu hsep using fun k : ℕ =>
    exterior_unit_normal hC hc hmem (show x k ∉ C from hx k)
  have hunit (k : ℕ) : u k ∈ Metric.sphere (0 : E4) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact hu k
  obtain ⟨n, hn, s, hs, ht⟩ :=
    (isCompact_sphere (0 : E4) 1).tendsto_subseq (x := u) hunit
  rw [Metric.mem_sphere, dist_zero_right] at hn
  refine ⟨n, hn, ?_⟩
  intro y hy
  have hleft : Tendsto (fun k => ⟪y, u (s k)⟫_ℝ) atTop (𝓝 (⟪y,n⟫_ℝ)) :=
    (tendsto_const_nhds (x := y)).inner (𝕜 := ℝ) ht
  have hright : Tendsto (fun k => ⟪x (s k), u (s k)⟫_ℝ) atTop (𝓝 (⟪p,n⟫_ℝ)) :=
    (hlim.comp hs.tendsto_atTop).inner (𝕜 := ℝ) ht
  exact le_of_tendsto_of_tendsto hleft hright
    (Eventually.of_forall fun k => hsep (s k) y hy)

/-- Exceptional sites on the frontier of a closed convex set satisfy
the supporting plane hypothesis of `convex_support`. -/
theorem frontier_supporting_planes {X : Config} {e : ℝ} {C : Set E4}
    (hC : IsClosed C) (hc : Convex ℝ C)
    (h : ∀ i, ¬ RegularAt X e i → X.pos i ∈ frontier C) :
    ∀ i, ¬ RegularAt X e i → ∃ n : E4, ‖n‖ = 1 ∧ ∀ j, ¬ RegularAt X e j →
      ⟪X.pos j,n⟫_ℝ ≤ ⟪X.pos i,n⟫_ℝ := by
  intro i hi
  obtain ⟨n, hn, hplane⟩ := supporting_plane_of_mem_frontier hC hc (h i hi)
  refine ⟨n, hn, ?_⟩
  intro j hj
  apply hplane
  rw [← hC.closure_eq]
  exact (h j hj).1

theorem frontier_support {X : Config} {e R : ℝ} (hr : 0 < R) {C : Set E4}
    (hC : IsClosed C) (hc : Convex ℝ C)
    (h : ∀ i, ¬ RegularAt X e i → X.pos i ∈ frontier C) :
    SupportedAt X e R (fun _ => 0) :=
  convex_support hr (frontier_supporting_planes hC hc h)

end BallRigidity
