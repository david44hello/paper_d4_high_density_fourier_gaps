-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Definitions

/-!
# Local finiteness and limits of translated planar lattices
Version 1.00. Near an independent pair, one finite box of labels suffices
for each compactly supported test, as in FourierGaps.LayerSeries.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality Filter
open scoped Topology

set_option autoImplicit false

private theorem pair_scale_sphere (b : Pair) (c : ℝ)
    (h : ∀ y ∈ Metric.sphere (0 : Fin 2 → ℝ) 1, c ≤ ‖∑ i, y i • b i‖)
    (x : Fin 2 → ℝ) : c * ‖x‖ ≤ ‖∑ i, x i • b i‖ := by
  by_cases hx : x = 0
  · subst x
    simp
  have hx' : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin 2 → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']
  have hscale : (∑ i : Fin 2, (‖x‖⁻¹ • x) i • b i) =
      ‖x‖⁻¹ • (∑ i : Fin 2, x i • b i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul ‖x‖⁻¹ (x i) (b i)
  have h1 := h _ hx'
  rw [hscale, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_eq_div] at h1
  exact (le_div_iff₀ (norm_pos_iff.mpr hx)).mp h1

/-- Independence gives a positive lower bound on the unit sphere,
uniformly for all pairs sufficiently close to the limiting pair. -/
private theorem pair_lower_bound {B : Pair} (hi : LinearIndependent ℝ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in 𝓝 B,
      ∀ x : Fin 2 → ℝ, c * ‖x‖ ≤ ‖∑ i, x i • b i‖ := by
  let S := Metric.sphere (0 : Fin 2 → ℝ) 1
  let W := {w : (Pair × ℝ) × (Fin 2 → ℝ) | w.1.2 < ‖∑ i, w.2 i • w.1.1 i‖}
  have ho : IsOpen W := isOpen_lt (by fun_prop) (by fun_prop)
  have hh : ({(B, (0 : ℝ))} : Set (Pair × ℝ)) ×ˢ S ⊆ W := by
    rintro ⟨b, x⟩ ⟨he, hx⟩
    change b = (B, 0) at he
    subst b
    change 0 < ‖∑ i, x i • B i‖
    apply norm_pos_iff.mpr
    intro hzero
    have hx0 : x = 0 := funext fun i => Fintype.linearIndependent_iff.mp hi x hzero i
    rw [Metric.mem_sphere, dist_zero_right, hx0, norm_zero] at hx
    exact zero_ne_one hx
  obtain ⟨U, V, hu, _, hb, hx, huv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) ho hh
  have ht : Tendsto (fun c : ℝ => (B, c)) (𝓝[>] 0) (𝓝 (B, 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨c, hc, hc'⟩ := ((ht.eventually (hu.eventually_mem (hb rfl))).and
    self_mem_nhdsWithin).exists
  refine ⟨c, hc', ?_⟩
  have hlim : Tendsto (fun b : Pair => (b, c)) (𝓝 B) (𝓝 (B, c)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hlim.eventually (hu.eventually_mem hc)] with b h
  apply pair_scale_sphere
  intro y hy
  exact (show c < ‖∑ i, y i • b i‖ from @huv ((b, c), y) ⟨h, hx hy⟩).le

private theorem pair_window (y : E4) {B : Pair} (hi : LinearIndependent ℝ B) (R : ℝ) :
    ∃ s : Finset Label, ∀ᶠ q in 𝓝 (y, B),
      ∀ z : Label, ‖q.1 + shift₂ q.2 z‖ < R → z ∈ s := by
  obtain ⟨c, hc, hbound⟩ := pair_lower_bound hi
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + (‖y‖ + 1)) / c)
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine ⟨I ×ˢ I, ?_⟩
  have hp : ∀ᶠ q in 𝓝 (y, B), ‖q.1‖ < ‖y‖ + 1 :=
    (continuous_fst.tendsto (y, B)).norm.eventually_lt tendsto_const_nhds
      (lt_add_of_pos_right ‖y‖ zero_lt_one)
  filter_upwards [hp, (continuous_snd.tendsto (y, B)).eventually hbound] with q hq hb
  intro z hz
  let x : Fin 2 → ℝ := ![(z.1 : ℝ), (z.2 : ℝ)]
  have hshift : c * ‖x‖ ≤ ‖shift₂ q.2 z‖ := by
    simpa [Fin.sum_univ_two, x, shift₂] using hb x
  have hx : ‖x‖ < (N : ℝ) := by
    refine lt_trans ((lt_div_iff₀ hc).mpr ?_) hN
    calc
      ‖x‖ * c = c * ‖x‖ := mul_comm _ _
      _ ≤ ‖shift₂ q.2 z‖ := hshift
      _ = ‖q.1 + shift₂ q.2 z - q.1‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖q.1 + shift₂ q.2 z‖ + ‖q.1‖ := norm_sub_le _ _
      _ < R + (‖y‖ + 1) := add_lt_add hz hq
  have hI (m : ℤ) (i : Fin 2) (hm : (m : ℝ) = x i) : m ∈ I := by
    have hm' : |(m : ℝ)| ≤ (N : ℝ) := by
      rw [hm, ← Real.norm_eq_abs]
      exact (norm_le_pi_norm x i).trans hx.le
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact_mod_cast (abs_le.mp hm').1
    · exact_mod_cast (abs_le.mp hm').2
  exact Finset.mem_product.mpr ⟨hI z.1 0 rfl, hI z.2 1 rfl⟩

/-- Only finitely many labels of a translated planar lattice lie in a bounded ball. -/
theorem pair_finite (p : E4) {b : Pair} (hi : LinearIndependent ℝ b) (R : ℝ) :
    {z : Label | ‖p + shift₂ b z‖ < R}.Finite := by
  obtain ⟨s, hs⟩ := pair_window p hi R
  exact s.finite_toSet.subset fun z hz => hs.self_of_nhds z hz

/-- A compactly supported continuous test has convergent sums when the origins
and basis pairs converge and the limiting pair is independent. -/
theorem pair_series_limit {b : ℕ → Pair} {p : ℕ → E4} {B : Pair} {y : E4}
    (hb : Tendsto b atTop (𝓝 B)) (hp : Tendsto p atTop (𝓝 y))
    (hi : LinearIndependent ℝ B) (f : E4 → ℝ) (hf : Continuous f)
    (hk : HasCompactSupport f) :
    Tendsto (fun n => ∑' z : Label, f (p n + shift₂ (b n) z)) atTop
      (𝓝 (∑' z : Label, f (y + shift₂ B z))) := by
  obtain ⟨R, hR⟩ := hk.isCompact.isBounded.subset_ball (0 : E4)
  obtain ⟨s, hs⟩ := pair_window y hi R
  have heq : ∀ᶠ q in 𝓝 (y, B),
      (∑ z ∈ s, f (q.1 + shift₂ q.2 z)) = ∑' z : Label, f (q.1 + shift₂ q.2 z) := by
    filter_upwards [hs] with q hq
    symm
    refine tsum_eq_sum ?_
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    apply hz
    apply hq z
    simpa only [dist_zero_right] using Metric.mem_ball.mp (hR hmem)
  have hsum : Continuous (fun q : E4 × Pair => ∑ z ∈ s, f (q.1 + shift₂ q.2 z)) := by
    unfold shift₂
    fun_prop
  have hpair : Tendsto (fun n => (p n, b n)) atTop (𝓝 (y, B)) := hp.prodMk_nhds hb
  rw [← heq.self_of_nhds]
  exact ((hsum.tendsto (y, B)).comp hpair).congr' (hpair.eventually heq)

end Projected
