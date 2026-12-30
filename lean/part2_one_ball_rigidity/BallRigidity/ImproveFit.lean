-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.AnchorFit
public import BallRigidity.AnchorProbe
public import BallRigidity.AnchorLabels
public import BallRigidity.WindowFit

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- A comparison of squared distances on the whole inner half of a
window controls the fit on a ball of one eighth the radius. -/
theorem fit_of_distances {X : Config} {c : E4} {R η q r A : ℝ}
    (W : MatchedWindow X c R η) (hR : 64 ≤ R) (he : η ≤ 1) (hq : q ≤ 1)
    (o : D4) (ho : dist o.val c ≤ 1)
    (a : Fin 4 → Bool → D4) (hr : r = R / 4)
    (ha : ∀ i (σ : Bool), (a i σ).val - o.val =
      r • ((if σ then (1:ℝ) else -1) • gridBasis i))
    (hA : 0 ≤ A) (hs : A/r^2 ≤ 1/50000) (hb : 200*A/r < q)
    (hd : ∀ x y : D4, dist x.val c < R/2 → dist y.val c < R/2 →
      |‖W.z y - W.z x‖^2 - ‖y.val - x.val‖^2| ≤ A) :
    ∃ g, Fits X g c (R/8) q := by
  have hr0 : 0 < r := by linarith
  let U (x : D4) := r⁻¹ • (x.val - o.val)
  let V (x : D4) := r⁻¹ • W.z x
  have hU (x : D4) : ‖U x‖ = r⁻¹ * dist x.val o.val := by
    unfold U
    rw [dist_eq_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
  have inside (x : D4) (hx : ‖U x‖ ≤ 1) : dist x.val c < R/2 := by
    rw [hU, inv_mul_le_iff₀ hr0, mul_one] at hx
    linarith [dist_triangle x.val o.val c]
  have hUa (i : Fin 4) (σ : Bool) : U (a i σ) =
      (if σ then (1:ℝ) else -1) • gridBasis i := by
    unfold U
    rw [ha, inv_smul_smul₀ hr0.ne']
  have inA (i : Fin 4) (σ : Bool) : ‖U (a i σ)‖ ≤ 1 := by
    rw [hUa, anchor_norm]
  have hdist (x y : D4) (hx : ‖U x‖ ≤ 1) (hy : ‖U y‖ ≤ 1) :
      |‖V x - V y‖^2 - ‖U x - U y‖^2| ≤ A/r^2 := by
    have h := hd y x (inside y hy) (inside x hx)
    unfold V U
    rw [← smul_sub, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_smul,
      mul_pow, mul_pow, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (by positivity), inv_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hδ : 0 ≤ A/r^2 := by positivity
  obtain ⟨O,p,hp⟩ := anchor_fit hδ hs (fun i σ => V (a i σ)) (by
    intro i j σ τ
    simpa only [hUa] using hdist _ _ (inA i σ) (inA j τ))
  let g := O.toIsometryEquiv.trans (IsometryEquiv.addRight (r • p - O o.val))
  refine ⟨g, W.small_fit hR he hq o ho g ?_⟩
  intro x hx
  have hx' : ‖U x‖ ≤ 1 := by rw [hU, inv_mul_le_iff₀ hr0, mul_one, hr]; exact hx
  have hz := anchor_probe hδ hs _ O p hp (U x) (V x) hx' (by
    intro i σ
    simpa only [hUa] using hdist _ _ hx' (inA i σ))
  have hid : W.z x - g x.val = r • (V x - (p + O (U x))) := by
    change W.z x - (O x.val + (r • p - O o.val)) = _
    unfold V U
    rw [map_smul, map_sub, smul_sub, smul_add, smul_inv_smul₀ hr0.ne',
      smul_inv_smul₀ hr0.ne']
    abel
  rw [dist_eq_norm, hid, norm_smul, Real.norm_of_nonneg hr0.le]
  refine (mul_le_mul_of_nonneg_left hz hr0.le).trans_lt ?_
  convert hb using 1
  field_simp

theorem improves_of_squared (h : SquaredControl) : ImprovesStandard := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨1000*B, by positivity, ?_⟩
  have hg : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [h, eventually_ge_atTop 1, spatial_top.eventually (eventually_ge_atTop 64),
    tolerance_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)),
    hg.eventually (eventually_ge_atTop (1000000*B))] with k hk hk1 hr ht hg'
  intro X c hu hw hf
  obtain ⟨W⟩ := MatchedWindow.exists_match (by linarith) (tolerance_pos k) ht.le hw hf
  obtain ⟨o,ho⟩ := lattice_round (IsometryEquiv.refl E4) c
  obtain ⟨a,ha⟩ := anchor_labels o k hk1
  have hq : 1000*B/(2:ℝ)^(5*k) ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact (show 1000*B ≤ (2:ℝ)^k by linarith).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  refine fit_of_distances W hr (by linarith) hq o ho a rfl ha
    (by positivity) ?_ ?_ (hk W hu)
  · have hle := hg'.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show k ≤ 21*k by omega))
    unfold spatial
    rw [div_pow, ← pow_mul, show 16*k*2 = 11*k+21*k by omega, pow_add]
    field_simp
    linarith only [hle,hB]
  · unfold spatial
    rw [show 16*k = 11*k+5*k by omega, pow_add]
    field_simp
    linarith only [hB]

end BallRigidity
