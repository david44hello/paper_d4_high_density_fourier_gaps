-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.BandData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace

private theorem scale_diff_fourier {θ ψ : Probe4} {S : ℝ}
    (hs : 0 < S) (hψ : scaledTest θ ψ S) (x : E4) :
    (𝓕 ψ) x = (S ^ 4)⁻¹ • (𝓕 θ) (S⁻¹ • x) := by
  have hs0 : 0 ≤ S := hs.le
  have hdim : Module.finrank ℝ E4 = 4 := by
    simp [finrank_euclideanSpace]
  let f : E4 → ℂ := fun y =>
    Complex.exp (((-2 * π * ⟪y, S⁻¹ • x⟫_ℝ : ℝ) : ℂ) * Complex.I) • θ y
  have hscale : (∫ y : E4, f (S • y)) =
      (S ^ 4)⁻¹ • (∫ y : E4, f y) := by
    simpa only [hdim, inv_pow] using
      Measure.integral_comp_smul_of_nonneg (μ := volume) f S (hR := hs0)
  rw [SchwartzMap.fourier_coe ψ, SchwartzMap.fourier_coe θ,
    Real.fourier_eq', Real.fourier_eq']
  refine Eq.trans ?_ hscale
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hinner : ⟪S • y, S⁻¹ • x⟫_ℝ = ⟪y, x⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  simp only [f, hψ y, hinner]

theorem deltaAt_eq_kernel_sub {θ ψ : Probe4} {S : ℝ}
    (hs : 0 < S) (hθ : scaledTest θ ψ S) (r x : E4) :
    deltaAt θ S r x = kernel ψ (x-r) - kernel ψ x := by
  simp only [deltaAt, scaledDiff, kernel, scale_diff_fourier hs hθ,
    Complex.real_smul, mul_sub, Complex.sub_re, Complex.ofReal_inv]

private theorem scale_diff_decay_le {S : ℝ} (hS : 0 < S) {x z : E4}
    (hz : ‖x‖ ≤ S + 2 * ‖z‖) :
    decay S z 12 ≤ 4096 * decay S x 12 := by
  have hr := div_le_div_of_nonneg_right hz hS.le
  rw [add_div, div_self hS.ne', mul_div_assoc] at hr
  have h : 1 + ‖x‖ / S ≤ 2 * (1 + ‖z‖ / S) := by
    linarith only [hr]
  have hp := pow_le_pow_left₀ (by positivity) h 12
  rw [mul_pow, show (2 : ℝ)^12 = 4096 by norm_num] at hp
  unfold decay
  rw [← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hp

/-- Two mean value estimates on the ball containing the displacement. -/
private theorem scale_diff_taylor {K : E4 → ℝ} (hk : ContDiff ℝ 2 K)
    (x y : E4) {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ z ∈ Metric.closedBall x ‖y-x‖,
      ‖fderiv ℝ (fderiv ℝ K) z‖ ≤ B) :
    |K y - K x - fderiv ℝ K x (y-x)| ≤ B * ‖y-x‖^2 := by
  have hx : x ∈ Metric.closedBall x ‖y-x‖ := by
    rw [Metric.mem_closedBall, dist_self]
    exact norm_nonneg _
  have hy : y ∈ Metric.closedBall x ‖y-x‖ := by
    simp [Metric.mem_closedBall, dist_eq_norm]
  have hdiff : Differentiable ℝ (fderiv ℝ K) := by
    intro z
    have hz : ContDiffAt ℝ 2 K z := hk.contDiffAt
    have h₁ : ContDiffAt ℝ 1 (fderiv ℝ K) z :=
      hz.fderiv_right (m := 1) le_rfl
    exact h₁.differentiableAt one_ne_zero
  have hgrad (z : E4) (hz : z ∈ Metric.closedBall x ‖y-x‖) :
      ‖fderiv ℝ K z - fderiv ℝ K x‖ ≤ B * ‖y-x‖ := by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fderiv ℝ K) (f' := fderiv ℝ (fderiv ℝ K))
      (s := Metric.closedBall x ‖y-x‖)
      (fun u _ => (hdiff u).hasFDerivAt.hasFDerivWithinAt)
      hh (convex_closedBall x ‖y-x‖) hx hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact h.trans (mul_le_mul_of_nonneg_left hz hB)
  let L := fderiv ℝ K x
  have hK : Differentiable ℝ K := hk.differentiable (by decide)
  have hsub (z : E4) :
      HasFDerivAt (fun u => K u - L u) (fderiv ℝ K z - L) z :=
    (hK z).hasFDerivAt.sub (L.hasFDerivAt (x := z))
  rw [map_sub, sub_sub_sub_comm, ← Real.norm_eq_abs, sq, ← mul_assoc]
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun u => K u - L u) (f' := fun u => fderiv ℝ K u - L)
    (s := Metric.closedBall x ‖y-x‖)
    (fun u _ => (hsub u).hasFDerivWithinAt)
    hgrad (convex_closedBall x ‖y-x‖) hx hy

set_option maxHeartbeats 600000 in
theorem delta_gradient {C S : ℝ} {θ ψ : Probe4} (hs : 10 ≤ S) (hc : 0 < C)
    (hθ : scaledTest θ ψ S) (hK : SmoothDecay S C (kernel ψ)) {r : E4} (hr : ‖r‖ ≤ 2)
    (x : E4) :
    |deltaAt θ S r x + grad ψ x r| ≤ 10^6 * C / S^6 * decay S x 12 := by
  have hS : 0 < S := by linarith only [hs]
  have hstep : x - r - x = -r := by abel
  let A : ℝ := C / S^6 * decay S x 12
  have hA : 0 ≤ A := by
    unfold A decay
    positivity
  have hess (z : E4) (hz : z ∈ Metric.closedBall x ‖x-r-x‖) :
      ‖fderiv ℝ (fderiv ℝ (kernel ψ)) z‖ ≤ 4096 * A := by
    rw [Metric.mem_closedBall, dist_eq_norm, hstep, norm_neg] at hz
    have hzx := norm_sub_norm_le x z
    rw [norm_sub_rev x z] at hzx
    have hcmp : ‖x‖ ≤ S + 2 * ‖z‖ := by
      linarith only [hs, hr, hz, hzx, norm_nonneg z]
    refine (hK.2 z).2.2.trans ?_
    unfold A
    rw [mul_left_comm (4096 : ℝ)]
    exact mul_le_mul_of_nonneg_left (scale_diff_decay_le hS hcmp) (by positivity)
  have ht := scale_diff_taylor hK.1 x (x-r) (B := 4096 * A)
    (by positivity) hess
  rw [hstep, map_neg, sub_neg_eq_add, norm_neg] at ht
  rw [deltaAt_eq_kernel_sub hS hθ, grad]
  calc
    _ ≤ 4096 * A * ‖r‖^2 := ht
    _ ≤ 4096 * A * 2^2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg r) hr 2) (by positivity)
    _ ≤ 10^6 * A := by linarith only [hA]
    _ = _ := by
      unfold A
      ring

/-- The first absolute displacement moment at a dyadic scale. -/
theorem displacement_decay_sum :
    ∃ B : ℝ, 0 < B ∧ ∀ {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N), 0 ≤ e →
      ∀ j : ℕ, j ≤ 2*N →
      let S := (2:ℝ)^j
      Summable (fun x : D4 => ‖D.u x‖ * decay S x.val 12) ∧
        (∑' x : D4, ‖D.u x‖ * decay S x.val 12) ≤ B * e * ((N:ℝ)+1) * S^5 := by
  obtain ⟨B, hB, hweight⟩ := weight_sum
  refine ⟨20000000 * B, by positivity, ?_⟩
  intro e δ f N D he j hj S
  have hS : 1 ≤ S := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  let A : ℝ := 20000000 * e * ((N : ℝ)+1) * S
  have hA : 0 ≤ A := by
    unfold A
    positivity
  let u (x : D4) := ‖D.u x‖ * decay S x.val 12
  have hpoint (x : D4) : u x ≤ A * decay S x.val 8 := by
    let t : ℝ := 1 + ‖x.val‖ / S
    have ht : 1 ≤ t := by
      unfold t
      exact le_add_of_nonneg_right (by positivity)
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hu : ‖D.u x‖ ≤ A * t^2 := displacement_growth D he j hj x
    change ‖D.u x‖ * (t^12)⁻¹ ≤ A * (t^8)⁻¹
    calc
      _ ≤ A * t^2 * (t^12)⁻¹ :=
        mul_le_mul_of_nonneg_right hu (by positivity)
      _ = A * (t^10)⁻¹ := by
        have hpow : t^12 = t^10 * t^2 := by ring
        rw [hpow, mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ (by positivity)]
      _ ≤ A * (t^8)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity)
            (pow_le_pow_right₀ ht (by norm_num : 8 ≤ 10))) hA
  have hfinite (F : Finset D4) : (∑ x ∈ F, u x) ≤ A * (B * S^4) := by
    calc
      _ ≤ ∑ x ∈ F, A * decay S x.val 8 :=
        Finset.sum_le_sum fun x _ => hpoint x
      _ = A * (∑ x ∈ F, decay S x.val 8) := by rw [Finset.mul_sum]
      _ ≤ A * (B * S^4) :=
        mul_le_mul_of_nonneg_left (hweight S hS F) hA
  have hu0 (x : D4) : 0 ≤ u x := by
    unfold u decay
    positivity
  have hu : Summable u :=
    summable_of_sum_le hu0 (c := A * (B * S^4)) hfinite
  have htotal : (∑' x : D4, u x) ≤ A * (B * S^4) := by
    have hlim : Tendsto (fun F : Finset D4 => ∑ x ∈ F, u x)
        atTop (𝓝 (∑' x : D4, u x)) := hu.hasSum
    exact le_of_tendsto hlim (Eventually.of_forall hfinite)
  refine ⟨hu, htotal.trans_eq ?_⟩
  unfold A
  ring

set_option maxHeartbeats 600000 in
theorem delta_gradient_sum : ∃ B : ℝ, 0 < B ∧
    ∀ {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N), 0 < e →
    ∀ {C S : ℝ} {θ ψ : Probe4}, S = (2:ℝ)^N → 10 ≤ S → 0 < C →
      scaledTest θ ψ S → SmoothDecay S C (kernel ψ) →
      Summable (sumTerm D D.root.val θ S D.root.val) ∧
      |2 * (∑' x, sumTerm D D.root.val θ S D.root.val x) - avg D ψ D.root.val| ≤
        B * C * e * ((N:ℝ)+1) / S := by
  obtain ⟨A, hA, hdisp⟩ := displacement_decay_sum
  refine ⟨4 * 10^6 * A, by positivity, ?_⟩
  intro e δ f N D he C S θ ψ hSN hs hc hθ hK
  have hS : 0 < S := by linarith only [hs]
  let r : E4 := D.root.val
  have hr : ‖r‖ ≤ 2 := by
    have hsq : ‖r‖^2 = 2 := by
      simpa [r] using (mem_d4Shell_iff.mp D.root.property).2
    nlinarith only [hsq, sq_nonneg (‖r‖ - 2)]
  let u (x : D4) := ‖D.u x‖ * decay S x.val 12
  have hmass : Summable u ∧
      (∑' x : D4, u x) ≤ A * e * ((N : ℝ)+1) * S^5 := by
    unfold u
    rw [hSN]
    exact hdisp D he.le N (by omega)
  obtain ⟨hu, htotal⟩ := hmass
  have hi (x : D4) : |⟪r, D.u x⟫_ℝ| ≤ 2 * ‖D.u x‖ :=
    (abs_real_inner_le_norm r (D.u x)).trans
      (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  let a := sumTerm D r θ S r
  let p (x : D4) := ⟪r, D.u x⟫_ℝ * grad ψ x.val r
  -- The first derivative bound gives absolute convergence of the linear term.
  have hp : Summable p := by
    refine Summable.of_norm_bounded (hu.mul_left (4 * (C / S^5))) fun x => ?_
    have hg : |grad ψ x.val r| ≤ C / S^5 * decay S x.val 12 * 2 := by
      rw [← Real.norm_eq_abs]
      exact ((grad ψ x.val).le_opNorm r).trans
        (mul_le_mul (hK.2 x.val).2.1 hr (norm_nonneg r)
          (by unfold decay; positivity))
    change ‖⟪r, D.u x⟫_ℝ * grad ψ x.val r‖ ≤
      4 * (C / S^5) * (‖D.u x‖ * decay S x.val 12)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hi x) hg (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  let R (x : D4) := a x + p x
  let K : ℝ := 2 * (10^6 * C / S^6)
  have hK0 : 0 ≤ K := by
    unfold K
    positivity
  have hbound (x : D4) : ‖R x‖ ≤ K * u x := by
    change ‖⟪r, D.u x⟫_ℝ * deltaAt θ S r x.val +
      ⟪r, D.u x⟫_ℝ * grad ψ x.val r‖ ≤ K * u x
    rw [← mul_add, Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (hi x) (delta_gradient hs hc hθ hK hr x.val)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold K u
    ring
  have hn : Summable (fun x => ‖R x‖) :=
    Summable.of_nonneg_of_le (fun x => norm_nonneg (R x)) hbound
      (hu.mul_left K)
  have hR : Summable R := Summable.of_norm hn
  have herr : |∑' x, R x| ≤ K * (∑' x, u x) := by
    rw [← Real.norm_eq_abs, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hn).trans
      (hn.tsum_le_tsum hbound (hu.mul_left K))
  -- Subtract the linear term from the remainder to recover the difference.
  have ha : HasSum a ((∑' x, R x) - (∑' x, p x)) := by
    refine (hR.hasSum.sub hp.hasSum).congr_fun ?_
    intro x
    dsimp only [R]
    abel
  refine ⟨ha.summable, ?_⟩
  change |2 * (∑' x, a x) - (-2) * (∑' x, p x)| ≤ _
  rw [ha.tsum_eq, neg_mul, sub_neg_eq_add, ← mul_add, sub_add_cancel,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hfinal := herr.trans (mul_le_mul_of_nonneg_left htotal hK0)
  refine (mul_le_mul_of_nonneg_left hfinal (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  unfold K
  field_simp [hS.ne'] <;> ring

end BallRigidity

end

end
