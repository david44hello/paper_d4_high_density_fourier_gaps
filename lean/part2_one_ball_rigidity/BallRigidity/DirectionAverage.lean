-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.LossBound
public import BallRigidity.GradientError
public import BallRigidity.TensorAverage

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

theorem direction_average {S C e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N)
    (he : e ≤ 1/1000) (hs : 10 ≤ S) (hδ : 0 ≤ δ) (hd : δ ≤ S⁻¹) (hc : 0 < C)
    {θ : Probe4} (hp : ProbeAt S⁻¹ θ) (hk : SmoothDecay S C (kernel θ))
    (hE : Summable (pointError D S)) {v : E4} (hv : frequency v) :
    avg D θ v ≤ 2 * moment D.X v θ + 2*10^10*C / S^5 * (∑' x, pointError D S x) := by
  have hS : 0 < S := by linarith only [hs]
  have hS1 : 1 ≤ S := by linarith only [hs]
  have h1 : S⁻¹ ≤ 1/10 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hs
  let a (i : D.X.Site) := phase v (D.X.pos i) * probeMoment v θ (D.X.pos i)
  have ha : Summable a :=
    (inward_moment (inv_pos.mpr hS) h1 hδ hd D.gap v hv.1 θ
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).1
  let z : ℂ := ∑' i, a i
  let b (x : D4) := a (D.label x)
  have hb : HasSum b z := D.label.hasSum_iff.mpr ha.hasSum
  have hr : HasSum (fun x : D4 => (b x).re) z.re := by
    have ht : Tendsto (fun F : Finset D4 => ∑ x ∈ F, b x)
        atTop (𝓝 z) := hb
    have hfin (F : Finset D4) :
        (∑ x ∈ F, b x).re = ∑ x ∈ F, (b x).re :=
      map_sum Complex.reCLM b F
    change Tendsto (fun F : Finset D4 => ∑ x ∈ F, (b x).re)
      atTop (𝓝 z.re)
    simpa only [Function.comp_def, hfin] using
      (Complex.continuous_re.tendsto z).comp ht
  let p (x : D4) := ⟪v, D.u x⟫_ℝ * grad θ x.val v
  let r (x : D4) := (b x).re - p x
  let K : ℝ := 10^10*C / S^5
  have hbound (x : D4) : |r x| ≤ K * pointError D S x :=
    slope_error D he hS1 hc hp hk hv x
  have hsum : Summable r := by
    refine Summable.of_norm_bounded (hE.mul_left K) fun x => ?_
    rw [Real.norm_eq_abs]
    exact hbound x
  have hle : (∑' x, r x) ≤ K * (∑' x, pointError D S x) := by
    refine hasSum_le ?_ hsum.hasSum (hE.hasSum.mul_left K)
    intro x
    exact (le_abs_self (r x)).trans (hbound x)
  have hlin : (∑' x, p x) = z.re - (∑' x, r x) := by
    calc
      (∑' x, p x) = ∑' x, ((b x).re - r x) :=
        tsum_congr fun x => (sub_sub_cancel (b x).re (p x)).symm
      _ = _ := (hr.sub hsum.hasSum).tsum_eq
  change -2 * (∑' x, p x) ≤
    2 * (-z.re) + 2*10^10*C / S^5 * (∑' x, pointError D S x)
  rw [hlin]
  calc
    -2 * (z.re - (∑' x, r x)) =
        2 * (-z.re) + 2 * (∑' x, r x) := by ring
    _ ≤ 2 * (-z.re) + 2 * (K * (∑' x, pointError D S x)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by norm_num))
    _ = _ := by
      unfold K
      ring

theorem gradient_sum {S C e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N)
    (hs : 1 ≤ S) (hc : 0 < C) {θ : Probe4} (hk : SmoothDecay S C (kernel θ))
    (hu : Summable (fun x : D4 => ‖D.u x‖ * decay S x.val 12)) :
    Summable (fun x : D4 => ‖D.u x‖ * ‖grad θ x.val‖) := by
  refine Summable.of_nonneg_of_le
    (fun x => mul_nonneg (norm_nonneg (D.u x)) (norm_nonneg (grad θ x.val)))
    (fun x => ?_) (hu.mul_left (C / S^5))
  change ‖D.u x‖ * ‖grad θ x.val‖ ≤
    C / S^5 * (‖D.u x‖ * decay S x.val 12)
  rw [mul_left_comm (C / S^5)]
  exact mul_le_mul_of_nonneg_left (hk.2 x.val).2.1 (norm_nonneg _)

end BallRigidity

end

end
