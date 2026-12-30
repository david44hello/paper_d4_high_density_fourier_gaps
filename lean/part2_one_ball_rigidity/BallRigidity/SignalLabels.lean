-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SignalData
public import BallRigidity.LabelImag

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

namespace Frame

variable {n : E4} (V : Frame n) (T : TimeProfile) (Q : Screen)

private theorem signal_hasSum_component {ι : Type} {f : ι → ℂ} {z : ℂ}
    (L : ℂ →L[ℝ] ℝ) (h : HasSum f z) :
    HasSum (fun i => L (f i)) (L z) := by
  have ht : Tendsto (fun F : Finset ι => ∑ i ∈ F, f i)
      atTop (𝓝 z) := h
  have hfin (F : Finset ι) :
      L (∑ i ∈ F, f i) = ∑ i ∈ F, L (f i) :=
    map_sum L f F
  change Tendsto (fun F : Finset ι => ∑ i ∈ F, L (f i))
    atTop (𝓝 (L z))
  simpa only [Function.comp_def, hfin] using
    (L.continuous.tendsto z).comp ht

theorem effect_sum {X : Config} (D : Fixed X n)
    (hc : compareSmall D T.A Q.K)
    (hs : ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop, ∀ R : ℝ, P^64 ≤ R → ∀ y : E4,
      SmallSum (fun i => V.signal T Q P R (X.pos i-y) (D.u i)) (C * spectralError P R)) :
    V.SumControl T Q D := by
  obtain ⟨C, hC, hcomp⟩ := hc
  obtain ⟨B, hB, hsig⟩ := hs
  refine ⟨B + 2 * π * C, by positivity, ?_⟩
  filter_upwards [hcomp, hsig, D.imag_label T Q] with P hcmp hsg hlab
  intro R hR y hy
  obtain ⟨hx, hd, hdiff⟩ := hcmp R hR y
  obtain ⟨hz, hbound⟩ := hsg R hR y
  have hR0 : 0 ≤ R := le_trans (by positivity : 0 ≤ P^64) hR
  let s : ℂ := ∑' i : X.Site, V.signal T Q P R (X.pos i-y) (D.u i)
  let a : ℂ := ∑' i : X.Site, packet n T.A Q.K P R (X.pos i-y)
  let b : ℂ := ∑' x : D4, packet n T.A Q.K P R (x.val-y)
  have hshift (i : X.Site) : X.pos i - y - D.u i = (D.label i).val - y := by
    unfold Fixed.u
    abel
  have hre := signal_hasSum_component Complex.reCLM hz.hasSum
  have him := signal_hasSum_component Complex.imCLM hx.hasSum
  have hlabel := hlab R hR y hy hd
  have he : HasSum (fun i => V.effect T Q P R (X.pos i-y) (D.u i))
      (s.re - 2 * π * R * (a.im - b.im)) := by
    simp only [effect, hshift]
    exact hre.sub ((him.sub hlabel).mul_left (2 * π * R))
  have hsre : s.re ≤ B * spectralError P R :=
    (Complex.re_le_norm s).trans hbound
  have hneg : -(a.im - b.im) ≤ ‖a - b‖ := by
    rw [← Complex.sub_im]
    exact (neg_le_abs _).trans (Complex.abs_im_le_norm _)
  have hcorr : R * (-(a.im - b.im)) ≤ C * spectralError P R :=
    (mul_le_mul_of_nonneg_left hneg hR0).trans hdiff
  refine ⟨he.summable, ?_⟩
  rw [he.tsum_eq]
  calc
    s.re - 2 * π * R * (a.im - b.im)
        = s.re + 2 * π * (R * (-(a.im - b.im))) := by ring
    _ ≤ B * spectralError P R + 2 * π * (C * spectralError P R) :=
      add_le_add hsre (mul_le_mul_of_nonneg_left hcorr (by positivity))
    _ = (B + 2 * π * C) * spectralError P R := by ring

end Frame

end BallRigidity

end

end
