-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.UniformWeight

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Sum on the whole configuration and bound the contribution of sites
outside an arbitrary finite window with the indicated margin. -/
theorem uniform_tails :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Config), X.UnitGap → ∀ (y : E4) (S : ℝ), 1 ≤ S →
    Summable (fun i => spatialWeight S (X.pos i-y)) ∧
    (∑' i, spatialWeight S (X.pos i-y)) ≤ C ∧
    ∀ (R : ℝ), 1 ≤ R → ∀ F : Finset X.Site, (∀ i ∉ F, R/32 ≤ ‖X.pos i-y‖) →
      ∀ (f : X.Site → ℂ) (A : ℝ), 0 ≤ A →
        (∀ i, ‖f i‖ ≤ A * spatialWeight S (X.pos i-y)) →
        Summable f ∧ ‖(∑' i, f i) - ∑ i ∈ F, f i‖ ≤ A*C*(S/R)^8 := by
  obtain ⟨B, hb, h⟩ := weight_bound
  let C : ℝ := 33^12 * B
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro X hu y S hs
  have hw (r : ℝ) (hr : 1 ≤ r) :
      Summable (fun i => spatialWeight r (X.pos i-y)) ∧
      (∑' i, spatialWeight r (X.pos i-y)) ≤ B := by
    have hpos := zero_lt_one.trans_le hr
    have hsum : Summable (fun i => spatialWeight r (X.pos i-y)) :=
      summable_of_sum_le (fun i => weight_nonneg hpos _) (h X hu y r hr)
    exact ⟨hsum, le_of_tendsto hsum.hasSum (Eventually.of_forall (h X hu y r hr))⟩
  obtain ⟨hS, hbound⟩ := hw S hs
  refine ⟨hS, hbound.trans (le_mul_of_one_le_left hb.le (by norm_num)), ?_⟩
  intro R hr F hF f A hA hf
  have hfs := Summable.of_norm_bounded (hS.mul_left A) hf
  refine ⟨hfs, ?_⟩
  let K := A * (33^12 * (S/R)^8)
  have hk : 0 ≤ K := by unfold K; positivity
  have hout : ∀ᶠ G : Finset X.Site in atTop,
      ‖(∑ i ∈ G, f i) - ∑ i ∈ F, f i‖ ≤ K*B := by
    filter_upwards [eventually_ge_atTop F] with G hG
    rw [← Finset.sum_sdiff hG, add_sub_cancel_right]
    refine (norm_sum_le (G \ F) f).trans ?_
    have hterm (i : X.Site) (hi : i ∈ G \ F) :
        ‖f i‖ ≤ K * spatialWeight R (X.pos i-y) := by
      refine (hf i).trans ?_
      unfold K
      rw [mul_assoc A]
      exact mul_le_mul_of_nonneg_left
        (outside_weight (by linarith) (by linarith) (hF _ (Finset.mem_sdiff.mp hi).2)) hA
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h X hu y R hr _) hk
  have hlim : Tendsto (fun G : Finset X.Site => ∑ i ∈ G, f i) atTop (𝓝 (∑' i, f i)) :=
    hfs.hasSum
  exact (le_of_tendsto (hlim.sub_const _).norm hout).trans_eq (by unfold K C; ring)

end BallRigidity
