-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.TailData

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- The same bound works for every translated configuration with a unit gap.
Folding each site to a nearest checkerboard vertex bounds the number in a
fiber by the uniform count estimate. -/
theorem weight_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Config), X.UnitGap → ∀ (y : E4) (S : ℝ), 1 ≤ S →
      ∀ F : Finset X.Site, (∑ i ∈ F, spatialWeight S (X.pos i-y)) ≤ C := by
  obtain ⟨N,hN⟩ := gap_window_bound
  obtain ⟨B,hB,hweight⟩ := weight_sum
  refine ⟨(N:ℝ) * 4096 * B + 1, by positivity, ?_⟩
  intro X hu y S hs F
  have hs0 : 0 < S := by linarith
  have hg := (gap_zero X).mpr hu
  choose p hp hp1 using fun i : X.Site => lattice_nearest (X.pos i - y)
  let V := F.image p
  let W (v : D4) := F.filter fun i => p i = v
  have hc (v : D4) : (W v).card ≤ N := by
    refine le_trans (Finset.card_le_card ?_) (hN X 0 (by norm_num) hg (-(y+v.val)))
    intro i hi
    have hx := hp1 i
    rw [(Finset.mem_filter.mp hi).2] at hx
    change i ∈ (X.translate (-(y+v.val))).window 3
    apply Config.mem_window.mpr
    change ‖X.pos i + -(y+v.val)‖ < 3
    rw [← sub_eq_add_neg, sub_add_eq_sub_sub]
    linarith
  have hw (v : D4) : (∑ i ∈ W v, spatialWeight S (X.pos i-y)) ≤
      (N:ℝ) * 4096 * ((S^4)⁻¹ * decay S v.val 8) := by
    have hw' (i : X.Site) (hi : i ∈ W v) : ‖v.val‖ ≤ ‖X.pos i-y‖ + 1 := by
      have hh := hp1 i
      rw [(Finset.mem_filter.mp hi).2] at hh
      linarith [norm_sub_norm_le v.val (X.pos i-y), norm_sub_rev v.val (X.pos i-y)]
    have hw1 := weight_nonneg hs0 v.val
    calc
      _ ≤ ∑ _i ∈ W v, 4096 * spatialWeight S v.val :=
        Finset.sum_le_sum fun i hi => weight_compare hs (hw' i hi)
      _ = ((W v).card : ℝ) * 4096 * spatialWeight S v.val := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (N:ℝ) * 4096 * spatialWeight S v.val :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc v))
          (by norm_num)) hw1
      _ ≤ _ := by
        unfold spatialWeight decay
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by simp; positivity) (by norm_num))
  calc
    _ = ∑ v ∈ V, ∑ i ∈ W v, spatialWeight S (X.pos i-y) := by
      unfold W
      rw [← Finset.sum_fiberwise_of_maps_to (g := p) (fun i hi => Finset.mem_image_of_mem p hi)]
    _ ≤ ∑ v ∈ V, (N:ℝ) * 4096 * ((S^4)⁻¹ * decay S v.val 8) :=
      Finset.sum_le_sum (fun v _ => hw v)
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hw2 : (∑ v ∈ V, decay S v.val 8) ≤ B*S^4 := hweight S hs V
      have hw3 : (S^4)⁻¹ * (∑ v ∈ V, decay S v.val 8) ≤ B := by
        rw [inv_mul_le_iff₀ (by positivity), mul_comm]
        exact hw2
      exact le_trans (mul_le_mul_of_nonneg_left hw3 (by positivity))
        (le_add_of_nonneg_right zero_le_one)

end BallRigidity
