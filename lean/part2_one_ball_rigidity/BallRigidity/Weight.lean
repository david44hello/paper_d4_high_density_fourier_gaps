-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Directions

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

/-- Count checkerboard points in a ball using the enclosing integer box. -/
private theorem weight_card_le {r : ℝ} (hr : 1 ≤ r) (F : Finset D4)
    (hF : ∀ x ∈ F, ‖x.val‖ ≤ r) :
    (F.card : ℝ) ≤ (5 * r) ^ 4 := by
  let N : ℕ := ⌈r⌉₊
  have hN : r ≤ (N : ℝ) := Nat.le_ceil r
  have hN' : (N : ℝ) < r + 1 :=
    Nat.ceil_lt_add_one (zero_le_one.trans hr)
  let B : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hB : B.card = (2 * N + 1) ^ 4 := by
    unfold B
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  have hsub : F.image (Subtype.val : D4 → E4) ⊆ B.image intVec := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z, hz, _⟩ := x.property
    refine Finset.mem_image.mpr ⟨z, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
      have hi : |(z i : ℝ)| ≤ (N : ℝ) := by
        rw [← hz i, ← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le x.val i).trans ((hF x hx).trans hN)
      constructor
      · apply (Int.cast_le (R := ℝ)).mp
        rw [Int.cast_neg, Int.cast_natCast]
        exact (abs_le.mp hi).1
      · apply (Int.cast_le (R := ℝ)).mp
        rw [Int.cast_natCast]
        exact (abs_le.mp hi).2
    · ext i
      exact (hz i).symm
  have hval : Function.Injective (Subtype.val : D4 → E4) :=
    Subtype.val_injective
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hval,
    Finset.card_image_of_injective _ intVec_injective] at hcard
  calc
    (F.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr hcard
    _ ≤ (5 * r) ^ 4 := by
      rw [hB]
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hr, hN']) 4

/-- The contribution of one radial bin at scale `S`. -/
private theorem weight_bin_le {S : ℝ} (hS : 1 ≤ S) (n : ℕ)
    (F : Finset D4) (hF : ∀ x ∈ F, ⌊‖x.val‖ / S⌋₊ = n) :
    (∑ x ∈ F, ((1 + ‖x.val‖ / S) ^ 8)⁻¹) ≤
      625 * (1 / (1 + (n : ℝ)) ^ 4) * S ^ 4 := by
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hr : 1 ≤ (1 + (n : ℝ)) * S :=
    one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (Nat.cast_nonneg n)) hS
  have hnorm (x : D4) (hx : x ∈ F) :
      ‖x.val‖ ≤ (1 + (n : ℝ)) * S := by
    have hu : ‖x.val‖ / S < 1 + (n : ℝ) := by
      rw [add_comm (1 : ℝ), ← hF x hx]
      exact Nat.lt_floor_add_one (‖x.val‖ / S)
    exact ((div_lt_iff₀ hSpos).mp hu).le
  have hcard := weight_card_le hr F hnorm
  have hpoint (x : D4) (hx : x ∈ F) :
      ((1 + ‖x.val‖ / S) ^ 8)⁻¹ ≤ ((1 + (n : ℝ)) ^ 8)⁻¹ := by
    have hlo : (n : ℝ) ≤ ‖x.val‖ / S := by
      rw [← hF x hx]
      exact Nat.floor_le (by positivity)
    exact inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hlo) 8)
  calc
    (∑ x ∈ F, ((1 + ‖x.val‖ / S) ^ 8)⁻¹) ≤
        ∑ _x ∈ F, ((1 + (n : ℝ)) ^ 8)⁻¹ :=
      Finset.sum_le_sum hpoint
    _ = (F.card : ℝ) * ((1 + (n : ℝ)) ^ 8)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * ((1 + (n : ℝ)) * S)) ^ 4 * ((1 + (n : ℝ)) ^ 8)⁻¹ :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 625 * (1 / (1 + (n : ℝ)) ^ 4) * S ^ 4 := by
      have hn : 1 + (n : ℝ) ≠ 0 := by positivity
      field_simp [hn] <;> ring

theorem weight_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℝ), 1 ≤ S →
      ∀ F : Finset D4, (∑ x ∈ F, ((1 + ‖x.val‖/S) ^ 8)⁻¹) ≤ C * S^4 := by
  let q : ℕ → ℝ := fun n => 625 * (1 / (1 + (n : ℝ)) ^ 4)
  have hq : Summable q := by
    have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((4 : ℕ) : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have hs : Summable (fun n : ℕ => 1 / (1 + (n : ℝ)) ^ 4) := by
      simpa only [Nat.cast_add, Nat.cast_one, Real.rpow_natCast, add_comm] using
        (summable_nat_add_iff 1).mpr hp
    exact hs.mul_left 625
  have hqpos (n : ℕ) : 0 < q n := by
    unfold q
    positivity
  have hpos : 0 < ∑' n, q n :=
    (hqpos 0).trans_le (hq.le_tsum 0 (fun n _ => (hqpos n).le))
  refine ⟨∑' n, q n, hpos, ?_⟩
  intro S hS F
  let k : D4 → ℕ := fun x => ⌊‖x.val‖ / S⌋₊
  let J : Finset ℕ := F.image k
  have hmaps : ∀ x ∈ F, k x ∈ J :=
    fun x hx => Finset.mem_image_of_mem k hx
  calc
    (∑ x ∈ F, ((1 + ‖x.val‖ / S) ^ 8)⁻¹) =
        ∑ n ∈ J, ∑ x ∈ F.filter (fun x => k x = n),
          ((1 + ‖x.val‖ / S) ^ 8)⁻¹ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := k) hmaps]
    _ ≤ ∑ n ∈ J, q n * S ^ 4 := by
      refine Finset.sum_le_sum fun n _ => ?_
      refine weight_bin_le hS n (F.filter (fun x => k x = n)) ?_
      intro x hx
      exact (Finset.mem_filter.mp hx).2
    _ = (∑ n ∈ J, q n) * S ^ 4 := by
      rw [Finset.sum_mul]
    _ ≤ (∑' n, q n) * S ^ 4 :=
      mul_le_mul_of_nonneg_right
        (hq.sum_le_tsum J (fun n _ => (hqpos n).le)) (by positivity)

end BallRigidity

end

end
