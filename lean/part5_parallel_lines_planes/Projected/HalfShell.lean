-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.DualPoint
public import Projected.Detection

/-!
# Doubling a transverse spectral point
Version 1.00. Part I, §3. On either axial shell, the vector of height
`2 * q` along the normal belongs to the lifted lattice.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace

set_option autoImplicit false

/-- The sum of squares modulo four counts odd coordinates, so all four have the same parity. -/
private theorem shell_parity {z : Fin 4 → ℤ} (hz : ∑ i, z i ^ 2 = 4) (i : Fin 4) :
    Even (z i - z 0) := by
  have square (a : ℤ) : a ^ 2 % 4 = a % 2 := by
    rcases Int.even_or_odd a with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [show (t + t) ^ 2 = 4 * t ^ 2 by ring]
      omega
    · rw [show (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 by ring]
      omega
  rw [Fin.sum_univ_four] at hz
  have h₀ := square (z 0)
  have h₁ := square (z 1)
  have h₂ := square (z 2)
  have h₃ := square (z 3)
  apply Int.even_iff.mpr
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> omega

/-- On the second shell every checkerboard pairing is even, so halving is allowed. -/
private theorem shell_pairing {y w : E4} (hy : y ∈ D4) (hw : w ∈ D4)
    (hs : ‖y‖ ^ 2 = 2 ∨ ‖y‖ ^ 2 = 4) :
    ∃ n : ℤ, (2 / ‖y‖ ^ 2) * ⟪y, w⟫_ℝ = (n : ℝ) := by
  obtain ⟨z, hz, _⟩ := hy
  obtain ⟨u, hu, he⟩ := hw
  have hpair : ⟪y, w⟫_ℝ = ((∑ i, z i * u i : ℤ) : ℝ) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hz, hu, mul_comm]
  rw [hpair]
  rcases hs with hs | hs
  · exact ⟨∑ i, z i * u i, by rw [hs, div_self (by norm_num), one_mul]⟩
  have hsq : ∑ i, z i ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq] at hs
    simp only [hz, Real.norm_eq_abs, sq_abs] at hs
    exact_mod_cast hs
  have hd : Even (∑ i, (z i - z 0) * u i) :=
    Finset.even_sum _ fun i _ => (shell_parity hsq i).mul_right _
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hd
  have hp := hd.add (he.mul_left (z 0))
  rw [sub_add_cancel] at hp
  obtain ⟨k, hk⟩ := hp
  refine ⟨k, ?_⟩
  rw [hs, hk, Int.cast_add]
  ring

variable {b : Frame} {v α : E4} {q : ℝ}

/-- Transport the integral pairings back to the dual basis of the lift. -/
private theorem axial_mem_orbit {a : Basis4} (hi : LinearIndependent ℝ a)
    {U : E4 ≃ₗᵢ[ℝ] E4} (hU : U '' dual4 a = D4) {y : E4} (hy : y ∈ dual4 a)
    (hs : ‖y‖ ^ 2 = 2 ∨ ‖y‖ ^ 2 = 4) :
    (2 / ‖y‖ ^ 2) • y ∈ orbit4 a := by
  obtain ⟨_, _, horbit, hdual⟩ := dual_basis4 a hi
  have hmap (x : E4) (hx : x ∈ dual4 a) : U x ∈ D4 :=
    hU ▸ Set.mem_image_of_mem U hx
  rw [← hdual]
  intro i
  have hw : dualBasis4 a hi i ∈ dual4 a := by
    rw [← horbit]
    exact orbit4_mem _ _
  rw [real_inner_smul_left]
  simpa only [U.norm_map, U.inner_map_map] using
    shell_pairing (hmap y hy) (hmap _ hw) (by simpa only [U.norm_map] using hs)

/-- Doubling any admissible transverse frequency gives a frame shift. -/
theorem dualPoint_double (hn : NormalFrame v b) (hm : MinLength (Set.range (shift b)) 1)
    (hq : 0 < q) (hd : q * covol b = 1 / 2) (hhalf : 1 / 2 ≤ q)
    (ha : ⟪v, α⟫_ℝ = 0) (hs : ∀ m, 1 - q ^ 2 ≤ ‖α - shift b m‖ ^ 2) :
    (2 : ℝ) • α ∈ Set.range (shift b) := by
  obtain ⟨U, hU⟩ := dualPoint_isometry hn hm hq hd hhalf ha hs
  have hi := (dualPoint_volume hn hq hd ha).1
  have hy := dualPoint_mem hn hq ha
  have hlen : ‖(1 / q) • v‖ ^ 2 = (1 / q) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, hn.1, mul_one, sq_abs]
  have hv := axial_mem_orbit hi hU hy (by
    rw [hlen]
    exact dualPoint_sq hn hm hq hd hhalf ha hs)
  rw [hlen, smul_smul, show 2 / (1 / q) ^ 2 * (1 / q) = 2 * q by field_simp] at hv
  have hg : α + q • v ∈ orbit4 (extend4 (α + q • v) b) :=
    orbit4_mem (extend4 (α + q • v) b) 0
  have hx := orbit4_add (orbit4_zsmul hg 2) (orbit4_neg hv)
  rw [Int.cast_ofNat, smul_add, smul_smul, add_neg_cancel_right] at hx
  obtain ⟨n, m, he⟩ := (extend_orbit _ _ _).mp hx
  have hheight := congrArg (fun x : E4 => ⟪v, x⟫_ℝ) he
  have hnq : (n : ℝ) * q = 0 := by
    simpa [inner_add_right, real_inner_smul_right, ha, hn.1, shift, inner_sum, hn.2.2]
      using hheight
  rw [(mul_eq_zero.mp hnq).resolve_right hq.ne', zero_smul, zero_add] at he
  exact ⟨m, he⟩

end Projected
