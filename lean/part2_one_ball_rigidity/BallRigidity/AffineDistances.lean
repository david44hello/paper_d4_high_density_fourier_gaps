-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Stretch
public import BallRigidity.RigidShell

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem affine_distances {X : Config} (g : X.Site ≃ D4) (F : Matrix (Fin 4) (Fin 4) ℝ)
    (hpos : ∀ i, X.pos i = F.toEuclideanLin (g i : E4))
    {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 1+1/20)
    (hb : ∀ x : E4, (t⁻¹)^2 * ‖x‖^2 ≤ ‖F.toEuclideanLin x‖^2 ∧
      ‖F.toEuclideanLin x‖^2 ≤ t^6 * ‖x‖^2)
    (hl : longRoot ∈ d4Shell 1 ∧ ‖F.toEuclideanLin longRoot‖^2 = 2*t^6) :
    Regular X (2*t^6-2) ∧ ∀ e : ℝ, e < 2*t^6-2 → ¬ Regular X e := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hlo : 2 - (2*t^6-2) ≤ (t⁻¹)^2 * 2 := by
    have h26 : t^2 ≤ t^6 := pow_le_pow_right₀ ht (by norm_num)
    have hsum : 2 ≤ t^2 + (t⁻¹)^2 := by
      nlinarith only [sq_nonneg (t - t⁻¹), mul_inv_cancel₀ ht0.ne']
    linarith only [h26, hsum]
  -- Give the undeformed checkerboard the same site labels as X.
  let v : X.Site → E4 := fun i => (g i : E4)
  have hv : Function.Injective v := by
    intro i j hij
    exact g.injective (Subtype.ext hij)
  let Y : Config := ⟨X.Site, v, fun r =>
    (checkerboard.finite r).preimage (f := g) g.injective.injOn⟩
  have hY : Regular Y 0 :=
    rigid_regular (X := Y) ⟨IsometryEquiv.refl E4, g, fun _ => rfl⟩
  have hmin (i j : X.Site) (hji : j ≠ i) : 2 ≤ ‖v i - v j‖^2 := by
    have h := (hY i).1 j hji
    rw [sub_zero, dist_eq_norm] at h
    exact h
  have hd (i j : X.Site) :
      dist (X.pos i) (X.pos j) = ‖F.toEuclideanLin (v i - v j)‖ := by
    simp only [dist_eq_norm, hpos, v, map_sub]
  constructor
  · intro i
    constructor
    · intro j hji
      rw [hd]
      exact hlo.trans ((mul_le_mul_of_nonneg_left (hmin i j hji)
        (sq_nonneg (t⁻¹))).trans (hb (v i - v j)).1)
    · obtain ⟨S, hcard, hi, hnear⟩ := (hY i).2
      refine ⟨S, hcard, hi, ?_⟩
      intro j hj
      have h : ‖v i - v j‖^2 ≤ 2 := by
        have h := hnear j hj
        rw [add_zero, dist_eq_norm] at h
        exact h
      rw [hd]
      calc
        _ ≤ t^6 * ‖v i - v j‖^2 := (hb (v i - v j)).2
        _ ≤ t^6 * 2 := mul_le_mul_of_nonneg_left h (pow_nonneg ht0.le 6)
        _ = 2 + (2*t^6-2) := by ring
  · intro e he hr
    have hgap : 2*t^6 < (t⁻¹)^2 * 4 := by
      have h8 : t^8 < 2 :=
        (pow_le_pow_left₀ ht0.le ht' 8).trans_lt (by norm_num)
      rw [mul_comm ((t⁻¹)^2) 4, inv_pow, ← div_eq_mul_inv,
        lt_div_iff₀ (pow_pos ht0 2)]
      nlinarith only [h8]
    let o : X.Site := g.symm ⟨0, d4_zero_mem⟩
    have ho : v o = 0 := by
      simp only [v, o, Equiv.apply_symm_apply]
    obtain ⟨S, hcard, hoS, hnear⟩ := (hr o).2
    have hlt (j : X.Site) (hj : j ∈ S) :
        ‖F.toEuclideanLin (v j)‖^2 < 2*t^6 := by
      have h := hnear j hj
      rw [hd, ho, zero_sub, map_neg, norm_neg] at h
      linarith only [h, he]
    -- Every qualifying label at the origin belongs to the first shell.
    have hsub : S.image v ⊆ d4Shell 1 := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hjo : j ≠ o := fun h => hoS (h ▸ hj)
      have hlow := hmin o j hjo
      rw [ho, zero_sub, norm_neg] at hlow
      have hhigh : ‖v j‖^2 < 4 := by
        refine lt_of_mul_lt_mul_left ?_ (sq_nonneg (t⁻¹))
        exact (hb (v j)).1.trans_lt ((hlt j hj).trans hgap)
      have hmem : v j ∈ D4 := (g j).property
      obtain ⟨m, hm⟩ := d4_norm_sq_even (v j) hmem
      have hm1 : 1 ≤ m := by
        have h : (1 : ℝ) ≤ (m : ℝ) := by linarith only [hm, hlow]
        exact_mod_cast h
      have hm2 : m < 2 := by
        have h : (m : ℝ) < 2 := by linarith only [hm, hhigh]
        exact_mod_cast h
      have hm' : m = 1 := by omega
      rw [hm'] at hm
      exact mem_d4Shell_iff.mpr ⟨hmem, hm⟩
    -- The 24 distinct labels exhaust the shell, including the long root.
    have heq : S.image v = d4Shell 1 := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      exact le_of_eq (by
        rw [Finset.card_image_of_injective _ hv, hcard, card_d4Shell_one])
    have hlong : longRoot ∈ S.image v := by
      rw [heq]
      exact hl.1
    obtain ⟨j, hj, hjl⟩ := Finset.mem_image.mp hlong
    have h := hlt j hj
    rw [hjl, hl.2] at h
    exact (lt_irrefl _ h)

end BallRigidity
