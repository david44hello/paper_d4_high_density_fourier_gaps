-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Definitions
public import D4GaussianOptimality.Proofs.AppendixQ_Kernel

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem rigid_regular {X : Config} (hr : X.Rigid) : Regular X 0 := by
  obtain ⟨g, e, hpos⟩ := hr
  intro i
  let d : X.Site → E4 := fun j => (e i : E4) - (e j : E4)
  have hd (j : X.Site) : dist (X.pos i) (X.pos j) = ‖d j‖ := by
    rw [hpos i, hpos j, g.dist_eq, dist_eq_norm]
  constructor
  · intro j hji
    have hne : d j ≠ 0 := by
      change (e i : E4) - (e j : E4) ≠ 0
      apply sub_ne_zero.mpr
      intro h
      exact hji (e.injective (Subtype.ext h.symm))
    have hmem : d j ∈ D4 := d4_sub_mem (e i).property (e j).property
    obtain ⟨m, hm⟩ := d4_norm_sq_even (d j) hmem
    have hp : (0 : ℝ) < (m : ℝ) := by
      linarith only [hm, pow_pos (norm_pos_iff.mpr hne) 2]
    have hm1 : 1 ≤ m :=
      Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hp.ne')
    have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    rw [sub_zero, hd j, hm]
    linarith only [hm1']
  · let φ : ↥(d4Shell 1) → X.Site := fun r =>
      e.symm ⟨(e i : E4) - r.val,
        d4_sub_mem (e i).property (mem_d4Shell_iff.mp r.property).1⟩
    have hφ (r : ↥(d4Shell 1)) : d (φ r) = r.val := by
      simp only [d, φ, Equiv.apply_symm_apply, sub_sub_cancel]
    have hinj : Function.Injective φ := by
      intro r s hrs
      apply Subtype.ext
      exact (hφ r).symm.trans ((congrArg d hrs).trans (hφ s))
    let F : Finset X.Site := (d4Shell 1).attach.image φ
    have hF (j : X.Site) (hj : j ∈ F) :
        dist (X.pos i) (X.pos j) ^ 2 = 2 := by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
      rw [hd, hφ]
      simpa using ((mem_d4Shell_iff (m := 1)).mp r.property).2
    refine ⟨F, ?_, ?_, ?_⟩
    · unfold F
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, card_d4Shell_one]
    · intro hi
      have h := hF i hi
      norm_num [dist_self] at h
    · intro j hj
      simpa only [add_zero] using (hF j hj).le

theorem regular_sep {X : Config} {e b : ℝ} (he : e ≤ b) (hb : b ≤ 1)
    (hb0 : 0 ≤ b) (hr : Regular X e) : Separated X b := by
  intro i j hij
  have hs : 1 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [sub_sq, Real.sq_sqrt (by norm_num)]
  nlinarith only [he, (hr i).1 j hij.symm,
    mul_le_mul_of_nonneg_right hb hb0, mul_le_mul_of_nonneg_right hs hb0]

end BallRigidity
