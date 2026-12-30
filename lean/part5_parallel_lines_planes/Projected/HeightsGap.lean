-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Array
public import Projected.CombSampling
import all Projected.HarmonicTest

/-!
# Height tests for rows of common step
Version 1.00. Part III, §5. Isolate one reciprocal frequency along each
row and sum over its columns before summing over the live row labels.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps FourierGaps.Line FourierTransform
open scoped SchwartzMap

set_option autoImplicit false

namespace RowArray

/-- Inside the open unit disk the transverse transform is a point mass δ at zero. -/
def TransverseGap (F : Family) (δ d : ℝ) : Prop :=
  ∀ l r : Test, HasCompactSupport l → HasCompactSupport r → InDisk l r 1 →
    HasSum (fun z : Live F × ℤ =>
      (𝓕 l) (d * (z.2 : ℝ) + offset F z.1.val) * (𝓕 r) (height F z.1.val))
      ((δ : ℂ) * l 0 * r 0)

variable {F : Family} {δ d : ℝ}

private theorem TransverseGap.harmonic_gap (hg : TransverseGap F δ d) (hd : 0 < d)
    (k : ℤ) (R : ℝ) (hR : ((k : ℝ) * (1 / d)) ^ 2 + R ^ 2 ≤ 1) :
    heightGap (fun i : Live F => height F i.val)
      (fun i => freq (-((k : ℝ) * (1 / d))) (offset F i.val : ℂ))
      (if k = 0 then δ * d else 0) R := by
  intro r hr hrs
  let q := 1 / d
  have hq : 0 < q := one_div_pos.mpr hd
  -- Compactness gives one axial window for the whole support of r.
  let D := {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1}
  have ho : IsOpen D := isOpen_lt (by fun_prop) continuous_const
  have hsub : ({(k : ℝ) * q} : Set ℝ) ×ˢ tsupport r ⊆ D := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    change s = (k : ℝ) * q at hs
    subst s
    exact (add_lt_add_right (sq_lt_sq' (hrs ht).1 (hrs ht).2) _).trans_le hR
  obtain ⟨U, V, hU, _, hkU, hV, hUV⟩ := generalized_tube_lemma
    isCompact_singleton hr.isCompact ho hsub
  obtain ⟨l, hl, hls, hlk, hlz⟩ := normal_window hq k hU (hkU (Set.mem_singleton _))
  have hD : InDisk l r 1 := fun s hs t ht => @hUV (s, t) ⟨hls hs, hV ht⟩
  have hphase (t : ℝ) :
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (k : ℂ) * (q : ℂ)) =
        freq (-((k : ℝ) * q)) (t : ℂ) := by
    rw [freq]
    congr 1
    push_cast
    ring
  have hrows : HasSum (fun i : Live F =>
      (q : ℂ) * freq (-((k : ℝ) * q)) (offset F i.val : ℂ) * (𝓕 r) (height F i.val))
      ((δ : ℂ) * l 0 * r 0) := by
    refine (hg l r hl hr hD).prod_fiberwise fun i => ?_
    have hs := comb_sampling hq k l hlz (offset F i.val)
    rw [hlk, mul_one, hphase] at hs
    refine (hs.mul_right ((𝓕 r) (height F i.val))).congr_fun fun j => ?_
    rw [show (j : ℝ) / q = d * j by simp [q, div_eq_mul_inv, mul_comm], add_comm]
  have hmass : (q : ℂ)⁻¹ * ((δ : ℂ) * l 0 * r 0) =
      ((if k = 0 then δ * d else 0 : ℝ) : ℂ) * r 0 := by
    by_cases hk : k = 0
    · subst k
      simp only [Int.cast_zero, zero_mul] at hlk
      simp [hlk, q, mul_assoc, mul_left_comm]
    · have hl0 := hlz 0 (Ne.symm hk)
      simp only [Int.cast_zero, zero_mul] at hl0
      simp [hk, hl0]
  rw [← hmass]
  refine (hrows.mul_left (q : ℂ)⁻¹).congr_fun fun i => ?_
  rw [mul_assoc (q : ℂ), inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hq.ne')]

/-- The zero harmonic counts all heights, including repeated rows. -/
theorem TransverseGap.unweighted (hg : TransverseGap F δ d) (hd : 0 < d) :
    heightGap (fun i : Live F => height F i.val) (fun _ => 1) (δ * d) 1 := by
  simpa [freq] using hg.harmonic_gap hd 0 1 (by norm_num)

/-- The negative first harmonic gives the positive shift phase. -/
theorem TransverseGap.weighted (hg : TransverseGap F δ d) (hd : 0 < d)
    (hu : 1 / d ≤ 24 / 25) :
    heightGap (fun i : Live F => height F i.val)
      (fun i => freq (1 / d) (offset F i.val : ℂ)) 0 (Real.sqrt (1 - (1 / d) ^ 2)) := by
  have hq : 0 < 1 / d := one_div_pos.mpr hd
  have hsq : 0 ≤ 1 - (1 / d) ^ 2 := by nlinarith only [hq, hu]
  simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg,
    ite_eq_right (by decide : (-1 : ℤ) ≠ 0)] using
    hg.harmonic_gap hd (-1) (Real.sqrt (1 - (1 / d) ^ 2)) (by
      rw [Real.sq_sqrt hsq]
      norm_num)

end RowArray
end Projected
