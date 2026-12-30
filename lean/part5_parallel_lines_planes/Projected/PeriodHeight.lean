-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Planar
public import Projected.CombSampling
import all Projected.HarmonicTest

/-!
# Height tests in a horizontally periodic fiber
Version 1.00. Parts IV and VI. Each index counts one occurrence per period,
so distinct horizontal orbits may contribute at the same height.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierTransform
open scoped InnerProductSpace SchwartzMap

set_option autoImplicit false

namespace DiskGap

variable {X : Config} {S : Set X.Site} {a u : Pair} {q M α : ℝ}
    {I : Type} {t h : I → ℝ}
    (hg : DiskGap X S a q M) (hu : Axes a u) (hα : 0 < α)
    (e : I × ℤ ≃ S)
    (first : ∀ i n, ⟪u 0, X.pos (e (i, n)).val⟫_ℝ = t i + (n : ℝ) / α)
    (second : ∀ i n, ⟪u 1, X.pos (e (i, n)).val⟫_ℝ = h i)

include hg hu hα e first second

private theorem period_harmonic (k : ℤ) (R : ℝ) (hR : ((k : ℝ) * α) ^ 2 + R ^ 2 ≤ M) :
    heightGap h (fun i => verticalPhase ((k : ℝ) * α) (t i))
      (if k = 0 then q / α else 0) R := by
  intro r hr hrs
  -- One horizontal window works over the whole compact vertical support.
  let D := {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < M}
  have ho : IsOpen D := isOpen_lt (by fun_prop) continuous_const
  have hsub : ({(k : ℝ) * α} : Set ℝ) ×ˢ tsupport r ⊆ D := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    change s = (k : ℝ) * α at hs
    subst s
    exact (add_lt_add_right (sq_lt_sq' (hrs hy).1 (hrs hy).2) _).trans_le hR
  obtain ⟨U, V, hU, _, hkU, hV, hUV⟩ := generalized_tube_lemma
    isCompact_singleton hr.isCompact ho hsub
  obtain ⟨l, hl, hls, hlk, hlz⟩ := normal_window hα k hU (hkU (Set.mem_singleton _))
  have hD : InDisk l r M := fun s hs y hy => @hUV (s, y) ⟨hls hs, hV hy⟩
  -- Sum each orbit first, retaining the phase of its representative.
  have hrows : HasSum (fun i : I =>
      (α : ℂ) * verticalPhase ((k : ℝ) * α) (t i) * (𝓕 r) (h i))
      ((q : ℂ) * l 0 * r 0) := by
    refine (e.hasSum_iff.mpr (hg u hu 0 l r hl hr hD)).prod_fiberwise fun i => ?_
    have hs := comb_sampling hα k l hlz (t i)
    have hphase : Complex.exp (-2 * Real.pi * Complex.I * (t i : ℂ) * (k : ℂ) * (α : ℂ)) =
        verticalPhase ((k : ℝ) * α) (t i) := by
      rw [verticalPhase]
      congr 1
      push_cast
      ring
    rw [hlk, mul_one, hphase] at hs
    simpa only [Function.comp_def, planarValue, sub_zero, first, second] using
      hs.mul_right ((𝓕 r) (h i))
  have hmass : (α : ℂ)⁻¹ * ((q : ℂ) * l 0 * r 0) =
      ((if k = 0 then q / α else 0 : ℝ) : ℂ) * r 0 := by
    by_cases hk : k = 0
    · subst k
      simp only [Int.cast_zero, zero_mul] at hlk
      simp [hlk, div_eq_mul_inv, mul_assoc, mul_left_comm]
    · have hl0 := hlz 0 (Ne.symm hk)
      simp only [Int.cast_zero, zero_mul] at hl0
      simp [hk, hl0]
  rw [← hmass]
  refine (hrows.mul_left (α : ℂ)⁻¹).congr_fun fun i => ?_
  rw [mul_assoc (α : ℂ), inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hα.ne')]

/-- The zero horizontal harmonic gives density `q / α` on the height list. -/
theorem period_heightGap (hM : 0 < M) :
    heightGap h (fun _ => 1) (q / α) (Real.sqrt M) := by
  simpa [verticalPhase] using hg.period_harmonic hu hα e first second 0 (Real.sqrt M)
    (by simp [Real.sq_sqrt hM.le])

/-- The first horizontal harmonic gives the phase-weighted gap at zero mass. -/
theorem period_phase_heightGap (hlt : α ^ 2 < M) :
    heightGap h (fun i => verticalPhase α (t i)) 0 (Real.sqrt (M - α ^ 2)) := by
  simpa using hg.period_harmonic hu hα e first second 1 (Real.sqrt (M - α ^ 2)) (by
    rw [Real.sq_sqrt (sub_nonneg.mpr hlt.le)]
    simp)

end DiskGap
end Projected
