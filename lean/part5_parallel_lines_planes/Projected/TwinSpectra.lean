-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Harmonics
public import Projected.Collapse

/-!
# Transverse spectra of twin combs
Version 1.00. Part V, §4. Sample the two progressions separately so that
coincident shifts contribute twice.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierTransform
open scoped InnerProductSpace SchwartzMap

set_option autoImplicit false

variable {W : ℝ} {k : ℕ}

private theorem twin_sampling {S : Type} {y : S → ℝ} {t τ : ℝ}
    (hW : 0 < W) (ht : TwinBases W y t τ) (φ : Test)
    (hφ : φ ((k : ℤ) * W) = 1) (hz : ∀ n : ℤ, n ≠ k → φ (n * W) = 0) :
    HasSum (fun i => (𝓕 φ) (y i))
      ((W : ℂ) * (verticalPhase W t ^ k + verticalPhase W (t + τ) ^ k)) := by
  have sample (s : ℝ) : HasSum (fun n : ℤ => (𝓕 φ) (s + (n : ℝ) / W))
      ((W : ℂ) * verticalPhase W s ^ k) := by
    have h := comb_sampling hW (k : ℤ) φ hz s
    rw [hφ, mul_one] at h
    have he : harmonic W (k : ℤ) s = verticalPhase W s ^ k := by
      rw [harmonic, verticalPhase, ← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [← he]
    exact h
  obtain ⟨_, _, e, he⟩ := ht
  let d := (Equiv.boolProdEquivSum ℤ).symm.trans ((Equiv.prodComm Bool ℤ).trans e)
  rw [mul_add]
  apply d.hasSum_iff.mp
  refine HasSum.sum ?_ ?_
  · refine (sample t).congr_fun fun n => ?_
    change (𝓕 φ) (y (e (n, false))) = _
    simp [he]
  · refine (sample (t + τ)).congr_fun fun n => ?_
    change (𝓕 φ) (y (e (n, true))) = _
    simp [he, add_right_comm t τ]

/-- The sum of the two phase powers has the transverse gap at harmonic `k`. -/
theorem twin_boxGap {X : Config} {v p : E4} {b : Frame}
    (hg : X.UnitGap) (hn : NormalFrame v b)
    (hf : ∀ i j, ∃ n : ℤ, ⟪b j, X.pos i - p⟫_ℝ = (n : ℝ))
    (hW : 0 < W) (hk : k ≠ 0) (t τ : (Fin 3 → ℤ) → ℝ)
    (ht : ∀ i, TwinBases W (fun j : lineSites X b p i => ⟪v, X.pos j.val - p⟫_ℝ)
      (t i) (τ i)) :
    BoxGap₃ (fun z => verticalPhase W (t (labels z)) ^ k +
      verticalPhase W (t (labels z) + τ (labels z)) ^ k)
      (b 0) (b 1) (b 2) (1 - ((k : ℝ) * W) ^ 2) := by
  have hs : FiberSample X b v p W (k : ℤ) (fun z => (W : ℂ) *
      (verticalPhase W (t (labels z)) ^ k +
        verticalPhase W (t (labels z) + τ (labels z)) ^ k)) := by
    intro m φ hφ hz
    simpa only [Equiv.apply_symm_apply] using twin_sampling hW (ht m) φ hφ hz
  have hgap := sample_boxGap hg hn hf hW (Int.natCast_ne_zero.mpr hk) hs
  rw [Int.cast_natCast] at hgap
  intro f g h hfc hgc hhc ht'
  have hsum := (hgap f g h hfc hgc hhc ht').mul_left (W : ℂ)⁻¹
  rw [mul_zero] at hsum
  refine hsum.congr_fun fun z => ?_
  rw [mul_assoc (W : ℂ), inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hW.ne')]

end Projected
