-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Definitions
public import Projected.ArcPair
public import FourierGaps.Frame
public import FourierGaps.SliceMode

/-!
# From saturated normal phases to a lattice of lines
Version 1.00. Part IV, Section 10. Recover the phase at each occurrence and
remove the affine dependence of the normal coordinate on the plane label.
-/

@[expose] public section
noncomputable section
namespace Projected

set_option autoImplicit false

open D4GaussianOptimality FourierGaps FourierGaps.Line
open scoped InnerProductSpace

/-- Equality in the triangle inequality for weighted unit phases. Projecting
onto the prescribed phase would strictly decrease the sum if even one
positive weight had a different phase. -/
theorem weighted_phase_eq {ι : Type*} {w : ι → ℝ} {u : ι → ℂ} {q : ℝ} {A : ℂ}
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ‖u i‖ = 1) (hA : ‖A‖ = 1)
    (hs : HasSum w q) (hp : HasSum (fun i => (w i : ℂ) * u i) ((q : ℂ) * A))
    {i : ι} (hi : 0 < w i) : u i = A := by
  have hproj : HasSum (fun j => w j * ⟪A, u j⟫_ℝ) q := by
    simpa only [← Complex.real_smul, innerSL_apply_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hA, one_pow, mul_one] using (innerSL ℝ A).hasSum hp
  have hle (j : ι) : ⟪A, u j⟫_ℝ ≤ 1 := real_inner_le_one_of_norm_eq_one hA (hu j)
  by_contra hne
  have hlt : ⟪A, u i⟫_ℝ < 1 := (hle i).lt_of_ne fun he =>
    hne ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hA (hu i)).mp he).symm
  exact (lt_irrefl q) (hasSum_lt (fun j => mul_le_of_le_one_right (hw j) (hle j))
    (mul_lt_of_lt_one_right hi hlt) hproj hs)

/-- The last reciprocal vector subtracts the two slopes of the normal coordinate. -/
def saturationFrame (a : Pair) (ν : E4) (c₀ c₁ : ℝ) : Frame :=
  ![a 0, a 1, ν - c₀ • a 0 - c₁ • a 1]

variable {a : Pair} {ν : E4}

/-- The shear leaves the Gram determinant equal to that of the orthogonal extension. -/
theorem saturationFrame_det (hν : horizontal a ν) (c₀ c₁ : ℝ) :
    (Matrix.gram ℝ (saturationFrame a ν c₀ c₁)).det =
      (Matrix.gram ℝ a).det * ‖ν‖ ^ 2 := by
  simp only [saturationFrame, Matrix.det_fin_three, Matrix.det_fin_two, Matrix.gram_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_comm (a 0) ν, real_inner_comm (a 1) ν, hν 0, hν 1,
    real_inner_self_eq_norm_sq]
  ring

theorem saturationFrame_covol (hν : horizontal a ν) (c₀ c₁ : ℝ) :
    covol (saturationFrame a ν c₀ c₁) = area a * ‖ν‖ := by
  change Real.sqrt (Matrix.gram ℝ (saturationFrame a ν c₀ c₁)).det = _
  rw [saturationFrame_det hν, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Matrix.det_fin_two]
  simp [area, Matrix.gram_apply, real_inner_comm (a 0) (a 1), pow_two]

variable {X : Config} {p : E4} {f : X.Site → Label}

/-- A normal coordinate affine modulo one on the plane labels supplies the
third reciprocal vector. Both density and normal length may attain one. -/
theorem lines_of_affine_normal (ha : LinearIndependent ℝ a) (hd : area a ≤ 1)
    (hf : ∀ i, ⟪a 0, X.pos i - p⟫_ℝ = ((f i).1 : ℝ) ∧
               ⟪a 1, X.pos i - p⟫_ℝ = ((f i).2 : ℝ))
    (hν : horizontal a ν) (hne : ν ≠ 0) (hk : ‖ν‖ ≤ 1) {t c₀ c₁ : ℝ}
    (hn : ∀ i, ∃ n : ℤ, ⟪ν, X.pos i⟫_ℝ =
      t + c₀ * (f i).1 + c₁ * (f i).2 + (n : ℝ)) : Lines 1 X := by
  refine ⟨saturationFrame a ν c₀ c₁, ?_, ?_, ?_⟩
  · apply Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ)
    rw [saturationFrame_det hν]
    exact mul_ne_zero (Matrix.posDef_gram_iff_linearIndependent.mpr ha).det_pos.ne'
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
  · rw [saturationFrame_covol hν]
    exact (mul_le_of_le_one_left (norm_nonneg ν) hd).trans hk
  intro k i j
  have h₀ : ⟪a 0, X.pos i - X.pos j⟫_ℝ = ((f i).1 : ℝ) - (f j).1 := by
    rw [← sub_sub_sub_cancel_right (X.pos i) (X.pos j) p, inner_sub_right, (hf i).1, (hf j).1]
  have h₁ : ⟪a 1, X.pos i - X.pos j⟫_ℝ = ((f i).2 : ℝ) - (f j).2 := by
    rw [← sub_sub_sub_cancel_right (X.pos i) (X.pos j) p, inner_sub_right, (hf i).2, (hf j).2]
  fin_cases k
  · exact ⟨(f i).1 - (f j).1, by rw [Int.cast_sub]; exact h₀⟩
  · exact ⟨(f i).2 - (f j).2, by rw [Int.cast_sub]; exact h₁⟩
  · obtain ⟨m, hm⟩ := hn i
    obtain ⟨n, hn'⟩ := hn j
    refine ⟨m - n, ?_⟩
    change ⟪ν - c₀ • a 0 - c₁ • a 1, X.pos i - X.pos j⟫_ℝ = _
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      h₀, h₁, inner_sub_right, hm, hn', Int.cast_sub]
    ring

variable {A : Label → ℂ}

/-- Lift the constant phase at the origin and both character frequencies.
The slopes change sign because the transform uses the negative normal. -/
theorem ArcBox.affine_normal (hbox : ArcBox A) (hA : ∀ z, ‖A z‖ = 1)
    (hp : ∀ i, phase4 (-ν) (X.pos i) = A (f i)) :
    ∃ t c₀ c₁ : ℝ, ∀ i, ∃ n : ℤ, ⟪ν, X.pos i⟫_ℝ =
      t + c₀ * (f i).1 + c₁ * (f i).2 + (n : ℝ) := by
  obtain ⟨s, _, r, _, hc⟩ := hbox.character hA
  let t := Complex.arg (A (0, 0)) / (2 * Real.pi)
  have ht : t * (2 * Real.pi) = Complex.arg (A (0, 0)) :=
    div_mul_cancel₀ _ Real.two_pi_pos.ne'
  have hzero : A (0, 0) = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
    have he : 2 * Real.pi * Complex.I * (t : ℂ) =
        (Complex.arg (A (0, 0)) : ℂ) * Complex.I := by
      rw [← ht]
      push_cast
      ring
    rw [he]
    simpa only [hA, Complex.ofReal_one, one_mul] using
      (Complex.norm_mul_exp_arg_mul_I (A (0, 0))).symm
  refine ⟨-t, -s, -r, fun i => ?_⟩
  have hz : ∃ m : ℤ, ⟪-ν, X.pos i⟫_ℝ - (t + s * (f i).1 + r * (f i).2) = (m : ℝ) := by
    rw [← exp_two_pi_I_mul_real_eq_one_iff, Complex.ofReal_sub, mul_sub,
      Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    change phase4 (-ν) (X.pos i) = _
    rw [hp i, hc, hzero, freq, freq, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  obtain ⟨m, hm⟩ := hz
  refine ⟨-m, ?_⟩
  rw [inner_neg_left] at hm
  rw [Int.cast_neg, ← hm]
  ring

/-- The two isolated atoms give the total weight and weighted phase sum on
each fiber. The averaging weights may be chosen separately at every site. -/
theorem lines_of_saturated_fibers (ha : LinearIndependent ℝ a) (hd : area a ≤ 1)
    (hf : ∀ i, ⟪a 0, X.pos i - p⟫_ℝ = ((f i).1 : ℝ) ∧
               ⟪a 1, X.pos i - p⟫_ℝ = ((f i).2 : ℝ))
    (hν : horizontal a ν) (hne : ν ≠ 0) (hk : ‖ν‖ ≤ 1)
    (hbox : ArcBox A) (hA : ∀ z, ‖A z‖ = 1)
    (hs : ∀ z, ∀ i : {i // f i = z}, ∃ (w : {j // f j = z} → ℝ) (q : ℝ),
      (∀ j, 0 ≤ w j) ∧ 0 < w i ∧ HasSum w q ∧
      HasSum (fun j => (w j : ℂ) * phase4 (-ν) (X.pos j.val)) ((q : ℂ) * A z)) :
    Lines 1 X := by
  have hp (i : X.Site) : phase4 (-ν) (X.pos i) = A (f i) := by
    obtain ⟨w, q, hw, hi, hq, hpq⟩ := hs (f i) ⟨i, rfl⟩
    exact weighted_phase_eq (u := fun j : {j // f j = f i} => phase4 (-ν) (X.pos j.val))
      hw (fun _ => phase_norm _ _) (hA _) hq hpq hi
  obtain ⟨t, c₀, c₁, hn⟩ := hbox.affine_normal hA hp
  exact lines_of_affine_normal ha hd hf hν hne hk hn

end Projected
