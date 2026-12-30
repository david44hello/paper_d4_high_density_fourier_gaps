-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Charts
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Pointwise Taylor bounds on retained charts

Changing squared length displaces a label along its ray. The whole segment
stays at least half the original distance from the origin, so the second
derivative retains arbitrary polynomial decay there. The linear coefficient
uses only the derivative in the dilation direction.
-/

@[expose] public section
noncomputable section
namespace Annular
open Real
open scoped SchwartzMap

variable {f : ℝ → 𝓢(V, ℂ)}

/-- One extra power of decay of the first derivative pays for evaluating it
on the label itself. This estimate also holds at the origin. -/
theorem SchwartzBound.dilationTerm_decay (hb : SchwartzBound f) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ v : V,
      |dilationTerm (f T) v| ≤ C * ((1 + ‖v‖) ^ N)⁻¹ := by
  obtain ⟨A, hA⟩ := hb (N + 1) 1
  refine ⟨max A 1, lt_max_of_lt_right zero_lt_one, fun T hT v => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  have hd : |dilationTerm (f T) v| ≤ ‖fderiv ℝ (f T) v‖ * ‖v‖ :=
    (Complex.abs_re_le_norm _).trans ((fderiv ℝ (f T) v).le_opNorm v)
  calc
    _ ≤ (1 + ‖v‖) ^ N * (‖fderiv ℝ (f T) v‖ * (1 + ‖v‖)) := by
      exact mul_le_mul_of_nonneg_left
        (hd.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)))
        (by positivity)
    _ = (1 + ‖v‖) ^ (N + 1) * ‖iteratedFDeriv ℝ 1 (f T) v‖ := by
      rw [norm_iteratedFDeriv_one, pow_succ, mul_assoc, mul_comm ‖fderiv ℝ (f T) v‖]
    _ ≤ max A 1 := (hA T hT v).trans (le_max_left _ _)

/-- Control the second derivative in terms of the original label, even when
the point of evaluation is closer to the origin. -/
private lemma hessian_decay (hb : SchwartzBound f) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ v x : V, ‖v‖ / 2 ≤ ‖x‖ →
      ‖fderiv ℝ (fderiv ℝ (f T)) x‖ ≤ C * ((1 + ‖v‖) ^ N)⁻¹ := by
  obtain ⟨A, hA⟩ := hb N 2
  have hpos : 0 < max A 1 := lt_max_of_lt_right zero_lt_one
  refine ⟨2 ^ N * max A 1, by positivity, fun T hT v x hx => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀' (by positivity),
    ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  calc
    _ ≤ (2 * (1 + ‖x‖)) ^ N * ‖iteratedFDeriv ℝ 2 (f T) x‖ := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith only [hx]) N) (norm_nonneg _)
    _ ≤ 2 ^ N * max A 1 := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hA T hT x).trans (le_max_left _ _)) (by positivity)

/-- Two mean value inequalities on the same segment give the quadratic
remainder for the first order expansion. -/
private lemma segment_remainder (g : 𝓢(V, ℂ)) (v w : V) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ segment ℝ v w, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M) :
    ‖g w - g v - fderiv ℝ g v (w - v)‖ ≤ M * ‖w - v‖ ^ 2 := by
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    ((g.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable_one
  have hs : Convex ℝ (segment ℝ v w) := convex_segment v w
  have hv := left_mem_segment ℝ v w
  have hdiff (x) (hx : x ∈ segment ℝ v w) :
      ‖fderiv ℝ g x - fderiv ℝ g v‖ ≤ M * ‖w - v‖ :=
    (hs.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hd y) hbound hv hx).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hx) hM)
  rw [sq, ← mul_assoc]
  exact hs.norm_image_sub_le_of_norm_fderiv_le' (fun x _ => g.differentiable x)
    hdiff hv (right_mem_segment ℝ v w)

/-- The exact identity for the square-root error is
`√(1+t) - 1 - t/2 = -(√(1+t) - 1)^2/2`. -/
private lemma sqrt_step {t : ℝ} (ht : |t| ≤ 3 / 4) :
    |√(1 + t) - 1| ≤ 1 / 2 ∧ |√(1 + t) - 1| ≤ |t| ∧
      |√(1 + t) - 1 - t / 2| ≤ t ^ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  have hs := sq_sqrt (show 0 ≤ 1 + t by linarith only [hl])
  have hprod : (√(1 + t) - 1) * (√(1 + t) + 1) = t := by linarith only [hs]
  have hd : |√(1 + t) - 1| ≤ |t| := by
    calc
      _ ≤ |√(1 + t) - 1| * |√(1 + t) + 1| := by
        apply le_mul_of_one_le_right (abs_nonneg _)
        exact (le_add_of_nonneg_left (sqrt_nonneg _)).trans (le_abs_self _)
      _ = |t| := by rw [← abs_mul, hprod]
  refine ⟨?_, hd, ?_⟩
  · have hlow : 1 / 2 ≤ √(1 + t) := le_sqrt_of_sq_le (by linarith only [hl])
    have hhigh : √(1 + t) ≤ 3 / 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hu]⟩
    exact abs_le.mpr ⟨by linarith only [hlow], by linarith only [hhigh]⟩
  · have he : √(1 + t) - 1 - t / 2 = -((√(1 + t) - 1) ^ 2 / 2) := by
      linarith only [hs]
    rw [he, abs_neg, abs_of_nonneg (by positivity)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs, sq_abs] at hsq
    exact (div_le_self (sq_nonneg _) (by norm_num)).trans hsq

/-- On the chart, the displacement has length at most half the original
radius and at most the absolute squared-length error. -/
private lemma shell_step {v : V} {z : ℝ} (hv : 1 ≤ ‖v‖) (hz : |z| ≤ 3 / 4 * ‖v‖ ^ 2) :
    let t := z / ‖v‖ ^ 2
    let a := √(1 + t)
    ‖a • v - v‖ ≤ ‖v‖ / 2 ∧ ‖a • v - v‖ ≤ |z| ∧ |a - 1 - t / 2| ≤ z ^ 2 := by
  intro t a
  have hv' : 0 < ‖v‖ := zero_lt_one.trans_le hv
  have ht : |t| = |z| / ‖v‖ ^ 2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖v‖)]
  obtain ⟨hhalf, hlin, hquad⟩ := sqrt_step (t := t) (by
    rw [ht, div_le_iff₀ (by positivity)]
    exact hz)
  have hnorm : ‖a • v - v‖ = |a - 1| * ‖v‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul, sub_smul, one_smul]
  rw [hnorm]
  refine ⟨?_, ?_, hquad.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_right hhalf hv'.le).trans_eq (by ring)
  · have h : |t| ≤ |z| / ‖v‖ := by
      rw [ht]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hv' (by nlinarith only [hv])
    exact (mul_le_mul_of_nonneg_right (hlin.trans h) hv'.le).trans_eq (div_mul_cancel₀ _ hv'.ne')
  · have h : |t| ≤ |z| := ht.trans_le (div_le_self (abs_nonneg _) (one_le_pow₀ hv))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Taylor expansion in the squared-length error, uniformly over a bounded
Schwartz family. Only the restriction to the ray through the label is used. -/
theorem SchwartzBound.shellChange_taylor (hb : SchwartzBound f) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ v : V, 1 ≤ ‖v‖ → ∀ z : ℝ,
      |z| ≤ 3 / 4 * ‖v‖ ^ 2 →
      |shellChange (f T) v z - (dilationTerm (f T) v / (2 * ‖v‖ ^ 2)) * z| ≤
        C * ((1 + ‖v‖) ^ N)⁻¹ * z ^ 2 := by
  obtain ⟨A, hA, hsecond⟩ := hessian_decay hb N
  obtain ⟨B, hB, hfirst⟩ := hb.dilationTerm_decay N
  refine ⟨A + B, add_pos hA hB, fun T hT v hv z hz => ?_⟩
  let t := z / ‖v‖ ^ 2
  let a := √(1 + t)
  let q := ((1 + ‖v‖) ^ N)⁻¹
  let D := dilationTerm (f T) v
  obtain ⟨hhalf, hlen, hstep⟩ := shell_step hv hz
  have hseg (x) (hx : x ∈ segment ℝ v (a • v)) :
      ‖fderiv ℝ (fderiv ℝ (f T)) x‖ ≤ A * q := by
    apply hsecond T hT v x
    have hdist := (norm_sub_le_of_mem_segment hx).trans hhalf
    rw [norm_sub_rev] at hdist
    linarith only [hdist, norm_sub_norm_le v x]
  have hM : 0 ≤ A * q := by unfold q; positivity
  have hTaylor : |shellChange (f T) v z - (a - 1) * D| ≤ A * q * z ^ 2 := by
    have hsq : ‖a • v - v‖ ^ 2 ≤ z ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hlen 2
    have h := (Complex.abs_re_le_norm _).trans
      ((segment_remainder (f T) v (a • v) hM hseg).trans (mul_le_mul_of_nonneg_left hsq hM))
    rw [Complex.sub_re, Complex.sub_re, show a • v - v = (a - 1) • v by
      rw [sub_smul, one_smul], map_smul (fderiv ℝ (f T) v), Complex.smul_re, smul_eq_mul] at h
    exact h
  calc
    _ = |(shellChange (f T) v z - (a - 1) * D) + (a - 1 - t / 2) * D| := by
      unfold t D
      congr 1
      rw [div_eq_mul_inv (dilationTerm (f T) v), mul_inv_rev, div_eq_mul_inv z]
      ring
    _ ≤ |shellChange (f T) v z - (a - 1) * D| + |(a - 1 - t / 2) * D| :=
      abs_add_le _ _
    _ ≤ A * q * z ^ 2 + z ^ 2 * (B * q) := by
      rw [abs_mul]
      exact add_le_add hTaylor
        (mul_le_mul hstep (hfirst T hT v) (abs_nonneg _) (sq_nonneg _))
    _ = (A + B) * q * z ^ 2 := by ring

end Annular
