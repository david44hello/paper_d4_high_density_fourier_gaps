-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.BandData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical SchwartzMap ContDiff

private lemma multiplier_weight_bound (f : Probe4) (k n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i : ℕ, i ≤ n → ∀ x : E4,
      (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ i f x‖ ≤ A := by
  let p : Seminorm ℝ Probe4 :=
    (Finset.Iic (k, n)).sup fun q => SchwartzMap.seminorm ℝ q.1 q.2
  have hp : 0 ≤ p f := apply_nonneg _ _
  refine ⟨2 ^ k * p f, by positivity, fun i hi x => ?_⟩
  exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n))
    (k := k) (n := i) le_rfl hi f x

/-- Each derivative of the dilation contributes a factor of `‖t‖`.
The constant term disappears after the first differentiation. -/
private lemma multiplier_norm_dilate (t : ℝ) (x : E4) (j : ℕ)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E4 → F) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (a : F) (ha : j = 0 → a = 0) :
    ‖iteratedFDeriv ℝ j (fun y : E4 => a - f (t • y)) x‖ =
      ‖t‖ ^ j * ‖iteratedFDeriv ℝ j f (t • x)‖ := by
  induction j generalizing F with
  | zero =>
    simp only [ha rfl, norm_iteratedFDeriv_zero, zero_sub, norm_neg,
      pow_zero, one_mul]
  | succ j ih =>
    let L : E4 →L[ℝ] E4 := t • ContinuousLinearMap.id ℝ E4
    have hdf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) :=
      hf.fderiv_right (by simp)
    have hd : fderiv ℝ (fun y : E4 => a - f (t • y)) =
        t • (fun y : E4 => (0 : E4 →L[ℝ] F) - fderiv ℝ f (t • y)) := by
      funext y
      have hc : HasFDerivAt (fun _ : E4 => a) (0 : E4 →L[ℝ] F) y := by
        apply hasFDerivAt_const
      have hfy := (hf.differentiable (by simp) (L y)).hasFDerivAt
      have hcomp : (fderiv ℝ f (L y)).comp L = t • fderiv ℝ f (L y) := by
        apply ContinuousLinearMap.ext
        intro v
        change fderiv ℝ f (L y) (t • v) = t • fderiv ℝ f (L y) v
        exact map_smul _ _ _
      have hsub : HasFDerivAt (fun z : E4 => a - f (t • z))
          (0 - (fderiv ℝ f (L y)).comp L) y :=
        hc.sub (hfy.comp y L.hasFDerivAt)
      change fderiv ℝ (fun z : E4 => a - f (t • z)) y =
        t • ((0 : E4 →L[ℝ] F) - fderiv ℝ f (L y))
      rw [hsub.fderiv, hcomp, smul_sub, smul_zero]
    have hs : ContDiffAt ℝ j
        (fun y : E4 => (0 : E4 →L[ℝ] F) - fderiv ℝ f (t • y)) x := by
      have h : ContDiff ℝ (⊤ : ℕ∞)
          (fun y : E4 => (0 : E4 →L[ℝ] F) - fderiv ℝ f (t • y)) :=
        contDiff_const.sub (hdf.comp L.contDiff)
      exact (h.of_le (mod_cast le_top)).contDiffAt
    have hstep :
        ‖iteratedFDeriv ℝ j
          (fun y : E4 => (0 : E4 →L[ℝ] F) - fderiv ℝ f (t • y)) x‖ =
        ‖t‖ ^ j * ‖iteratedFDeriv ℝ j (fderiv ℝ f) (t • x)‖ := by
      apply ih
      · exact hdf
      · exact fun _ => rfl
    rw [← norm_iteratedFDeriv_fderiv, hd, iteratedFDeriv_const_smul_apply hs,
      norm_smul, hstep, norm_iteratedFDeriv_fderiv, pow_succ]
    ring

private lemma multiplier_factor_bound (φ : Probe4) (h0 : φ 0 = 1) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ j : ℕ, j ≤ n → ∀ x : E4,
        ‖iteratedFDeriv ℝ j (fun y : E4 => 1 - φ (t • y)) x‖ ≤
          B * t * (1 + ‖x‖) := by
  obtain ⟨B, hB, hb⟩ := multiplier_weight_bound φ 0 (n + 1)
  have hφ (j : ℕ) (hj : j ≤ n + 1) (y : E4) :
      ‖iteratedFDeriv ℝ j φ y‖ ≤ B := by
    simpa only [pow_zero, one_mul] using hb j hj y
  have hd (y : E4) : ‖fderiv ℝ φ y‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_one] using hφ 1 (by omega) y
  refine ⟨B, hB, fun t ht ht1 j hj x => ?_⟩
  cases j with
  | zero =>
    have hmv : ‖φ 0 - φ (t • x)‖ ≤ B * ‖(0 : E4) - t • x‖ :=
      (convex_univ : Convex ℝ (Set.univ : Set E4)).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => (φ.smooth 1).differentiable (by simp) y)
        (fun y _ => hd y) (Set.mem_univ _) (Set.mem_univ _)
    rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hmv
    rw [norm_iteratedFDeriv_zero]
    calc
      ‖1 - φ (t • x)‖ ≤ B * (t * ‖x‖) := hmv
      _ = B * t * ‖x‖ := (mul_assoc _ _ _).symm
      _ ≤ B * t * (1 + ‖x‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
          (mul_nonneg hB ht.le)
  | succ j =>
    rw [multiplier_norm_dilate t x (j + 1) (φ : E4 → ℂ) φ.smooth'
      (1 : ℂ) (by simp), Real.norm_eq_abs, abs_of_pos ht]
    have hpow : t ^ (j + 1) ≤ t := by
      rw [pow_succ]
      exact mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le ht1)
    calc
      t ^ (j + 1) * ‖iteratedFDeriv ℝ (j + 1) φ (t • x)‖ ≤ t * B :=
        mul_le_mul hpow (hφ (j + 1) (by omega) (t • x)) (norm_nonneg _) ht.le
      _ = B * t := mul_comm _ _
      _ ≤ B * t * (1 + ‖x‖) :=
        le_mul_of_one_le_right (mul_nonneg hB ht.le)
          (le_add_of_nonneg_right (norm_nonneg x))

theorem modified_seminorm (θ φ : Probe4) (h0 : φ 0 = 1) (m n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : Probe4) (t : ℝ), 0 < t → t ≤ 1 → modified θ φ ψ t →
      SchwartzMap.seminorm ℝ m n ψ ≤ C*t := by
  obtain ⟨A, hA, hθ⟩ := multiplier_weight_bound θ (m + 1) n
  obtain ⟨B, hB, hφ⟩ := multiplier_factor_bound φ h0 n
  let C : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * B
  have hC : 0 ≤ C :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hA) hB
  refine ⟨C + 1, by positivity, fun ψ t ht ht1 hψ => ?_⟩
  let L : E4 →L[ℝ] E4 := t • ContinuousLinearMap.id ℝ E4
  let g : E4 → ℂ := fun y => 1 - φ (t • y)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_const.sub (φ.smooth'.comp L.contDiff)
  have heq : (ψ : E4 → ℂ) = fun y : E4 => θ y * g y :=
    funext fun y => hψ y
  refine SchwartzMap.seminorm_le_bound ℝ m n ψ (by positivity) fun x => ?_
  rw [heq]
  have hprod := norm_iteratedFDeriv_mul_le (n := n)
    (θ.smooth'.of_le (mod_cast le_top))
    (hg.of_le (mod_cast le_top)) x le_rfl
  refine (mul_le_mul_of_nonneg_left hprod (pow_nonneg (norm_nonneg x) m)).trans ?_
  have hCt : C * t ≤ (C + 1) * t :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht.le
  refine le_trans ?_ hCt
  dsimp only [C]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : ‖x‖ ^ m ≤ (1 + ‖x‖) ^ m :=
    pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) m
  have hgi : ‖iteratedFDeriv ℝ (n - i) g x‖ ≤ B * t * (1 + ‖x‖) :=
    hφ t ht ht1 (n - i) (Nat.sub_le n i) x
  calc
    ‖x‖ ^ m * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i θ x‖ *
        ‖iteratedFDeriv ℝ (n - i) g x‖)
        ≤ (1 + ‖x‖) ^ m * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i θ x‖ *
            (B * t * (1 + ‖x‖))) :=
      mul_le_mul hpow (mul_le_mul_of_nonneg_left hgi (by positivity))
        (by positivity) (by positivity)
    _ = (n.choose i : ℝ) *
        ((1 + ‖x‖) ^ (m + 1) * ‖iteratedFDeriv ℝ i θ x‖) * B * t := by
      rw [pow_succ]
      ring
    _ ≤ (n.choose i : ℝ) * A * B * t :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hθ i hin x) (Nat.cast_nonneg _)) hB) ht.le

end BallRigidity
