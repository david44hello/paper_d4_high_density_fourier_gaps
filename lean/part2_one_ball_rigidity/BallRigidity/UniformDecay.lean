-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.BandData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real FourierTransform
open scoped Topology Classical SchwartzMap

private theorem uniformDecay_finset_sup {ι : Type} (G : ι → Probe4)
    (hG : ∀ p : ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      SchwartzMap.seminorm ℝ p.1 p.2 (G i) ≤ C)
    (s : Finset (ℕ × ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      (s.sup (schwartzSeminormFamily ℝ E4 ℂ)) (G i) ≤ C := by
  choose c hc hb using hG
  let B : ℝ := ∑ p ∈ s, c p
  have hB : 0 ≤ B := Finset.sum_nonneg fun p _ => hc p
  refine ⟨B, hB, fun i => ?_⟩
  refine Seminorm.finset_sup_apply_le hB fun p hp => ?_
  exact (hb p i).trans (Finset.single_le_sum (fun q _ => hc q) hp)

theorem seminorm_decay {ι : Type} (F : ι → Probe4) (t : ι → ℝ)
    (ht : ∀ i, 0 < t i)
    (h : ∀ m n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, SchwartzMap.seminorm ℝ m n (F i) ≤ C*t i) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ScaledDecay (F i) (C*t i) := by
  let G : ι → Probe4 := fun i => (t i)⁻¹ • F i
  have hscale (q : Seminorm ℝ Probe4) (i : ι) (C : ℝ) :
      q (G i) ≤ C ↔ q (F i) ≤ C * t i := by
    dsimp only [G]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr (ht i).le),
      inv_mul_le_iff₀ (ht i), mul_comm (t i) C]
  have hG : ∀ p : ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      SchwartzMap.seminorm ℝ p.1 p.2 (G i) ≤ C := by
    intro p
    obtain ⟨C, hC, hCi⟩ := h p.1 p.2
    refine ⟨C, hC.le, fun i => ?_⟩
    exact (hscale (SchwartzMap.seminorm ℝ p.1 p.2) i C).mpr (hCi i)
  -- Continuity bounds each Fourier seminorm by finitely many input seminorms.
  let L : Probe4 →L[ℝ] Probe4 := SchwartzMap.fourierTransformCLM ℝ
  have hLG : ∀ p : ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      SchwartzMap.seminorm ℝ p.1 p.2 (L (G i)) ≤ C := by
    intro p
    have hcont : Continuous ((SchwartzMap.seminorm ℝ p.1 p.2).comp L.toLinearMap) :=
      (SchwartzMap.continuous_seminorm (𝕜 := ℝ) (E := E4) (F := ℂ)
        p.1 p.2).comp L.continuous
    obtain ⟨s, K, _, hK⟩ := Seminorm.bound_of_continuous
      (schwartz_withSeminorms ℝ E4 ℂ)
      ((SchwartzMap.seminorm ℝ p.1 p.2).comp L.toLinearMap) hcont
    obtain ⟨B, hB, hBi⟩ := uniformDecay_finset_sup G hG s
    refine ⟨(K : ℝ) * B, mul_nonneg K.coe_nonneg hB, fun i => ?_⟩
    have hle : SchwartzMap.seminorm ℝ p.1 p.2 (L (G i)) ≤
        (K : ℝ) * (s.sup (schwartzSeminormFamily ℝ E4 ℂ)) (G i) := hK _
    exact hle.trans (mul_le_mul_of_nonneg_left (hBi i) K.coe_nonneg)
  -- A single finite supremum controls all three derivative orders.
  obtain ⟨B, hB, hBi⟩ :=
    uniformDecay_finset_sup (fun i => L (G i)) hLG (Finset.Iic (12, 2))
  let P : Seminorm ℝ Probe4 :=
    (Finset.Iic (12, 2)).sup (schwartzSeminormFamily ℝ E4 ℂ)
  refine ⟨(2 : ℝ) ^ 12 * B + 1, by positivity, ?_⟩
  intro i x j hj
  have hP : P (𝓕 (F i)) ≤ B * t i :=
    (hscale (P.comp L.toLinearMap) i B).mp (hBi i)
  rw [decay, div_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  refine (SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (12, 2)) (k := 12) (n := j)
    le_rfl hj (𝓕 (F i)) x).trans ?_
  calc
    (2 : ℝ) ^ 12 * P (𝓕 (F i)) ≤ 2 ^ 12 * (B * t i) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ = 2 ^ 12 * B * t i := (mul_assoc _ _ _).symm
    _ ≤ (2 ^ 12 * B + 1) * t i :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (ht i).le

end BallRigidity

end

end
