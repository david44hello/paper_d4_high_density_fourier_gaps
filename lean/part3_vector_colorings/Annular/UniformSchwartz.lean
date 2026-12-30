-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Smooth

/-!
# Uniform bounds for Schwartz families

The weighted derivative estimates for parameters `T ≥ 1` express boundedness
of the image in the Schwartz topology. This lets us transfer all estimates
at once through continuous linear maps, including both Fourier transforms.
-/

@[expose] public section
noncomputable section

namespace Annular
open FourierTransform
open scoped SchwartzMap

namespace SchwartzBound

variable {f g : ℝ → 𝓢(V, ℂ)}

/-- The weight `(1 + ‖x‖)^k` is controlled by a finite supremum of the
usual Schwartz seminorms, and dominates the weight `‖x‖^k` of each one. -/
theorem iff_isVonNBounded :
    SchwartzBound f ↔ Bornology.IsVonNBounded ℝ (f '' Set.Ici 1) := by
  have htop := schwartz_withSeminorms ℝ V ℂ
  constructor
  · intro h
    apply (htop.image_isVonNBounded_iff_seminorm_bounded f).mpr
    rintro ⟨k, n⟩
    obtain ⟨C, hC⟩ := h k n
    refine ⟨max C 0 + 1, by positivity, fun T hT => ?_⟩
    apply lt_add_of_le_of_pos _ zero_lt_one
    refine SchwartzMap.seminorm_le_bound ℝ k n (f T) (le_max_right _ _) fun x => ?_
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k)
      (norm_nonneg _)).trans ((hC T hT x).trans (le_max_left _ _))
  · intro h k n
    obtain ⟨C, _, hC⟩ :=
      (htop.image_isVonNBounded_iff_finset_seminorm_bounded f).mp h (Finset.Iic (k, n))
    refine ⟨2 ^ k * C, fun T hT x => ?_⟩
    exact (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n))
      le_rfl le_rfl (f T) x).trans (mul_le_mul_of_nonneg_left (hC T hT).le (by positivity))

/-- Equivalently, each Schwartz seminorm admits a uniform upper bound. -/
theorem iff_seminorm :
    SchwartzBound f ↔ ∀ k n : ℕ, ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      SchwartzMap.seminorm ℝ k n (f T) ≤ C := by
  rw [iff_isVonNBounded, (schwartz_withSeminorms ℝ V ℂ).isVonNBounded_iff_seminorm_bddAbove]
  simp only [Prod.forall, bddAbove_def, Set.forall_mem_image, Set.mem_Ici,
    SchwartzMap.schwartzSeminormFamily_apply]

theorem const (f : 𝓢(V, ℂ)) : SchwartzBound (fun _ => f) :=
  iff_seminorm.mpr fun k n => ⟨SchwartzMap.seminorm ℝ k n f, fun _ _ => le_rfl⟩

theorem add (hf : SchwartzBound f) (hg : SchwartzBound g) :
    SchwartzBound (fun T => f T + g T) := by
  apply iff_seminorm.mpr
  intro k n
  obtain ⟨C, hC⟩ := iff_seminorm.mp hf k n
  obtain ⟨D, hD⟩ := iff_seminorm.mp hg k n
  exact ⟨C + D, fun T hT =>
    (map_add_le_add _ _ _).trans (add_le_add (hC T hT) (hD T hT))⟩

/-- The scalar may vary with the parameter and only needs a bound on `T ≥ 1`. -/
theorem smul (hf : SchwartzBound f) {c : ℝ → ℝ} {M : ℝ}
    (hc : ∀ T : ℝ, 1 ≤ T → |c T| ≤ M) :
    SchwartzBound (fun T => c T • f T) := by
  apply iff_seminorm.mpr
  intro k n
  obtain ⟨C, hC⟩ := iff_seminorm.mp hf k n
  refine ⟨M * C, fun T hT => ?_⟩
  rw [map_smul_eq_mul, Real.norm_eq_abs]
  exact mul_le_mul (hc T hT) (hC T hT) (apply_nonneg _ _) ((abs_nonneg _).trans (hc T hT))

/-- Continuous real-linear operators on Schwartz space preserve uniform bounds. -/
theorem map (h : SchwartzBound f) (L : 𝓢(V, ℂ) →L[ℝ] 𝓢(V, ℂ)) :
    SchwartzBound (fun T => L (f T)) := by
  apply iff_isVonNBounded.mpr
  simpa only [Set.image_image, Function.comp_def] using (iff_isVonNBounded.mp h).image L

theorem fourier (h : SchwartzBound f) : SchwartzBound (fun T => 𝓕 (f T)) :=
  h.map (fourierCLM ℝ 𝓢(V, ℂ))

theorem fourierInv (h : SchwartzBound f) : SchwartzBound (fun T => 𝓕⁻ (f T)) :=
  h.map (fourierInvCLM ℝ 𝓢(V, ℂ))

end SchwartzBound
end Annular
