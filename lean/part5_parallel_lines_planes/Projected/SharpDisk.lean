-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Circum
public import Projected.Triangle
public import Projected.PlaneGap

/-!
# Horizontal disk gap from the transverse circumradius
Version 1.00. Part IV, §§8–9. Keeping the radius of the given triangle makes
the transverse shape bound exact while preserving the density estimates.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps
open scoped InnerProductSpace Classical

set_option autoImplicit false

variable {a : Pair}

-- After clearing denominators in U / 3 ≤ R², the difference factors as
-- U times ((W - 2L)² + W (2W - U - 2L)).
private theorem circum_ge_third {U W L : ℝ} (hU : 1 ≤ U) (hUW : U ≤ W)
    (hred : L ≤ U / 2) (hD : 0 < U * W - L ^ 2) :
    1 / 3 ≤ U * W * (U + W - 2 * L) / (4 * (U * W - L ^ 2)) := by
  have hU₀ := zero_lt_one.trans_le hU
  have hW₀ := hU₀.trans_le hUW
  have hrem : 0 ≤ 2 * W - U - 2 * L := by linarith only [hred, hUW]
  refine le_trans (show 1 / 3 ≤ U / 3 by linarith only [hU]) ?_
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
  linarith only [mul_nonneg hU₀.le (add_nonneg (sq_nonneg (W - 2 * L))
    (mul_nonneg hW₀.le hrem))]

/-- The two-sided circumradius estimate for an ordered, oriented reduced pair. -/
theorem triangleRadiusSq_bounds (ha : LinearIndependent ℝ a) (hr : PlanePair.Reduced a)
    (hUW : ‖a 0‖ ^ 2 ≤ ‖a 1‖ ^ 2) (hU : 1 ≤ ‖a 0‖ ^ 2) (hu : area a ≤ 1)
    (hL : 0 ≤ ⟪a 0, a 1⟫_ℝ) :
    1 / 3 ≤ triangleRadiusSq (a 0) (a 1) ∧
      triangleRadiusSq (a 0) (a 1) ≤ 1 / (2 * (1 + Real.sqrt (1 - area a ^ 2))) := by
  have hred := (le_abs_self _).trans (hr 0)
  have harea := area_pos_iff.mpr ha
  have hdet : 0 < ‖a 0‖ ^ 2 * ‖a 1‖ ^ 2 - ⟪a 0, a 1⟫_ℝ ^ 2 := Real.sqrt_pos.mp harea
  refine ⟨circum_ge_third hU hUW hred hdet, ?_⟩
  have hU₀ := zero_lt_one.trans_le hU
  let p := ⟪a 0, a 1⟫_ℝ / ‖a 0‖ ^ 2
  let Q := ‖a 1‖ ^ 2 - p ^ 2 * ‖a 0‖ ^ 2
  have hp : 0 ≤ p := div_nonneg hL hU₀.le
  have hp' : p ≤ 1 / 2 := (div_le_iff₀ hU₀).mpr (by linarith only [hred])
  have hLp : ⟪a 0, a 1⟫_ℝ = p * ‖a 0‖ ^ 2 := (div_mul_cancel₀ _ hU₀.ne').symm
  have hW : ‖a 1‖ ^ 2 = Q + p ^ 2 * ‖a 0‖ ^ 2 := (sub_add_cancel _ _).symm
  have hQ : area a ^ 2 = ‖a 0‖ ^ 2 * Q := by
    rw [area, Real.sq_sqrt hdet.le, hLp, hW]
    ring
  rw [triangleRadiusSq_eq hU₀ hLp hW]
  exact circum_le hU hp hp' hQ (pow_le_one₀ harea.le hu) hW hUW

/-- The sharp disk contains the area-only disk and retains the Part IV bounds. -/
theorem sharp_disk_bounds (ha : LinearIndependent ℝ a) (hr : PlanePair.Reduced a)
    (hUW : ‖a 0‖ ^ 2 ≤ ‖a 1‖ ^ 2) (hU : 1 ≤ ‖a 0‖ ^ 2) (hu : area a ≤ 1)
    (hL : 0 ≤ ⟪a 0, a 1⟫_ℝ) :
    let M := 1 - triangleRadiusSq (a 0) (a 1)
    planeRadiusSq a ≤ M ∧ 1 / 2 ≤ M ∧ M ≤ 2 / 3 ∧ (1 / (2 * area a)) ^ 2 ≤ M / 2 := by
  obtain ⟨hl, hh⟩ := triangleRadiusSq_bounds ha hr hUW hU hu hL
  have hcmp : planeRadiusSq a ≤ 1 - triangleRadiusSq (a 0) (a 1) :=
    sub_le_sub_left hh 1
  have harea : 3 / 4 ≤ area a ^ 2 := by
    have hprod := one_le_mul_of_one_le_of_one_le hU (hU.trans hUW)
    linarith only [hprod, area_sq_of_reduced (hr 0) (hr 1)]
  have hq := (planeRadius_bounds (area_pos_iff.mpr ha) harea hu).2
  exact ⟨hcmp, (planeRadius_lower a).trans hcmp, by linarith only [hl],
    hq.trans (div_le_div_of_nonneg_right hcmp (by norm_num))⟩

/-- Round in the given transverse triangle. The gap itself only requires
independence, so the same pair and fiber labels can be used throughout. -/
theorem plane_disk_gap_sharp {X : Config} {t : E4} {f : X.Site → Label}
    (hg : X.UnitGap) (ha : LinearIndependent ℝ a) (hf : Coordinates X a t f) (z : Label) :
    DiskGap X {i | f i = z} a (1 / (2 * area a)) (1 - triangleRadiusSq (a 0) (a 1)) := by
  intro u hu p g h hc hd hD
  have hdet : 0 < ‖a 0‖ ^ 2 * ‖a 1‖ ^ 2 - ⟪a 0, a 1⟫_ℝ ^ 2 :=
    Real.sqrt_pos.mp (area_pos_iff.mpr ha)
  obtain ⟨l, hl, hli, hlf⟩ := cardinal z.1
  obtain ⟨r, hr, hri, hrf⟩ := cardinal z.2
  have hs : TestRegion a l r g h := by
    intro s _ t _ x hx y hy
    have hmem : s • a 0 + t • a 1 ∈ Submodule.span ℝ (Set.range a) :=
      Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))
    obtain ⟨m, hm⟩ := exists_shift₂_triangle hdet hmem
    rw [shift₂, add_sub_add_comm, ← sub_smul, ← sub_smul] at hm
    exact ⟨m.1, m.2, by linarith only [hm, hD x hx y hy]⟩
  have hz : TestCenter l r g h := by
    intro i j hne
    rw [hli, hri]
    split_ifs with hi hj <;> simp_all only [zero_mul, mul_zero, ne_eq, not_true_eq_false]
  have hh := plane_test_sum hg ha hf hu p l r g h hl hr hc hd hs hz
  have hl0 : l 0 = 1 := by simpa using hli 0
  have hr0 : r 0 = 1 := by simpa using hri 0
  rw [hl0, hr0, mul_one, mul_one] at hh
  refine (hasSum_subtype_iff_indicator (s := {i | f i = z})
    (f := fun i : X.Site => planarValue u g h (X.pos i - p))).mpr ?_
  refine hh.congr_fun ?_
  intro i
  simp only [atInt, hlf, hrf]
  by_cases he : f i = z
  · rw [Set.indicator_of_mem (show i ∈ {i | f i = z} from he), he]
    simp
  · rw [Set.indicator_of_notMem (show i ∉ {i | f i = z} from he)]
    by_cases h₁ : (f i).1 = z.1
    · have h₂ : (f i).2 ≠ z.2 := fun h => he (Prod.ext h₁ h)
      simp [h₂]
    · simp [h₁]

end Projected
