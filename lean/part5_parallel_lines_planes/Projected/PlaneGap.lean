-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.PlaneTest

/-!
# The horizontal gap in every plane
Version 1.00. Both transverse coordinates are isolated exactly, including fibers that are initially allowed to be empty.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierTransform
open scoped InnerProductSpace SchwartzMap Classical

variable {X : Config} {a u : Pair} {t : E4} {f : X.Site → Label}

theorem planeRadius_lower (a : Pair) : 1/2 ≤ planeRadiusSq a := by
  have h : 1/(2*(1+Real.sqrt (1-area a^2))) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.sqrt_nonneg (1-area a^2)])
  unfold planeRadiusSq
  linarith

theorem planeRadius_bounds (ha : 0 < area a) (hl : 3/4 ≤ area a^2) (hu : area a ≤ 1) :
    planeRadiusSq a ≤ 2/3 ∧ (1/(2*area a))^2 ≤ planeRadiusSq a / 2 := by
  let c := Real.sqrt (1-area a^2)
  have hc : c^2 = 1-area a^2 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ ha.le hu))
  have hp : 0 ≤ c := Real.sqrt_nonneg _
  have hh : c ≤ 1/2 := by nlinarith
  change 1 - 1/(2*(1+c)) ≤ 2/3 ∧ (1/(2*area a))^2 ≤ (1-1/(2*(1+c)))/2
  constructor
  · have h : 1/3 ≤ 1/(2*(1+c)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  · have he : area a^2 = 1 - c^2 := by linarith
    rw [div_pow, one_pow, mul_pow, he]
    have hj : 0 < 1 - c^2 := by linarith
    field_simp
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hh), mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hh)]

theorem plane_disk_gap (hg : X.UnitGap) (ha : LinearIndependent ℝ a) (hu : area a ≤ 1)
    (hf : Coordinates X a t f) (z : Label) :
    DiskGap X {i | f i = z} a (1/(2*area a)) (planeRadiusSq a) := by
  intro u hu' p g h hc hd hD
  have hmin (m : Label) (hm : m ≠ 0) : 1 ≤ ‖shift₂ a m‖ :=
    gap_minimum hg (shift₂_ne_zero ha hm) (IntegralOn.shift₂ (integralOn_of_plane_coords hf) m)
  obtain ⟨l,hl,hli,hlf⟩ := cardinal z.1
  obtain ⟨r,hr,hri,hrf⟩ := cardinal z.2
  have hs : TestRegion a l r g h := by
    intro s _ t _ x hx y hy
    obtain ⟨i,j,hij⟩ := exists_pair_rounding ha hu hmin s t
    have hr' := hD x hx y hy
    unfold planeRadiusSq at hr'
    exact ⟨i,j,by linarith only [hij,hr']⟩
  have hz : TestCenter l r g h := by
    intro i j hne
    rw [hli,hri]
    split_ifs with hi hj <;> simp_all only [zero_mul, mul_zero, ne_eq, not_true_eq_false]
  have hh := plane_test_sum hg ha hf hu' p l r g h hl hr hc hd hs hz
  have hl0 : l 0 = 1 := by simpa using hli 0
  have hr0 : r 0 = 1 := by simpa using hri 0
  rw [hl0,hr0,mul_one,mul_one] at hh
  refine (hasSum_subtype_iff_indicator (s := {i | f i = z})
    (f := fun i : X.Site => planarValue u g h (X.pos i-p))).mpr ?_
  refine hh.congr_fun ?_
  intro i
  simp only [atInt, hlf, hrf]
  by_cases he : f i = z
  · rw [Set.indicator_of_mem (show i ∈ {i | f i = z} from he),he]
    simp
  · rw [Set.indicator_of_notMem (show i ∉ {i | f i = z} from he)]
    by_cases h₁ : (f i).1 = z.1
    · have h₂ : (f i).2 ≠ z.2 := fun h => he (Prod.ext h₁ h)
      simp [h₂]
    · simp [h₁]

/-- A horizontal test away from zero with sufficiently small support gives a
transverse spectral exclusion. The normalization is a nonzero scalar. -/
theorem test_box_gap (hg : X.UnitGap) (ha : LinearIndependent ℝ a) (hf : Coordinates X a t f)
    (hu : Axes a u) (p : E4) {g h : Test} (hc : HasCompactSupport g)
    (hd : HasCompactSupport h) {S : ℝ} (hD : InDisk g h S) (h0 : g 0 * h 0 = 0)
    {q : ℂ} (hq : q ≠ 0) {A : Label → ℂ}
    (hA : ∀ z, HasSum (fun i : {i // f i = z} => planarValue u g h (X.pos i.val-p)) (q*A z)) :
    BoxGap₂ A (a 0) (a 1) (1-S) := by
  intro l r hl hr hnear
  have hs : TestRegion a l r g h := by
    intro s hs t ht x hx y hy
    obtain ⟨i,j,hij⟩ := hnear s hs t ht
    exact ⟨i,j,by linarith only [hij,hD x hx y hy]⟩
  have hz : TestCenter l r g h := by
    intro i j _
    rw [mul_assoc _ (g 0),h0,mul_zero]
  have hh := plane_test_sum hg ha hf hu p l r g h hl hr hc hd hs hz
  rw [mul_assoc _ (g 0),h0,mul_zero] at hh
  have hsum := hh.mul_left q⁻¹
  rw [mul_zero] at hsum
  refine ((Equiv.sigmaFiberEquiv f).hasSum_iff.mpr hsum).sigma ?_
  intro z
  have ht := (hA z).mul_left (q⁻¹ * (atInt l z.1 * atInt r z.2))
  rw [mul_mul_mul_comm, inv_mul_cancel₀ hq, one_mul, mul_comm _ (A z)] at ht
  refine ht.congr_fun ?_
  intro i
  change q⁻¹ * (atInt l (f i.val).1 * atInt r (f i.val).2 * planarValue u g h (X.pos i.val-p)) = _
  rw [i.property,← mul_assoc]

end Projected
