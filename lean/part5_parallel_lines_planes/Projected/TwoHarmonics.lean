-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Foundation

@[expose] public section

noncomputable section

namespace Projected.TwoHarmonics

set_option autoImplicit false

/-- The plane estimate in Part V, Section 2, including its equality case. -/
theorem plane_bound {C u c : ℝ}
    (hu₀ : 3 / 4 ≤ u) (hu₁ : u ≤ 47 / 50)
    (hc : 0 ≤ c) (hc₂ : c ^ 2 = 1 - u)
    (hC : 2 * (1 + c) * C = 1 + 2 * c) :
    1 ≤ 3 * u * C ^ 2 ∧
      (3 * u * C ^ 2 = 1 → u = 3 / 4 ∧ C = 2 / 3) := by
  have hcl : 6 / 25 < c := by
    by_contra! h
    have hp := mul_nonneg hc (sub_nonneg.mpr h)
    linarith only [hp, h, hc₂, hu₁]
  have hq : 0 < 6 * c ^ 2 + 3 * c - 1 := by
    linarith only [hcl, hc₂, hu₁]
  have hr : 0 ≤ 1 - 2 * c := by
    linarith only [hc₂, hu₀, sq_nonneg (c - 1 / 2)]
  have hu : u = 1 - c ^ 2 := by
    linarith only [hc₂]
  have hfac :
      4 * (1 + c) * (3 * u * C ^ 2 - 1) =
        (1 - 2 * c) * (6 * c ^ 2 + 3 * c - 1) := by
    calc
      _ = 3 * (1 - c) * (2 * (1 + c) * C) ^ 2 -
            4 * (1 + c) := by
              rw [hu]
              ring
      _ = _ := by
              rw [hC]
              ring
  constructor
  · by_contra! h
    have hp : 0 < 4 * (1 + c) := by positivity
    have hn := mul_neg_of_pos_of_neg hp (sub_neg.mpr h)
    rw [hfac] at hn
    exact (not_lt_of_ge (mul_nonneg hr hq.le)) hn
  · intro he
    rw [he, sub_self, mul_zero] at hfac
    have hz : 1 - 2 * c = 0 :=
      (mul_eq_zero.mp hfac.symm).resolve_right hq.ne'
    have hec : c = 1 / 2 := by linarith only [hz]
    rw [hec] at hc₂ hC
    constructor
    · linarith only [hc₂]
    · linarith only [hC]

/-- The algebraic exclusion after scaling by the squared covolume.
Here `y` is the squared second-harmonic remainder and `z` is the
nonnegative cross term in the square of their sum. -/
theorem scaled_exclusion {t y z : ℝ}
    (ht₀ : 1 / 3 < t) (ht₁ : t < 7 / 3)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsecond : t - 1 ≤ y)
    (hcross : z ^ 2 = 4 * (4 * t - 1) * y)
    (hsum : 4 * t - 1 + y + z ≤ 3 * t ^ 2) :
    t = 1 ∧ 4 * t - 1 + y + z = 3 * t ^ 2 := by
  -- The first harmonic excludes the interval between 1/3 and 1.
  have hge : 1 ≤ t := by
    by_contra! h
    have hp : 0 < (3 * t - 1) * (1 - t) :=
      mul_pos (by linarith only [ht₀]) (sub_pos.mpr h)
    linarith only [hp, hsum, hy, hz]
  -- Squaring the cross-term bound excludes every t strictly above 1.
  have hle : t ≤ 1 := by
    by_contra! h
    have hupper : z ≤ (3 * t - 2) * (t - 1) := by
      linarith only [hsecond, hsum]
    have hsq : z ^ 2 ≤ ((3 * t - 2) * (t - 1)) ^ 2 := by
      simpa only [pow_two] using (mul_self_le_mul_self hz hupper)
    have hlower : 4 * (4 * t - 1) * (t - 1) ≤ z ^ 2 := by
      rw [hcross]
      exact mul_le_mul_of_nonneg_left hsecond (by linarith only [h])
    have hpoly :
        4 * (4 * t - 1) * (t - 1) - ((3 * t - 2) * (t - 1)) ^ 2 =
          3 * t ^ 2 * (7 - 3 * t) * (t - 1) := by
      ring
    have hnonpos := sub_nonpos.mpr (hlower.trans hsq)
    rw [hpoly] at hnonpos
    have htpos : 0 < t := by linarith only [h]
    have hseven : 0 < 7 - 3 * t := by linarith only [ht₁]
    have hpos : 0 < 3 * t ^ 2 * (7 - 3 * t) * (t - 1) :=
      mul_pos (mul_pos (by positivity) hseven) (sub_pos.mpr h)
    exact (not_lt_of_ge hnonpos) hpos
  have he := le_antisymm hle hge
  refine ⟨he, le_antisymm hsum ?_⟩
  rw [he]
  linarith only [hy, hz]

/-- Both harmonic inequalities force equality in the scaled upper bound.
The sign of the first harmonic ensures that the cross term is nonnegative. -/
theorem harmonic_saturation {D H a t : ℝ}
    (hD : 0 < D) (ha : 0 ≤ a)
    (ht₀ : 1 / 3 < t) (ht₁ : t < 7 / 3)
    (ha₂ : 4 * D * a ^ 2 = 4 * t - 1)
    (hfirst : 2 * a ≤ H)
    (hsecond : t - 1 ≤ D * (H - 2 * a) ^ 2)
    (hcap : D * H ^ 2 ≤ 3 * t ^ 2) :
    t = 1 ∧ D * H ^ 2 = 3 * t ^ 2 := by
  let y := D * (H - 2 * a) ^ 2
  let z := 4 * D * a * (H - 2 * a)
  have hy : 0 ≤ y := mul_nonneg hD.le (sq_nonneg _)
  have hz : 0 ≤ z := by
    dsimp [z]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hfirst)
  have hcross : z ^ 2 = 4 * (4 * t - 1) * y := by
    rw [← ha₂]
    dsimp [z, y]
    ring
  have htotal : 4 * t - 1 + y + z = D * H ^ 2 := by
    rw [← ha₂]
    dsimp [y, z]
    ring
  have hsum : 4 * t - 1 + y + z ≤ 3 * t ^ 2 :=
    htotal.le.trans hcap
  obtain ⟨ht, he⟩ :=
    scaled_exclusion ht₀ ht₁ hy hz hsecond hcross hsum
  exact ⟨ht, htotal.symm.trans he⟩

/-- The squared harmonic exclusion with denominators cleared.
The algebraic argument works throughout the larger range `1 ≤ D < 7/3`. -/
theorem two_harmonic_exclusion_sq {C u c D H a t : ℝ}
    (hu₀ : 3 / 4 ≤ u) (hu₁ : u ≤ 47 / 50)
    (hc : 0 ≤ c) (hc₂ : c ^ 2 = 1 - u)
    (hC : 2 * (1 + c) * C = 1 + 2 * c)
    (hD₀ : 1 ≤ D) (hD₁ : D < 7 / 3)
    (hH : u * H ^ 2 = D)
    (ha : 0 ≤ a) (ht : t = C * D)
    (ha₂ : 4 * D * a ^ 2 = 4 * t - 1)
    (hfirst : 2 * a ≤ H)
    (hsecond : t - 1 ≤ D * (H - 2 * a) ^ 2) :
    t = 1 ∧ u = 3 / 4 ∧ D = 3 / 2 := by
  subst t
  have huPos : 0 < u := by linarith only [hu₀]
  have hDPos : 0 < D := by linarith only [hD₀]
  have hden : 0 < 2 * (1 + c) := by positivity
  have hCl : 1 / 2 ≤ C := by
    by_contra! h
    have hp := mul_lt_mul_of_pos_left h hden
    linarith only [hp, hC, hc]
  have hCu : C ≤ 1 := by
    by_contra! h
    have hp := mul_lt_mul_of_pos_left h hden
    linarith only [hp, hC]
  have htl : 1 / 3 < C * D := by
    have hp := mul_le_mul_of_nonneg_right hCl hDPos.le
    linarith only [hp, hD₀]
  have htu : C * D < 7 / 3 := by
    have hp := mul_le_mul_of_nonneg_right hCu hDPos.le
    linarith only [hp, hD₁]
  obtain ⟨hplane, hplane_eq⟩ :=
    plane_bound hu₀ hu₁ hc hc₂ hC
  -- This identity transfers both the plane bound and its equality case.
  have hdiff :
      (3 * (C * D) ^ 2 - D * H ^ 2) * u =
        (3 * u * C ^ 2 - 1) * D ^ 2 := by
    calc
      _ = 3 * u * C ^ 2 * D ^ 2 - D * (u * H ^ 2) := by ring
      _ = _ := by
        rw [hH]
        ring
  have hcap : D * H ^ 2 ≤ 3 * (C * D) ^ 2 := by
    by_contra! h
    have hn := mul_neg_of_neg_of_pos (sub_neg.mpr h) huPos
    rw [hdiff] at hn
    have hp := mul_nonneg (sub_nonneg.mpr hplane) (sq_nonneg D)
    exact (not_lt_of_ge hp) hn
  obtain ⟨htone, hfull⟩ :=
    harmonic_saturation hDPos ha htl htu ha₂ hfirst hsecond hcap
  have heq : 3 * u * C ^ 2 = 1 := by
    rw [hfull, sub_self, zero_mul] at hdiff
    have hDne : D ^ 2 ≠ 0 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff.symm).resolve_right hDne)
  obtain ⟨hu, hCe⟩ := hplane_eq heq
  refine ⟨htone, hu, ?_⟩
  rw [hCe] at htone
  linarith only [htone]

/-- Part V, Section 2. The two harmonic inequalities in the small-area
range force `t = C * D = 1`, triangular section area squared `3/4`,
and squared covolume `3/2`. The square-root quantities are specified
by their squared equations and signs. -/
theorem two_harmonic_exclusion {C u c D H a : ℝ}
    (hu₀ : 3 / 4 ≤ u) (hu₁ : u ≤ 47 / 50)
    (hc : 0 ≤ c) (hc₂ : c ^ 2 = 1 - u)
    (hC : C = 1 - 1 / (2 * (1 + c)))
    (hD₀ : 1 < D) (hD₁ : D ≤ 1 + Real.sqrt 3 / 2)
    (hH : H ^ 2 = D / u)
    (ha : 0 ≤ a) (ha₂ : a ^ 2 = C - 1 / (4 * D))
    (hfirst : 2 * a ≤ H)
    (hsecond : C - 1 / D ≤ (H - 2 * a) ^ 2) :
    C * D = 1 ∧ u = 3 / 4 ∧ D = 3 / 2 := by
  have huPos : 0 < u := by linarith only [hu₀]
  have hDPos : 0 < D := by linarith only [hD₀]
  have hDmax : D < 7 / 3 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [hD₁, hs, sq_nonneg (Real.sqrt 3 - 2)]
  have hC' : 2 * (1 + c) * C = 1 + 2 * c := by
    have hden : 2 * (1 + c) ≠ 0 := by positivity
    have he : (1 - C) * (2 * (1 + c)) = 1 := by
      apply (eq_div_iff hden).mp
      rw [hC, sub_sub_cancel]
    linarith only [he]
  have hH' : u * H ^ 2 = D := by
    rw [mul_comm]
    exact (eq_div_iff huPos.ne').mp hH
  have ha₂' : 4 * D * a ^ 2 = 4 * (C * D) - 1 := by
    have hden : 4 * D ≠ 0 := by positivity
    have he : (C - a ^ 2) * (4 * D) = 1 := by
      apply (eq_div_iff hden).mp
      rw [ha₂, sub_sub_cancel]
    linarith only [he]
  have hsecond' : C * D - 1 ≤ D * (H - 2 * a) ^ 2 := by
    have he := mul_le_mul_of_nonneg_left hsecond hDPos.le
    rw [mul_sub, one_div, mul_inv_cancel₀ hDPos.ne', mul_comm D C] at he
    exact he
  exact two_harmonic_exclusion_sq (t := C * D)
    hu₀ hu₁ hc hc₂ hC' hD₀.le hDmax hH' ha rfl ha₂' hfirst hsecond'

end Projected.TwoHarmonics
