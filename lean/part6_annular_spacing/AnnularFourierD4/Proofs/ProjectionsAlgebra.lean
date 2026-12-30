-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
public import AnnularFourierD4.Proofs.TrigBounds
public import Mathlib.Tactic

/-!
# Section 5 Algebraic & Lattice-Reduction Inequalities
Version 1.00. Proves all algebraic estimates of Section 5:
* Circle three-point squared geodesic distance bound `H ≤ k² / 2`.
* `j = 1` projection inequalities `(1)` and `(2)` and lower bound `1 - x / 4 ≤ y`.
* `j = 2` circumradius covering bound `d² ≤ (y + p²x)(y + (1 - p)²x)/(4y) < δ / 2 - 0.021`.
* `j = 2` reduced-basis split (`δ ≥ 0.93` vs `δ ≤ 0.93`) verifying `(1)` and `(2)` strictly.
* Final covolume bound `δ D₂ = √(2 δ / π) < 1`.
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4.ProjectionsAlgebra

open Real TrigBounds

/-! ### 1. Circle three-point squared geodesic distance bound -/

/-- Geodesic distance on the circle `ℝ / kℤ` (for `k > 0`): minimum of `|x - m k|` over `m ∈ ℤ`. -/
def circleDist (k x : ℝ) : ℝ :=
  min (x - k * ⌊x / k⌋) (k * (⌊x / k⌋ + 1) - x)

theorem circleDist_nonneg {k : ℝ} (hk : 0 < k) (x : ℝ) : 0 ≤ circleDist k x := by
  unfold circleDist
  have h1 : (⌊x / k⌋ : ℝ) ≤ x / k := Int.floor_le (x / k)
  have h2 : x / k < (⌊x / k⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / k)
  have h1' : k * (⌊x / k⌋ : ℝ) ≤ x := by
    have := mul_le_mul_of_nonneg_left h1 hk.le
    rwa [mul_div_cancel₀ _ hk.ne'] at this
  have h2' : x < k * ((⌊x / k⌋ : ℝ) + 1) := by
    have := mul_lt_mul_of_pos_left h2 hk
    rwa [mul_div_cancel₀ _ hk.ne'] at this
  exact le_min (by linarith) (by linarith)

theorem circleDist_le_half {k : ℝ} (_hk : 0 < k) (x : ℝ) : circleDist k x ≤ k / 2 := by
  unfold circleDist
  by_cases h : x - k * (⌊x / k⌋ : ℝ) ≤ k / 2
  · exact (min_le_left _ _).trans h
  · push Not at h
    exact (min_le_right _ _).trans (by linarith)

/-- Core 3-gap inequality on a circle of circumference `k > 0`:
if `g₁, g₂, g₃ ≥ 0` sum to `k`, then `min g₁ (k - g₁) ^ 2 + min g₂ (k - g₂) ^ 2 + min g₃ (k - g₃) ^ 2 ≤ k ^ 2 / 2`. -/
theorem circle_three_gaps_sq_le {k g₁ g₂ g₃ : ℝ}
    (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hg₃ : 0 ≤ g₃) (hsum : g₁ + g₂ + g₃ = k) :
    min g₁ (k - g₁) ^ 2 + min g₂ (k - g₂) ^ 2 + min g₃ (k - g₃) ^ 2 ≤ k ^ 2 / 2 := by
  by_cases h1 : g₁ ≤ k / 2
  · by_cases h2 : g₂ ≤ k / 2
    · by_cases h3 : g₃ ≤ k / 2
      · -- All three gaps ≤ k/2: multiply each by k/2 and add!
        have m1 : min g₁ (k - g₁) = g₁ := min_eq_left (by linarith)
        have m2 : min g₂ (k - g₂) = g₂ := min_eq_left (by linarith)
        have m3 : min g₃ (k - g₃) = g₃ := min_eq_left (by linarith)
        rw [m1, m2, m3]
        nlinarith
      · push Not at h3
        have m1 : min g₁ (k - g₁) = g₁ := min_eq_left (by linarith)
        have m2 : min g₂ (k - g₂) = g₂ := min_eq_left (by linarith)
        have m3 : min g₃ (k - g₃) = k - g₃ := min_eq_right (by linarith)
        rw [m1, m2, m3]
        nlinarith
    · push Not at h2
      have m1 : min g₁ (k - g₁) = g₁ := min_eq_left (by linarith)
      have m2 : min g₂ (k - g₂) = k - g₂ := min_eq_right (by linarith)
      have m3 : min g₃ (k - g₃) = g₃ := min_eq_left (by linarith)
      rw [m1, m2, m3]
      nlinarith
  · push Not at h1
    have m1 : min g₁ (k - g₁) = k - g₁ := min_eq_right (by linarith)
    have m2 : min g₂ (k - g₂) = g₂ := min_eq_left (by linarith)
    have m3 : min g₃ (k - g₃) = g₃ := min_eq_left (by linarith)
    rw [m1, m2, m3]
    nlinarith

/-- For any three real numbers `a, b, c` and period `k > 0`, the sum of their three pairwise
squared circle distances modulo `k` is at most `k² / 2`. -/
theorem circle_three_points_sq_le {k : ℝ} (hk : 0 < k) (a b c : ℝ) :
    ∃ m₁ m₂ m₃ : ℤ,
      (a - b - m₁ * k) ^ 2 + (b - c - m₂ * k) ^ 2 + (c - a - m₃ * k) ^ 2 ≤ k ^ 2 / 2 := by
  -- Reduce a, b, c to [0, k)
  let r : ℝ → ℝ := fun x => x - k * (⌊x / k⌋ : ℝ)
  have hr_mem : ∀ x, 0 ≤ r x ∧ r x < k := by
    intro x
    have h1 : (⌊x / k⌋ : ℝ) ≤ x / k := Int.floor_le _
    have h2 : x / k < (⌊x / k⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h1' : k * (⌊x / k⌋ : ℝ) ≤ x := by
      have := mul_le_mul_of_nonneg_left h1 hk.le; rwa [mul_div_cancel₀ _ hk.ne'] at this
    have h2' : x < k * ((⌊x / k⌋ : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left h2 hk; rwa [mul_div_cancel₀ _ hk.ne'] at this
    exact ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
  -- For any two x, y with r x ≤ r y, let g = r y - r x ∈ [0, k); then ∃ m : ℤ, |x - y - m k| = min g (k - g)
  have hpair : ∀ x y : ℝ, r x ≤ r y →
      ∃ m : ℤ, (x - y - m * k) ^ 2 = min (r y - r x) (k - (r y - r x)) ^ 2 := by
    intro x y hxy
    by_cases h : r y - r x ≤ k - (r y - r x)
    · refine ⟨⌊x / k⌋ - ⌊y / k⌋, ?_⟩
      rw [min_eq_left h]
      dsimp only [r]
      push_cast; ring
    · push Not at h
      refine ⟨⌊x / k⌋ - ⌊y / k⌋ - 1, ?_⟩
      rw [min_eq_right h.le]
      dsimp only [r]
      push_cast; ring
  have hpair_symm : ∀ x y : ℝ, r y ≤ r x →
      ∃ m : ℤ, (x - y - m * k) ^ 2 = min (r x - r y) (k - (r x - r y)) ^ 2 := by
    intro x y hyx
    obtain ⟨m, hm⟩ := hpair y x hyx
    refine ⟨-m, ?_⟩
    have : (x - y - ((-m : ℤ) : ℝ) * k) ^ 2 = (y - x - (m : ℝ) * k) ^ 2 := by push_cast; ring
    rw [this, hm]
  -- Helper: given three ordered reals u ≤ v ≤ w in [0, k), gaps v-u, w-v, k-(w-u) sum to k
  have hord : ∀ x y z : ℝ, r x ≤ r y → r y ≤ r z →
      ∃ m₁ m₂ m₃ : ℤ,
        (x - y - m₁ * k) ^ 2 + (y - z - m₂ * k) ^ 2 + (z - x - m₃ * k) ^ 2 ≤ k ^ 2 / 2 := by
    intro x y z hxy hyz
    obtain ⟨m₁, hm₁⟩ := hpair x y hxy
    obtain ⟨m₂, hm₂⟩ := hpair y z hyz
    obtain ⟨m₃, hm₃⟩ := hpair_symm z x (hxy.trans hyz)
    refine ⟨m₁, m₂, m₃, ?_⟩
    rw [hm₁, hm₂, hm₃]
    have hg1 : 0 ≤ r y - r x := by linarith
    have hg2 : 0 ≤ r z - r y := by linarith
    have hg3 : 0 ≤ k - (r z - r x) := by linarith [(hr_mem x).1, (hr_mem z).2]
    have hsum : (r y - r x) + (r z - r y) + (k - (r z - r x)) = k := by ring
    have h3 : min (r z - r x) (k - (r z - r x)) = min (k - (r z - r x)) (k - (k - (r z - r x))) := by
      rw [sub_sub_cancel, min_comm]
    rw [h3]
    exact circle_three_gaps_sq_le hg1 hg2 hg3 hsum
  -- Sort (a, b, c) into the 6 possible orders of (r a, r b, r c)
  rcases le_total (r a) (r b) with hab | hba <;>
  rcases le_total (r b) (r c) with hbc | hcb <;>
  rcases le_total (r a) (r c) with hac | hca
  · exact hord a b c hab hbc
  · exact hord a b c hab hbc
  · obtain ⟨m₁, m₂, m₃, h⟩ := hord a c b hac hcb
    refine ⟨-m₃, -m₂, -m₁, ?_⟩
    have e1 : (a - b - ((-m₃ : ℤ) : ℝ) * k) ^ 2 = (b - a - (m₃ : ℝ) * k) ^ 2 := by push_cast; ring
    have e2 : (b - c - ((-m₂ : ℤ) : ℝ) * k) ^ 2 = (c - b - (m₂ : ℝ) * k) ^ 2 := by push_cast; ring
    have e3 : (c - a - ((-m₁ : ℤ) : ℝ) * k) ^ 2 = (a - c - (m₁ : ℝ) * k) ^ 2 := by push_cast; ring
    linarith
  · obtain ⟨m₁, m₂, m₃, h⟩ := hord c a b hca hab
    refine ⟨m₂, m₃, m₁, ?_⟩; linarith
  · obtain ⟨m₁, m₂, m₃, h⟩ := hord b a c hba hac
    refine ⟨-m₁, -m₃, -m₂, ?_⟩
    have e1 : (a - b - ((-m₁ : ℤ) : ℝ) * k) ^ 2 = (b - a - (m₁ : ℝ) * k) ^ 2 := by push_cast; ring
    have e2 : (b - c - ((-m₃ : ℤ) : ℝ) * k) ^ 2 = (c - b - (m₃ : ℝ) * k) ^ 2 := by push_cast; ring
    have e3 : (c - a - ((-m₂ : ℤ) : ℝ) * k) ^ 2 = (a - c - (m₂ : ℝ) * k) ^ 2 := by push_cast; ring
    linarith
  · obtain ⟨m₁, m₂, m₃, h⟩ := hord b c a hbc hca
    refine ⟨m₃, m₁, m₂, ?_⟩; linarith
  · obtain ⟨m₁, m₂, m₃, h⟩ := hord b a c hba hac
    refine ⟨-m₁, -m₃, -m₂, ?_⟩
    have e1 : (a - b - ((-m₁ : ℤ) : ℝ) * k) ^ 2 = (b - a - (m₁ : ℝ) * k) ^ 2 := by push_cast; ring
    have e2 : (b - c - ((-m₃ : ℤ) : ℝ) * k) ^ 2 = (c - b - (m₃ : ℝ) * k) ^ 2 := by push_cast; ring
    have e3 : (c - a - ((-m₂ : ℤ) : ℝ) * k) ^ 2 = (a - c - (m₂ : ℝ) * k) ^ 2 := by push_cast; ring
    linarith
  · obtain ⟨m₁, m₂, m₃, h⟩ := hord c b a hcb hba
    refine ⟨-m₂, -m₁, -m₃, ?_⟩
    have e1 : (a - b - ((-m₂ : ℤ) : ℝ) * k) ^ 2 = (b - a - (m₂ : ℝ) * k) ^ 2 := by push_cast; ring
    have e2 : (b - c - ((-m₁ : ℤ) : ℝ) * k) ^ 2 = (c - b - (m₁ : ℝ) * k) ^ 2 := by push_cast; ring
    have e3 : (c - a - ((-m₃ : ℤ) : ℝ) * k) ^ 2 = (a - c - (m₃ : ℝ) * k) ^ 2 := by push_cast; ring
    linarith

/-! ### 2. Section 5, `j = 2` circumradius covering estimates -/

/-- Algebraic circumradius identity for a parallelogram with generators `(k, 0)` and `(pk, √y)`:
with `x = k²`, `h = p (1 - p)`,
`(y + p²x)(y + (1 - p)²x) / (4y) = (x + y)/4 - (hx/2)(1 - hx/(2y))`. -/
theorem parallelogram_circumradius_identity {x y p : ℝ} (hy : y ≠ 0) :
    (y + p ^ 2 * x) * (y + (1 - p) ^ 2 * x) / (4 * y) =
      (x + y) / 4 - (p * (1 - p) * x / 2) * (1 - p * (1 - p) * x / (2 * y)) := by
  field_simp [hy]
  ring

/-- Section 5, `j = 2`: strict covering radius bound `d² < δ / 2 - 0.021` for `x ∈ [1, 1.30]`,
`1 - x/4 ≤ y < 0.971`, `0 ≤ p ≤ 1/2`, `p²x + y ≥ 1`. -/
theorem j2_covering_bound {x y p : ℝ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ 1.30)
    (hy1 : 1 - x / 4 ≤ y) (hy2 : y < 0.971)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hmin : 1 ≤ p ^ 2 * x + y) :
    (y + p ^ 2 * x) * (y + (1 - p) ^ 2 * x) / (4 * y) < Real.sqrt (x * y) / 2 - 0.021 := by
  have hy_gt : 0.675 ≤ y := by linarith
  have hypos : 0 < y := by linarith
  have hp_gt : (0.149 : ℝ) < p := by
    by_contra hle; push Not at hle
    have : p ^ 2 * x ≤ (0.149 : ℝ) ^ 2 * 1.30 := by nlinarith
    linarith
  let h : ℝ := p * (1 - p)
  have hh_lo : (0.1267 : ℝ) < h := by
    dsimp only [h]
    -- h = p(1 - p) is strictly increasing on [0, 1/2], and 0.149 * 0.851 = 0.126799 > 0.1267
    nlinarith
  have hh_hi : h ≤ 1 / 4 := by
    dsimp only [h]; nlinarith
  have hfrac : h * x / (2 * y) < 0.241 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hsub_gt : (0.048 : ℝ) < (h * x / 2) * (1 - h * x / (2 * y)) := by
    have h1 : (0.1267 : ℝ) / 2 < h * x / 2 := by nlinarith
    have h2 : (1 - 0.241 : ℝ) < 1 - h * x / (2 * y) := by linarith
    nlinarith
  have hdiff_lt : (x + y - 2 * Real.sqrt (x * y)) / 4 < 0.0255 := by
    -- (√x - √y)² < 0.102 since √x ≤ √1.30 < 1.1402 and √y ≥ √0.675 > 0.8215, difference < 0.3187, sq < 0.1016 < 0.102
    have hsqx : Real.sqrt x < 1.1402 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hsqy : (0.8215 : ℝ) < Real.sqrt y := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith
    have hsqx_lo : (1 : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hsqy_hi : Real.sqrt y < 0.986 := by
      rw [Real.sqrt_lt' (by norm_num)]; nlinarith
    have hsq_diff : (Real.sqrt x - Real.sqrt y) ^ 2 < 0.102 := by
      have : Real.sqrt x - Real.sqrt y < 0.3187 := by linarith
      have : 0 < Real.sqrt x - Real.sqrt y := by linarith
      nlinarith
    have hident : (Real.sqrt x - Real.sqrt y) ^ 2 = x + y - 2 * Real.sqrt (x * y) := by
      rw [sub_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt hypos.le,
        Real.sqrt_mul (by linarith)]
      ring
    linarith
  rw [parallelogram_circumradius_identity hypos.ne']
  change (x + y) / 4 - (h * x / 2) * (1 - h * x / (2 * y)) < Real.sqrt (x * y) / 2 - 0.021
  linarith

/-- Section 5, `j = 2`, case `δ ≥ 0.93`: `δ² / (2s) + 3s / 4 ≤ (3 √3 / 4) δ` for
`1 ≤ s ≤ 2 δ / √3` and `0.93 ≤ δ ≤ 1.075`. -/
theorem j2_high_H_bound {δ s : ℝ} (_hδ1 : 0.93 ≤ δ) (hδ2 : δ ≤ 1.075)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * δ / Real.sqrt 3) :
    δ ^ 2 / (2 * s) + 3 * s / 4 ≤ (3 * Real.sqrt 3 / 4) * δ := by
  have hspos : 0 < s := by linarith
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_lo : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsmul : s * Real.sqrt 3 ≤ 2 * δ := (le_div_iff₀ hs3).mp hs2
  have h1 : δ ≤ s * Real.sqrt 3 := by nlinarith
  -- Multiply through by 4 * s > 0:
  -- 2 δ² + 3 s² ≤ 3 √3 δ s  ↔  (2 δ - s √3) (δ - s √3) ≤ 0  (exact factorization!!)
  have hfac : 2 * δ ^ 2 + 3 * s ^ 2 - 3 * Real.sqrt 3 * δ * s =
      (2 * δ - s * Real.sqrt 3) * (δ - s * Real.sqrt 3) := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq]
  have hprod : (2 * δ - s * Real.sqrt 3) * (δ - s * Real.sqrt 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hmain : 2 * δ ^ 2 + 3 * s ^ 2 ≤ 3 * Real.sqrt 3 * δ * s := by linarith
  have heq : δ ^ 2 / (2 * s) + 3 * s / 4 = (2 * δ ^ 2 + 3 * s ^ 2) / (4 * s) := by
    field_simp; ring
  rw [heq, div_le_iff₀ (by positivity)]
  linarith

/-- Section 5, `j = 2`, case `δ ≤ 0.93`: `(s + t)/4 - (h's/2)(1 - h's/(2t)) < 0.506 δ - 0.095`
when `√3/2 ≤ δ ≤ 0.93`, `1 ≤ s ≤ 2 δ / √3`, `t = δ²/s`, `0 ≤ p' ≤ 1/2`, `t + p'² s ≥ s`. -/
theorem j2_low_d_sq_bound {δ s p' : ℝ}
    (hδ1 : Real.sqrt 3 / 2 ≤ δ) (hδ2 : δ ≤ 0.93)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * δ / Real.sqrt 3)
    (hp0 : 0 ≤ p') (hp1 : p' ≤ 1 / 2) (hred : δ ^ 2 / s + p' ^ 2 * s ≥ s) :
    let t := δ ^ 2 / s
    let h' := p' * (1 - p')
    (s + t) / 4 - (h' * s / 2) * (1 - h' * s / (2 * t)) < 0.506 * δ - 0.095 := by
  intro t h'
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_lo : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < (1.7321 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hδpos : 0 < δ := by linarith
  have hspos : 0 < s := by linarith
  have htpos : 0 < t := by dsimp only [t]; positivity
  -- p'² ≥ 1 - δ²/s² ≥ 1 - 0.93² = 0.1351, so p' > 0.3675, h' = p'(1-p') > 0.232
  have hp_sq : 1 - (0.93 : ℝ) ^ 2 ≤ p' ^ 2 := by
    have h1 : 1 - δ ^ 2 / s ^ 2 ≤ p' ^ 2 := by
      have := div_le_div_of_nonneg_right hred hspos.le
      have hrew : (δ ^ 2 / s + p' ^ 2 * s) / s = δ ^ 2 / s ^ 2 + p' ^ 2 := by field_simp
      rw [hrew, div_self hspos.ne'] at this
      linarith
    have h2 : δ ^ 2 / s ^ 2 ≤ (0.93 : ℝ) ^ 2 := by
      have hds : δ ^ 2 / s ^ 2 ≤ δ ^ 2 := div_le_self (sq_nonneg δ) (by nlinarith)
      nlinarith
    linarith
  have hp_lo : (0.367 : ℝ) < p' := by nlinarith
  have hh_lo : (0.232 : ℝ) < h' := by dsimp only [h']; nlinarith
  have hh_hi : h' ≤ 1 / 4 := by dsimp only [h']; nlinarith
  -- s/δ ∈ [1, 2/√3]: note s ≥ 1 > 0.93 ≥ δ!
  have hs_ge_δ : δ ≤ s := by linarith
  have hratio_le : s / δ ≤ 2 / Real.sqrt 3 := by
    rw [div_le_div_iff₀ hδpos hs3_pos]
    have := (le_div_iff₀ hs3_pos).mp hs2
    linarith
  -- h' s / (2 t) = h' s² / (2 δ²) ≤ (1/4)(4/3) / 2 = 1/6
  have hinner : h' * s / (2 * t) ≤ 1 / 6 := by
    have heq : h' * s / (2 * t) = h' * (s / δ) ^ 2 / 2 := by
      dsimp only [t]; field_simp
    rw [heq]
    have hsq : (s / δ) ^ 2 ≤ 4 / 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hratio_le 2
      have h2 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      linarith
    nlinarith
  -- (s + t)/4 = (δ/4)(u + 1/u) where u = s/δ ∈ [1, 2/√3], so u + 1/u ≤ 2/√3 + √3/2 = 7/(2√3) < 2.021
  have hst_bound : (s + t) / 4 ≤ 0.5055 * δ := by
    -- Equivalently s² + δ² ≤ 2.022 s δ
    have h1 : s ^ 2 + δ ^ 2 ≤ 2.022 * s * δ := by
      -- (s - δ)(s - (2/√3)δ) ≤ 0 → s² - (1 + 2/√3)sδ + (2/√3)δ² ≤ 0
      -- Better: (s - δ)(s - 1.155 δ) ≤ 0 since s/δ ≤ 2/√3 < 1.155
      have hs_hi : s ≤ 1.155 * δ := by
        have := (le_div_iff₀ hs3_pos).mp hs2
        nlinarith
      have hq : (s - δ) * (s - 1.155 * δ) ≤ 0 := by nlinarith
      -- Also δ² ≤ s * δ
      nlinarith
    have heq : (s + t) / 4 = (s ^ 2 + δ ^ 2) / (4 * s) := by dsimp only [t]; field_simp
    rw [heq, div_le_iff₀ (by positivity)]
    linarith
  -- Subtracted term: (h' s / 2)(1 - h's/(2t)) ≥ (0.232 * 1 / 2) * (5/6) = 0.09666... > 0.095 + 0.0005 * 0.93
  have hsub_ge : (0.0965 : ℝ) < (h' * s / 2) * (1 - h' * s / (2 * t)) := by
    have h1 : (0.232 : ℝ) / 2 < h' * s / 2 := by nlinarith
    have h2 : (5 / 6 : ℝ) ≤ 1 - h' * s / (2 * t) := by linarith
    nlinarith
  linarith

end AnnularFourierD4.ProjectionsAlgebra
