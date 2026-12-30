-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
public import AnnularFourierD4.Proofs.TrigBounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4 Geometry: Triple-Ball Intersections and Spherical Cone Packing
Version 1.00. Proves the circumradius and angle/tangent bounds, half-plane triangle 4-volume
bound `< 6 * (0.01721)^3`, `S³` cap packing (`≤ 70` labels), `S²` cap packing (`≤ 18` partners
per label, `≤ 630` unordered pairs), and the retained 4-volume lower bound `> 1/2`.
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4.Geometry4D

open Real MeasureTheory Filter TrigBounds
open scoped InnerProductSpace Topology

/-! ### 1. Acute triangle circumradius, barycentric identity, and tangent sum `< 7` -/

/-- Heron determinant `4 Δ = 2AB + 2BC + 2CA - A² - B² - C²` for squared side lengths `A, B, C`. -/
def heron4 (A B C : ℝ) : ℝ := 2 * A * B + 2 * B * C + 2 * C * A - A ^ 2 - B ^ 2 - C ^ 2

theorem heron4_eq_gram (v w : E4) :
    heron4 (‖v - w‖ ^ 2) (‖w‖ ^ 2) (‖v‖ ^ 2) =
      4 * (‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2) := by
  have hsub : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real v w
  unfold heron4
  rw [hsub]
  ring

theorem heron4_eq_symm (A B C : ℝ) :
    heron4 A B C = (B + C - A) * (C + A - B) + (C + A - B) * (A + B - C) +
      (A + B - C) * (B + C - A) := by
  unfold heron4; ring

/-- Pure algebraic proof that for squared sides `A ∈ [3/4, 1.30]`, `B, C ∈ [1, 1.30]`,
`heron4 A B C > 0` and the squared circumradius `r_c² = A B C / heron4 A B C ≥ 4 / 13`. -/
theorem circumradius_sq_ge_four_thirteenths {A B C : ℝ}
    (hA1 : 3 / 4 ≤ A) (hA2 : A ≤ 1.30)
    (hB1 : 1 ≤ B) (hB2 : B ≤ 1.30)
    (hC1 : 1 ≤ C) (hC2 : C ≤ 1.30) :
    0 < heron4 A B C ∧ 4 / 13 ≤ A * B * C / heron4 A B C := by
  have h1 : 0 < B + C - A := by linarith
  have h2 : 0 < C + A - B := by linarith
  have h3 : 0 < A + B - C := by linarith
  have hHpos : 0 < heron4 A B C := by
    rw [heron4_eq_symm]; positivity
  refine ⟨hHpos, ?_⟩
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hCpos : 0 < C := by linarith
  have hstep1 : heron4 A B C / (A * B * C) ≤ heron4 (3 / 4) B C / ((3 / 4) * B * C) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : heron4 A B C * (3 / 4 * B * C) - heron4 (3 / 4) B C * (A * B * C) =
        B * C * (A - 3 / 4) * ((B - C) ^ 2 - (3 / 4) * A) := by
      unfold heron4; ring
    have hneg : (B - C) ^ 2 - (3 / 4) * A ≤ 0 := by nlinarith
    have hprod : B * C * (A - 3 / 4) * ((B - C) ^ 2 - (3 / 4) * A) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    linarith
  have hstep2 : heron4 (3 / 4) B C / ((3 / 4) * B * C) ≤ heron4 (3 / 4) 1 C / ((3 / 4) * 1 * C) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : heron4 (3 / 4) B C * ((3 / 4) * 1 * C) - heron4 (3 / 4) 1 C * ((3 / 4) * B * C) =
        (3 / 4) * C * (B - 1) * ((3 / 4 - C) ^ 2 - B) := by
      unfold heron4; ring
    have hneg : (3 / 4 - C) ^ 2 - B ≤ 0 := by nlinarith
    have hprod : (3 / 4) * C * (B - 1) * ((3 / 4 - C) ^ 2 - B) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    linarith
  have hstep3 : heron4 (3 / 4) 1 C / ((3 / 4) * 1 * C) ≤ 13 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    unfold heron4
    nlinarith
  have hcomb : heron4 A B C / (A * B * C) ≤ 13 / 4 := (hstep1.trans hstep2).trans hstep3
  rw [div_le_iff₀ (by positivity)] at hcomb
  rw [div_le_div_iff₀ (by norm_num) hHpos]
  linarith

/-- Explicit circumcenter of triangle `(0, v, w)` in `ℝ⁴`, with barycentric squared-distance
identity `λ₀ ‖p‖² + λ₁ ‖p - v‖² + λ₂ ‖p - w‖² = ‖p - O‖² + r_c²`. -/
theorem circumcenter_barycentric {v w : E4}
    (hH : 0 < heron4 (‖v - w‖ ^ 2) (‖w‖ ^ 2) (‖v‖ ^ 2)) :
    let A := ‖v - w‖ ^ 2
    let B := ‖w‖ ^ 2
    let C := ‖v‖ ^ 2
    let H := heron4 A B C
    let l0 := A * (B + C - A) / H
    let l1 := B * (C + A - B) / H
    let l2 := C * (A + B - C) / H
    let O : E4 := l1 • v + l2 • w
    let rcSq := A * B * C / H
    l0 + l1 + l2 = 1 ∧
    ‖O‖ ^ 2 = rcSq ∧ ‖O - v‖ ^ 2 = rcSq ∧ ‖O - w‖ ^ 2 = rcSq ∧
    ∀ p : E4, l0 * ‖p‖ ^ 2 + l1 * ‖p - v‖ ^ 2 + l2 * ‖p - w‖ ^ 2 = ‖p - O‖ ^ 2 + rcSq := by
  intro A B C H l0 l1 l2 O rcSq
  have hHne : H ≠ 0 := hH.ne'
  have hsum : l0 + l1 + l2 = 1 := by
    dsimp only [l0, l1, l2]
    field_simp [hHne]
    dsimp only [H, heron4]
    ring
  have hvw : 2 * ⟪v, w⟫_ℝ = C + B - A := by
    have h := norm_sub_sq_real v w
    dsimp only [A, B, C]; linarith
  have hOv : ⟪O, v⟫_ℝ = C / 2 := by
    dsimp only [O]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm v w]
    have hvw' : ⟪v, w⟫_ℝ = (C + B - A) / 2 := by linarith
    rw [hvw']
    change l1 * C + l2 * ((C + B - A) / 2) = C / 2
    dsimp only [l1, l2]
    field_simp [hHne]
    dsimp only [H, heron4]
    ring
  have hOw : ⟪O, w⟫_ℝ = B / 2 := by
    dsimp only [O]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hvw' : ⟪v, w⟫_ℝ = (C + B - A) / 2 := by linarith
    rw [hvw']
    change l1 * ((C + B - A) / 2) + l2 * B = B / 2
    dsimp only [l1, l2]
    field_simp [hHne]
    dsimp only [H, heron4]
    ring
  have hOsq : ‖O‖ ^ 2 = rcSq := by
    have h1 : ‖O‖ ^ 2 = ⟪O, O⟫_ℝ := (real_inner_self_eq_norm_sq O).symm
    rw [h1]
    have hOeq : O = l1 • v + l2 • w := rfl
    conv_lhs => rw [hOeq]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hOv, hOw]
    dsimp only [l1, l2, rcSq]
    field_simp [hHne]
    ring
  have hOvsq : ‖O - v‖ ^ 2 = rcSq := by
    rw [norm_sub_sq_real, hOsq, hOv]
    dsimp only [C]; ring
  have hOwsq : ‖O - w‖ ^ 2 = rcSq := by
    rw [norm_sub_sq_real, hOsq, hOw]
    dsimp only [B]; ring
  refine ⟨hsum, hOsq, hOvsq, hOwsq, fun p => ?_⟩
  have h1 : ‖p - v‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, v⟫_ℝ + C := norm_sub_sq_real p v
  have h2 : ‖p - w‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, w⟫_ℝ + B := norm_sub_sq_real p w
  have h3 : ‖p - O‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, O⟫_ℝ + ‖O‖ ^ 2 := norm_sub_sq_real p O
  have hpO : ⟪p, O⟫_ℝ = l1 * ⟪p, v⟫_ℝ + l2 * ⟪p, w⟫_ℝ := by
    dsimp only [O]
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hl12 : l1 * C + l2 * B = 2 * rcSq := by
    dsimp only [l1, l2, rcSq, H]
    unfold heron4
    field_simp
    ring
  rw [h1, h2, h3, hpO, hOsq]
  calc
    l0 * ‖p‖ ^ 2 + l1 * (‖p‖ ^ 2 - 2 * ⟪p, v⟫_ℝ + C) + l2 * (‖p‖ ^ 2 - 2 * ⟪p, w⟫_ℝ + B)
        = (l0 + l1 + l2) * ‖p‖ ^ 2 - 2 * (l1 * ⟪p, v⟫_ℝ + l2 * ⟪p, w⟫_ℝ) + (l1 * C + l2 * B) := by ring
    _ = 1 * ‖p‖ ^ 2 - 2 * (l1 * ⟪p, v⟫_ℝ + l2 * ⟪p, w⟫_ℝ) + 2 * rcSq := by rw [hsum, hl12]
    _ = ‖p‖ ^ 2 - 2 * (l1 * ⟪p, v⟫_ℝ + l2 * ⟪p, w⟫_ℝ) + rcSq + rcSq := by ring

set_option maxHeartbeats 600000 in
/-- Angle bounds and tangent sum `< 7` for acute triangles with `r_c² ≤ 0.57²` and
sides `a ≥ √3/2`, `b, c ≥ 1`, all `≤ 1.14`. -/
theorem acute_angle_bounds {A B C : ℝ}
    (hA1 : 3 / 4 ≤ A) (hA2 : A ≤ (1.14 : ℝ) ^ 2)
    (hB1 : 1 ≤ B) (hB2 : B ≤ (1.14 : ℝ) ^ 2)
    (hC1 : 1 ≤ C) (hC2 : C ≤ (1.14 : ℝ) ^ 2)
    (hrc : A * B * C / heron4 A B C ≤ (0.57 : ℝ) ^ 2) :
    let H := heron4 A B C
    let α := Real.arccos ((B + C - A) / (2 * Real.sqrt (B * C)))
    let β' := Real.arccos ((C + A - B) / (2 * Real.sqrt (C * A)))
    let γ' := Real.arccos ((A + B - C) / (2 * Real.sqrt (A * B)))
    (0.86 : ℝ) < α ∧ α < 1.004 ∧
    (1.069 : ℝ) < β' ∧ β' < 1.213 ∧
    (1.069 : ℝ) < γ' ∧ γ' < 1.213 ∧
    Real.sqrt H / (B + C - A) + Real.sqrt H / (C + A - B) + Real.sqrt H / (A + B - C) < 7 ∧
    Real.sqrt B < 1.07 ∧ Real.sqrt C < 1.07 := by
  intro H α β' γ'
  have hHpos : 0 < H := (circumradius_sq_ge_four_thirteenths hA1 (by linarith) hB1 (by linarith)
    hC1 (by linarith)).1
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hCpos : 0 < C := by linarith
  have hx : 0 < B + C - A := by linarith
  have hy : 0 < C + A - B := by linarith
  have hz : 0 < A + B - C := by linarith
  -- Cosine values in (0, 1) and sine identities
  have hcosα_sq : ((B + C - A) / (2 * Real.sqrt (B * C))) ^ 2 + H / (4 * B * C) = 1 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    dsimp only [H, heron4]; field_simp; ring
  have hcosβ_sq : ((C + A - B) / (2 * Real.sqrt (C * A))) ^ 2 + H / (4 * C * A) = 1 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    dsimp only [H, heron4]; field_simp; ring
  have hcosγ_sq : ((A + B - C) / (2 * Real.sqrt (A * B))) ^ 2 + H / (4 * A * B) = 1 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    dsimp only [H, heron4]; field_simp; ring
  have hsinα : Real.sin α = Real.sqrt H / (2 * Real.sqrt (B * C)) := by
    dsimp only [α]; rw [Real.sin_arccos]
    have hbc : 0 ≤ B * C := by positivity
    have hsq : 1 - ((B + C - A) / (2 * Real.sqrt (B * C))) ^ 2 = (Real.sqrt H / (2 * Real.sqrt (B * C))) ^ 2 := by
      simp only [div_pow, mul_pow, Real.sq_sqrt hHpos.le, Real.sq_sqrt hbc]
      rw [show (2 : ℝ) ^ 2 * (B * C) = 4 * B * C by ring]
      have h0 := hcosα_sq
      simp only [div_pow, mul_pow, Real.sq_sqrt hbc] at h0
      rw [show (2 : ℝ) ^ 2 * (B * C) = 4 * B * C by ring] at h0
      linarith
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hsinβ : Real.sin β' = Real.sqrt H / (2 * Real.sqrt (C * A)) := by
    dsimp only [β']; rw [Real.sin_arccos]
    have hca : 0 ≤ C * A := by positivity
    have hsq : 1 - ((C + A - B) / (2 * Real.sqrt (C * A))) ^ 2 = (Real.sqrt H / (2 * Real.sqrt (C * A))) ^ 2 := by
      simp only [div_pow, mul_pow, Real.sq_sqrt hHpos.le, Real.sq_sqrt hca]
      rw [show (2 : ℝ) ^ 2 * (C * A) = 4 * C * A by ring]
      have h0 := hcosβ_sq
      simp only [div_pow, mul_pow, Real.sq_sqrt hca] at h0
      rw [show (2 : ℝ) ^ 2 * (C * A) = 4 * C * A by ring] at h0
      linarith
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hsinγ : Real.sin γ' = Real.sqrt H / (2 * Real.sqrt (A * B)) := by
    dsimp only [γ']; rw [Real.sin_arccos]
    have hab : 0 ≤ A * B := by positivity
    have hsq : 1 - ((A + B - C) / (2 * Real.sqrt (A * B))) ^ 2 = (Real.sqrt H / (2 * Real.sqrt (A * B))) ^ 2 := by
      simp only [div_pow, mul_pow, Real.sq_sqrt hHpos.le, Real.sq_sqrt hab]
      rw [show (2 : ℝ) ^ 2 * (A * B) = 4 * A * B by ring]
      have h0 := hcosγ_sq
      simp only [div_pow, mul_pow, Real.sq_sqrt hab] at h0
      rw [show (2 : ℝ) ^ 2 * (A * B) = 4 * A * B by ring] at h0
      linarith
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hcosα_lt1 : (B + C - A) / (2 * Real.sqrt (B * C)) < 1 := by
    have : ((B + C - A) / (2 * Real.sqrt (B * C))) ^ 2 < 1 := by
      have : 0 < H / (4 * B * C) := by positivity
      linarith
    nlinarith [div_pos hx (by positivity : 0 < 2 * Real.sqrt (B * C))]
  have hcosβ_lt1 : (C + A - B) / (2 * Real.sqrt (C * A)) < 1 := by
    have : ((C + A - B) / (2 * Real.sqrt (C * A))) ^ 2 < 1 := by
      have : 0 < H / (4 * C * A) := by positivity
      linarith
    nlinarith [div_pos hy (by positivity : 0 < 2 * Real.sqrt (C * A))]
  have hcosγ_lt1 : (A + B - C) / (2 * Real.sqrt (A * B)) < 1 := by
    have : ((A + B - C) / (2 * Real.sqrt (A * B))) ^ 2 < 1 := by
      have : 0 < H / (4 * A * B) := by positivity
      linarith
    nlinarith [div_pos hz (by positivity : 0 < 2 * Real.sqrt (A * B))]
  have hcosα_eq : Real.cos α = (B + C - A) / (2 * Real.sqrt (B * C)) :=
    Real.cos_arccos (by linarith [div_pos hx (by positivity : 0 < 2 * Real.sqrt (B * C))]) hcosα_lt1.le
  have hcosβ_eq : Real.cos β' = (C + A - B) / (2 * Real.sqrt (C * A)) :=
    Real.cos_arccos (by linarith [div_pos hy (by positivity : 0 < 2 * Real.sqrt (C * A))]) hcosβ_lt1.le
  have hcosγ_eq : Real.cos γ' = (A + B - C) / (2 * Real.sqrt (A * B)) :=
    Real.cos_arccos (by linarith [div_pos hz (by positivity : 0 < 2 * Real.sqrt (A * B))]) hcosγ_lt1.le
  have hα_pos : 0 < α := Real.arccos_pos.mpr hcosα_lt1
  have hβ_pos : 0 < β' := Real.arccos_pos.mpr hcosβ_lt1
  have hγ_pos : 0 < γ' := Real.arccos_pos.mpr hcosγ_lt1
  have hα_lt : α < π / 2 := Real.arccos_lt_pi_div_two.mpr (by positivity)
  have hβ_lt : β' < π / 2 := Real.arccos_lt_pi_div_two.mpr (by positivity)
  have hγ_lt : γ' < π / 2 := Real.arccos_lt_pi_div_two.mpr (by positivity)
  -- Law of sines lower bounds using r_c ≤ 0.57:
  -- sin α = √H / (2 √(BC)) = √A / (2 r_c) ≥ (√3 / 2) / 1.14 > sin 0.86
  have hrc_inv : 1 / (0.57 : ℝ) ^ 2 ≤ H / (A * B * C) := by
    rw [div_le_iff₀ hHpos] at hrc
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hsinα_gt : Real.sin (0.86 : ℝ) < Real.sin α := by
    have hbc : 0 ≤ B * C := by positivity
    have hsq : ((Real.sqrt 3 / 2) / 1.14) ^ 2 ≤ Real.sin α ^ 2 := by
      rw [hsinα]
      simp only [div_pow, mul_pow, Real.sq_sqrt hHpos.le, Real.sq_sqrt hbc,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have h1 : A / (4 * (0.57 : ℝ) ^ 2) ≤ H / (4 * B * C) := by
        have hmul := mul_le_mul_of_nonneg_left hrc_inv hApos.le
        have hrew1 : A * (1 / (0.57 : ℝ) ^ 2) = A / (0.57 : ℝ) ^ 2 := by ring
        have hrew2 : A * (H / (A * B * C)) = H / (B * C) := by field_simp
        rw [hrew1, hrew2] at hmul
        have := div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 4)
        simpa [div_div, mul_comm, mul_left_comm, mul_assoc] using this
      have h2 : (3 / 4 : ℝ) / (4 * (0.57 : ℝ) ^ 2) ≤ A / (4 * (0.57 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hA1 (by norm_num)
      have hlhs : (3 : ℝ) / 2 ^ 2 / 1.14 ^ 2 = (3 / 4 : ℝ) / (4 * (0.57 : ℝ) ^ 2) := by norm_num
      have hrhs : H / (2 ^ 2 * (B * C)) = H / (4 * B * C) := by ring
      rw [hlhs, hrhs]
      exact h2.trans h1
    have hle : (Real.sqrt 3 / 2) / 1.14 ≤ Real.sin α := by
      have hpos : 0 ≤ Real.sin α := by rw [hsinα]; positivity
      nlinarith [show 0 ≤ (Real.sqrt 3 / 2) / 1.14 by positivity]
    exact sin_086_lt.trans_le hle
  have hsinβ_gt : Real.sin (1.069 : ℝ) < Real.sin β' := by
    have hca : 0 ≤ C * A := by positivity
    have hsq : (1 / (1.14 : ℝ)) ^ 2 ≤ Real.sin β' ^ 2 := by
      rw [hsinβ]
      simp only [div_pow, mul_pow, Real.sq_sqrt hHpos.le, Real.sq_sqrt hca]
      have h1 : B / (4 * (0.57 : ℝ) ^ 2) ≤ H / (4 * C * A) := by
        have hmul := mul_le_mul_of_nonneg_left hrc_inv hBpos.le
        have hrew1 : B * (1 / (0.57 : ℝ) ^ 2) = B / (0.57 : ℝ) ^ 2 := by ring
        have hrew2 : B * (H / (A * B * C)) = H / (C * A) := by field_simp
        rw [hrew1, hrew2] at hmul
        have := div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 4)
        simpa [div_div, mul_comm, mul_left_comm, mul_assoc] using this
      have h2 : (1 : ℝ) / (4 * (0.57 : ℝ) ^ 2) ≤ B / (4 * (0.57 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hB1 (by norm_num)
      have hlhs : (1 : ℝ) ^ 2 / 1.14 ^ 2 = (1 : ℝ) / (4 * (0.57 : ℝ) ^ 2) := by norm_num
      have hrhs : H / (2 ^ 2 * (C * A)) = H / (4 * C * A) := by ring
      rw [hlhs, hrhs]
      exact h2.trans h1
    have hle : 1 / (1.14 : ℝ) ≤ Real.sin β' := by
      have hpos : 0 ≤ Real.sin β' := by rw [hsinβ]; positivity
      nlinarith
    exact sin_1069_lt.trans_le hle
  have hsinγ_gt : Real.sin (1.069 : ℝ) < Real.sin γ' := by
    have hab : 0 ≤ A * B := by positivity
    have hsq : (1 / (1.14 : ℝ)) ^ 2 ≤ Real.sin γ' ^ 2 := by
      rw [hsinγ]
      simp only [div_pow, mul_pow, Real.sq_sqrt hHpos.le, Real.sq_sqrt hab]
      have h1 : C / (4 * (0.57 : ℝ) ^ 2) ≤ H / (4 * A * B) := by
        have hmul := mul_le_mul_of_nonneg_left hrc_inv hCpos.le
        have hrew1 : C * (1 / (0.57 : ℝ) ^ 2) = C / (0.57 : ℝ) ^ 2 := by ring
        have hrew2 : C * (H / (A * B * C)) = H / (A * B) := by field_simp
        rw [hrew1, hrew2] at hmul
        have := div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 4)
        simpa [div_div, mul_comm, mul_left_comm, mul_assoc] using this
      have h2 : (1 : ℝ) / (4 * (0.57 : ℝ) ^ 2) ≤ C / (4 * (0.57 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hC1 (by norm_num)
      have hlhs : (1 : ℝ) ^ 2 / 1.14 ^ 2 = (1 : ℝ) / (4 * (0.57 : ℝ) ^ 2) := by norm_num
      have hrhs : H / (2 ^ 2 * (A * B)) = H / (4 * A * B) := by ring
      rw [hlhs, hrhs]
      exact h2.trans h1
    have hle : 1 / (1.14 : ℝ) ≤ Real.sin γ' := by
      have hpos : 0 ≤ Real.sin γ' := by rw [hsinγ]; positivity
      nlinarith
    exact sin_1069_lt.trans_le hle
  -- Strictly increasing `sin` on `[0, π/2]` gives angle lower bounds:
  have hα_gt : (0.86 : ℝ) < α := by
    by_contra hle; push Not at hle
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [pi_gt_314159]) hle
    linarith
  have hβ_gt : (1.069 : ℝ) < β' := by
    by_contra hle; push Not at hle
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [pi_gt_314159]) hle
    linarith
  have hγ_gt : (1.069 : ℝ) < γ' := by
    by_contra hle; push Not at hle
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [pi_gt_314159]) hle
    linarith
  -- Angle sum α + β' + γ' = π via cos(α + β') = -cos(γ')!
  have hangle_sum : α + β' + γ' = π := by
    have hcos_add : Real.cos (α + β') = -Real.cos γ' := by
      rw [Real.cos_add, hcosα_eq, hcosβ_eq, hsinα, hsinβ, hcosγ_eq]
      have hsqA : Real.sqrt (C * A) * Real.sqrt (B * C) = C * Real.sqrt (A * B) := by
        rw [← Real.sqrt_mul (by positivity), show C * A * (B * C) = C ^ 2 * (A * B) by ring,
          Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hCpos.le]
      have hprod : (2 * Real.sqrt (B * C)) * (2 * Real.sqrt (C * A)) = 4 * C * Real.sqrt (A * B) := by
        calc
          _ = 4 * (Real.sqrt (C * A) * Real.sqrt (B * C)) := by ring
          _ = 4 * (C * Real.sqrt (A * B)) := by rw [hsqA]
          _ = _ := by ring
      rw [div_mul_div_comm, div_mul_div_comm, hprod, ← sub_div, Real.mul_self_sqrt hHpos.le]
      have hnum : (B + C - A) * (C + A - B) - H = -(2 * C * (A + B - C)) := by
        dsimp only [H, heron4]; ring
      rw [hnum]
      have hCne : C ≠ 0 := hCpos.ne'
      have hABne : Real.sqrt (A * B) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hCne, hABne]
      ring
    have hpi_sub : Real.cos (π - γ') = -Real.cos γ' := Real.cos_pi_sub γ'
    have h1 : α + β' ∈ Set.Icc 0 π := ⟨by linarith, by linarith⟩
    have h2 : π - γ' ∈ Set.Icc 0 π := ⟨by linarith, by linarith⟩
    have heq : α + β' = π - γ' := Real.injOn_cos h1 h2 (hcos_add.trans hpi_sub.symm)
    linarith
  have hpi := pi_lt_314160
  have hα_upper : α < 1.004 := by linarith
  have hβ_upper : β' < 1.213 := by linarith
  have hγ_upper : γ' < 1.213 := by linarith
  -- Tangents equal √H / (B+C-A), etc.
  have htanα : Real.tan α = Real.sqrt H / (B + C - A) := by
    rw [Real.tan_eq_sin_div_cos, hsinα, hcosα_eq]; field_simp
  have htanβ : Real.tan β' = Real.sqrt H / (C + A - B) := by
    rw [Real.tan_eq_sin_div_cos, hsinβ, hcosβ_eq]; field_simp
  have htanγ : Real.tan γ' = Real.sqrt H / (A + B - C) := by
    rw [Real.tan_eq_sin_div_cos, hsinγ, hcosγ_eq]; field_simp
  have htan_mono : ∀ {u v : ℝ}, 0 < u → u < v → v < π / 2 → Real.tan u < Real.tan v := by
    intro u v hu huv hv
    exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], huv.trans hv⟩ ⟨by linarith [Real.pi_pos], hv⟩ huv
  have htanα_lt : Real.sqrt H / (B + C - A) < 1.6 := by
    rw [← htanα]
    exact (htan_mono hα_pos hα_upper (by linarith [pi_gt_314159])).trans tan_1004_lt
  have htanβ_lt : Real.sqrt H / (C + A - B) < 2.7 := by
    rw [← htanβ]
    exact (htan_mono hβ_pos hβ_upper (by linarith [pi_gt_314159])).trans tan_1213_lt
  have htanγ_lt : Real.sqrt H / (A + B - C) < 2.7 := by
    rw [← htanγ]
    exact (htan_mono hγ_pos hγ_upper (by linarith [pi_gt_314159])).trans tan_1213_lt
  -- Side lengths √B, √C < 1.07 from √B = 2 r_c sin β' ≤ 1.14 sin(1.213) < 1.07
  have hB_lt : Real.sqrt B < 1.07 := by
    have hsin_lt : Real.sin β' < Real.sin (1.213 : ℝ) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [pi_gt_314159]) hβ_upper
    have hrel : Real.sqrt B = 2 * Real.sqrt (A * B * C / H) * Real.sin β' := by
      rw [hsinβ]
      have h1 : Real.sqrt (A * B * C / H) = Real.sqrt (C * A) * Real.sqrt B / Real.sqrt H := by
        rw [Real.sqrt_div (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; ring
      rw [h1]; field_simp
    have hrc_le : Real.sqrt (A * B * C / H) ≤ 0.57 := by
      rw [Real.sqrt_le_left (by norm_num)]; exact hrc
    have hspos : 0 ≤ Real.sin β' := by rw [hsinβ]; positivity
    have hstep1 : 2 * Real.sqrt (A * B * C / H) * Real.sin β' ≤ 1.14 * Real.sin β' := by
      have := mul_le_mul_of_nonneg_right (show 2 * Real.sqrt (A * B * C / H) ≤ 1.14 by linarith) hspos
      exact this
    have hstep2 : 1.14 * Real.sin β' < 1.14 * Real.sin (1.213 : ℝ) :=
      mul_lt_mul_of_pos_left hsin_lt (by norm_num)
    linarith [length_bound_107]
  have hC_lt : Real.sqrt C < 1.07 := by
    have hsin_lt : Real.sin γ' < Real.sin (1.213 : ℝ) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [pi_gt_314159]) hγ_upper
    have hrel : Real.sqrt C = 2 * Real.sqrt (A * B * C / H) * Real.sin γ' := by
      rw [hsinγ]
      have h1 : Real.sqrt (A * B * C / H) = Real.sqrt (A * B) * Real.sqrt C / Real.sqrt H := by
        rw [Real.sqrt_div (by positivity), ← Real.sqrt_mul (by positivity)]
      rw [h1]; field_simp
    have hrc_le : Real.sqrt (A * B * C / H) ≤ 0.57 := by
      rw [Real.sqrt_le_left (by norm_num)]; exact hrc
    have hspos : 0 ≤ Real.sin γ' := by rw [hsinγ]; positivity
    have hstep1 : 2 * Real.sqrt (A * B * C / H) * Real.sin γ' ≤ 1.14 * Real.sin γ' :=
      mul_le_mul_of_nonneg_right (show 2 * Real.sqrt (A * B * C / H) ≤ 1.14 by linarith) hspos
    have hstep2 : 1.14 * Real.sin γ' < 1.14 * Real.sin (1.213 : ℝ) :=
      mul_lt_mul_of_pos_left hsin_lt (by norm_num)
    linarith [length_bound_107]
  exact ⟨hα_gt, hα_upper, hβ_gt, hβ_upper, hγ_gt, hγ_upper, by linarith, hB_lt, hC_lt⟩

end AnnularFourierD4.Geometry4D
