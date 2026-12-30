-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.RowModel
public import Projected.Narrow
public import FourierGaps.WaveMode

/-!
# Spectral exclusion on a single row
Version 1.00. Part III, §§6–7. A cardinal test selects the row, and the
remaining integer samples pair a first-coordinate test with the fiber sums.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line

set_option autoImplicit false

private theorem wave_sub_int {A : SeqC} {t : ℝ} (ht : Wave A t) (k : ℤ) :
    Wave A (t - k) := by
  have hf (m : ℤ) : freq (-(k : ℝ)) (m : ℂ) = 1 := by
    unfold freq
    convert Complex.exp_int_mul_two_pi_mul_I (-k * m) using 2
    push_cast
    ring
  simpa only [sub_eq_add_neg, hf, one_mul] using wave_mod (r := -(k : ℝ)) ht

namespace Rows
variable {X : Config} (G : Rows X)

-- Regroup the summable row by column, keeping all occurrences at each label.
private theorem regroup_row (j : ℤ) (l : Test) (F : X.Site → ℂ)
    {d : ℂ} (hd : d ≠ 0) {A : SeqC}
    (hA : ∀ m, HasSum (fun i : G.fiber m j => F i.val) (d * A m))
    (hs : HasSum (fun i : G.row j => atInt l (G.f i.val).1 * F i.val) 0) :
    HasSum (fun m => A m * atInt l m) 0 := by
  let col (i : G.row j) := (G.f i.val).1
  have hs' := hs.mul_left d⁻¹
  rw [mul_zero] at hs'
  refine ((Equiv.sigmaFiberEquiv col).hasSum_iff.mpr hs').sigma ?_
  intro m
  let e : {i : G.row j // col i = m} ≃ G.fiber m j :=
    { toFun := fun i => ⟨i.val.val, Prod.ext i.property i.val.property⟩
      invFun := fun i => ⟨⟨i.val, congrArg Prod.snd i.property⟩, congrArg Prod.fst i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hm := (hA m).mul_left (d⁻¹ * atInt l m)
  rw [mul_mul_mul_comm, inv_mul_cancel₀ hd, one_mul, mul_comm _ (A m)] at hm
  refine (e.hasSum_iff.mpr hm).congr_fun ?_
  intro i
  change d⁻¹ * (atInt l (col i.val) * F i.val.val) = d⁻¹ * atInt l m * F i.val.val
  rw [i.property, mul_assoc]

/-- Every integer translate of a row frequency lies outside the open gap.
The horizontal test may be centered at any common origin. -/
theorem row_signal_at (hG : G.TestIdentity) (j : ℤ) {u : Pair} (hu : Axes G.a u)
    (p : E4) {g h : Test} (hg : HasCompactSupport g) (hh : HasCompactSupport h)
    {S : ℝ} (hD : InDisk g h S) (h0 : g 0 * h 0 = 0) {d : ℂ} (hd : d ≠ 0) {A : SeqC}
    (hA : ∀ m, HasSum (fun i : G.fiber m j => planarValue u g h (X.pos i.val - p)) (d * A m))
    (t : ℝ) (ht : Wave A t) (k : ℤ) :
    1 ≤ S + (G.q j)^2 * (t - k)^2 + 1 / (4 * G.b^2) := by
  apply le_of_not_gt
  intro hlt
  have ho : IsOpen {z : ℝ × ℝ | S + (G.q j)^2 * z.1^2 + z.2^2 / G.b^2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  rw [← div_div, ← show (1 / 2 : ℝ)^2 = 1 / 4 by norm_num] at hlt
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho (t - k, 1 / 2) hlt
  rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo] at hsub
  obtain ⟨l, hl, hls, hn⟩ := wave_sub_int ht k ε hε
  obtain ⟨w, hw, hw'⟩ := exists_between (lt_add_of_pos_right (1 / 2 : ℝ) hε)
  obtain ⟨r, hr, hrs, hr0, hrf⟩ := narrow_cardinal j hw
  have hreg : G.Region j l r g h := by
    intro s hs v hv x hx y hy
    have hsw : S + (G.q j)^2 * s^2 + w^2 / G.b^2 < 1 :=
      @hsub (s, w) ⟨hls hs, (sub_lt_self _ hε).trans hw, hw'⟩
    have hvw := div_le_div_of_nonneg_right (sq_le_sq' (hrs hv).1.le (hrs hv).2.le)
      (sq_nonneg G.b)
    rw [mul_pow, div_pow]
    linarith only [hsw, hvw, hD x hx y hy]
  have hs := hG j u hu p l r g h hl hr hg hh hreg hr0 hrf
  rw [mul_assoc _ (g 0), h0, mul_zero] at hs
  exact hn (G.regroup_row j l (fun i => planarValue u g h (X.pos i - p)) hd hA hs)

/-- Row spectral exclusion for planar samples taken at the original positions. -/
theorem row_signal (hG : G.TestIdentity) (j : ℤ) {u : Pair} (hu : Axes G.a u)
    {g h : Test} (hg : HasCompactSupport g) (hh : HasCompactSupport h)
    {S : ℝ} (hD : InDisk g h S) (h0 : g 0 * h 0 = 0) {d : ℂ} (hd : d ≠ 0) {A : SeqC}
    (hA : ∀ m, HasSum (fun i : G.fiber m j => planarValue u g h (X.pos i.val)) (d * A m))
    (t : ℝ) (ht : Wave A t) (k : ℤ) :
    1 ≤ S + (G.q j)^2 * (t - k)^2 + 1 / (4 * G.b^2) :=
  G.row_signal_at hG j hu 0 hg hh hD h0 hd (by simpa only [sub_zero] using hA) t ht k

end Rows
end Projected
