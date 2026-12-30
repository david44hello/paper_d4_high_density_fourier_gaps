-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.SharpPhase
public import FourierGaps.DoubleSign
public import FourierGaps.TwinHeights
public import FourierGaps.WaveMode

/-!
# The single-period test after height scaling
Version 1.00. Part VI, §2. The two progressions count occurrences. The weighted
gap determines a common frequency and the relative sign for distinct shifts.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps FourierGaps.Line

set_option autoImplicit false

variable {I : Type} {p : I → ℝ} {w : I → ℂ} {Q h ξ : ℝ} {e : ℤ × Bool ≃ I}

/-- The frequency in the height variable is `ξ`. In the integer index it is
`ξ / Q`. Multiplying by the negative vertical phase leaves opposite constants. -/
def PeriodCharacter (Q ξ : ℝ) (p : I → ℝ) (w : I → ℂ) (e : ℤ × Bool ≃ I) : Prop :=
  (∀ n b, w (e (n, b)) = w (e (0, b)) * freq (ξ / Q) (n : ℂ)) ∧
  ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ n b,
    w (e (n, b)) * verticalPhase ξ (p (e (n, b))) = if b then -c else c

theorem PeriodCharacter.paired (hc : PeriodCharacter Q ξ p w e) :
    FourierGaps.Line.paired (fun n => w (e (n, false))) (fun n => w (e (n, true))) :=
  ⟨ξ / Q, fun n => hc.1 n false, fun n => hc.1 n true⟩

/-- The common mode belongs to the Fourier support of each sequence. -/
theorem PeriodCharacter.wave (hc : PeriodCharacter Q ξ p w e) (b : Bool) :
    Wave (fun n => w (e (n, b))) (ξ / Q) := by
  refine wave_mode ?_ (fun n => hc.1 n b)
  obtain ⟨c, hu, he⟩ := hc.2
  have hn : c ≠ 0 := norm_pos_iff.mp (by rw [hu]; exact zero_lt_one)
  apply left_ne_zero_of_mul (b := verticalPhase ξ (p (e (0, b))))
  rw [he]
  cases b <;> simp [hn]

/-- Squaring the corrected weights gives one common phase on all occurrences. -/
theorem PeriodCharacter.squared (hc : PeriodCharacter Q ξ p w e) :
    ∃ C : ℂ, ‖C‖ = 1 ∧ ∀ i, w i ^ 2 * verticalPhase (2 * ξ) (p i) = C := by
  obtain ⟨c, hu, he⟩ := hc.2
  refine ⟨c ^ 2, by rw [norm_pow, hu, one_pow], fun i => ?_⟩
  have hd : verticalPhase (2 * ξ) (p i) = verticalPhase ξ (p i) ^ 2 := by
    unfold verticalPhase
    rw [pow_two, ← Complex.exp_add]
    apply congrArg Complex.exp
    push_cast
    ring
  rw [hd, ← mul_pow]
  obtain ⟨⟨n, b⟩, rfl⟩ := e.surjective i
  rw [he]
  cases b <;> simp

/-- With the positive horizontal phase convention, the vertical component
of the grid normal is `-2 * ξ`. Every period translate adds an even integer. -/
theorem PeriodCharacter.grid {x : I → ℝ} {u : ℝ}
    (hc : PeriodCharacter Q ξ p (fun i => freq u (x i : ℂ)) e) :
    ∃ t : ℝ, ∀ i, ∃ n : ℤ, 2 * (u * x i - ξ * p i) = t + (n : ℝ) := by
  obtain ⟨C, _, hC⟩ := hc.squared
  let f (i : I) := 2 * (u * x i - ξ * p i)
  have he (i : I) : Complex.exp (2 * Real.pi * Complex.I * (f i : ℂ)) = C := by
    rw [← hC i]
    unfold f freq verticalPhase
    rw [pow_two, ← Complex.exp_add, ← Complex.exp_add]
    apply congrArg Complex.exp
    push_cast
    ring
  let j := e (0, false)
  refine ⟨f j, fun i => ?_⟩
  have hint : ∃ n : ℤ, f i - f j = (n : ℝ) := by
    rw [← exp_two_pi_I_mul_real_eq_one_iff, Complex.ofReal_sub, mul_sub,
      Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _), he, he]
  obtain ⟨n, hn⟩ := hint
  exact ⟨n, by rw [← hn, add_comm, sub_add_cancel]⟩

/-- At a repeated height, opposite horizontal phases put the two cosets
half a period apart, modulo the original period. -/
theorem period_half_step {u x y : ℝ} (hc : freq u (x : ℂ) + freq u (y : ℂ) = 0) :
    ∃ n : ℤ, u * (y - x) = 1 / 2 + (n : ℝ) := by
  have hint : ∃ n : ℤ, u * (y - x) - 1 / 2 = (n : ℝ) := by
    have hπ : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
        Real.pi * Complex.I := by push_cast; ring
    rw [← exp_two_pi_I_mul_real_eq_one_iff, Complex.ofReal_sub, mul_sub, Complex.exp_sub,
      div_eq_one_iff_eq (Complex.exp_ne_zero _), hπ, Complex.exp_pi_mul_I,
      Complex.ofReal_mul, Complex.ofReal_sub, ← mul_assoc, mul_sub, Complex.exp_sub,
      div_eq_iff (Complex.exp_ne_zero _), neg_one_mul]
    exact eq_neg_of_add_eq_zero_right hc
  obtain ⟨n, hn⟩ := hint
  exact ⟨n, by rw [← hn, add_comm, sub_add_cancel]⟩

/-- The offset is relative to the first origin `t`. When it is zero, the
two labels at each height remain distinct and their weights cancel. -/
def PeriodTest (Q h : ℝ) (p : I → ℝ) (w : I → ℂ) : Prop :=
  ∃ t τ : ℝ, 0 ≤ τ ∧ τ < 1 / Q ∧ ∃ e : ℤ × Bool ≃ I,
    (∀ n b, p (e (n, b)) = t + (n : ℝ) / Q + if b then τ else 0) ∧
    ((τ = 0 ∧ ∀ n, w (e (n, false)) + w (e (n, true)) = 0) ∨
     (0 < τ ∧ ∃ ξ : ℝ, |ξ| ≤ Q - h ∧ PeriodCharacter Q ξ p w e))

/-- The unweighted density is twice the density of either progression. -/
theorem period_twins (hQ : 1 ≤ Q) (hh : h ≤ 1) (hsep : Q - h < 1 / 2)
    (ht : LineTB p) (hw : ∀ i, ‖w i‖ = 1)
    (hg : heightGap p (fun _ => 1) (2 * Q) 1) (hg' : heightGap p w 0 h) :
    Twins Q p := by
  simpa only [mul_div_cancel_left₀ Q two_ne_zero] using
    twin_heights (by linarith only [hQ]) hh (by linarith only [hsep]) ht hw hg hg'

-- Remove the index character at the actual height, keeping the offset factor
-- in the same form as in double_sign.
private theorem period_phase (hQ : 0 < Q) (s t d : ℝ) (n : ℤ) :
    freq s (n : ℂ) * verticalPhase (Q * s) (t + (n : ℝ) / Q + d) =
      freq (-(Q * d)) (s : ℂ) * verticalPhase (Q * s) t := by
  unfold freq verticalPhase
  rw [← Complex.exp_add, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hQ.ne']
  ring

/-- For an already split height list, only the weighted gap and the relative
radius bounds are needed. This also applies in the original height units. -/
theorem period_test_of_twins (hQ : 0 < Q) (hl : Q / 2 < h) (hu : h ≤ Q)
    (ht : Twins Q p) (hw : ∀ i, ‖w i‖ = 1) (hg : heightGap p w 0 h) :
    PeriodTest Q h p w := by
  obtain ⟨t, τ, hτ, hτ', e, he⟩ := ht
  refine ⟨t, τ, hτ, hτ', e, he, ?_⟩
  have hgap := double_scale e hQ he hg
  have hr : 1 / 2 < h / Q := (lt_div_iff₀ hQ).mpr (by linarith only [hl])
  rcases hτ.eq_or_lt with hz | hp
  · rw [← hz, mul_zero] at hgap
    exact Or.inl ⟨hz.symm, double_cancel hr hgap⟩
  have hd : Q * τ < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hQ).mp hτ'
  obtain ⟨s, hs, ha, hb⟩ := double_phase_sharp (mul_pos hQ hp) hd
    (fun n => hw (e (n, false))) (fun n => hw (e (n, true))) hgap
    ((div_le_iff₀ hQ).mpr (by simpa using hu)) hr
  have hsign := double_sign hgap ha hb (by linarith only [hs, hr])
  refine Or.inr ⟨hp, Q * s, ?_, ?_, w (e (0, false)) * verticalPhase (Q * s) t, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hQ]
    refine (mul_le_mul_of_nonneg_left hs hQ.le).trans_eq ?_
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hQ.ne']
  · rw [mul_div_cancel_left₀ _ hQ.ne']
    intro n b
    cases b
    · exact ha n
    · exact hb n
  · rw [norm_mul, hw, one_mul]
    simp [verticalPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  · intro n b
    rw [he]
    cases b
    · rw [ha n, mul_assoc, period_phase hQ]
      simp [freq]
    · simp only [ite_true]
      rw [hb n, mul_assoc, period_phase hQ, ← mul_assoc,
        eq_neg_of_add_eq_zero_right hsign, neg_mul]

/-- Part VI, §2 with scaled heights, density `2 * Q` and radii `1` and `h`.
The separation bound implies both `Q / 2 < h` and `2 * (Q - 1) < 1`. -/
theorem period_test (hQ : 1 ≤ Q) (hh : h ≤ 1) (hsep : Q - h < 1 / 2)
    (ht : LineTB p) (hw : ∀ i, ‖w i‖ = 1)
    (hg : heightGap p (fun _ => 1) (2 * Q) 1) (hg' : heightGap p w 0 h) :
    PeriodTest Q h p w :=
  period_test_of_twins (by linarith only [hQ]) (by linarith only [hQ, hsep])
    (hh.trans hQ) (period_twins hQ hh hsep ht hw hg hg') hw hg'

/-- Return to the original heights. With `d = √m`, the progressions have spacing
`1 / k` and the common frequency in the distinct case has modulus at most `k - s`. -/
theorem PeriodTest.unscale {k s d : ℝ} (hd : 0 < d)
    (ht : PeriodTest (k / d) (s / d) (fun i => d * p i) w) :
    PeriodTest k s p w := by
  obtain ⟨t, τ, hτ, hτ', e, he, hc⟩ := ht
  refine ⟨t / d, τ / d, div_nonneg hτ hd.le, ?_, e, ?_, ?_⟩
  · rw [div_lt_iff₀ hd, mul_comm, ← mul_div_assoc, mul_one]
    rwa [one_div, inv_div] at hτ'
  · intro n b
    have hx := congrArg (fun x : ℝ => x / d) (he n b)
    dsimp only at hx
    rw [mul_div_cancel_left₀ _ hd.ne', add_div, add_div, div_div_eq_mul_div,
      div_right_comm ((n : ℝ) * d), mul_div_cancel_right₀ _ hd.ne'] at hx
    cases b <;> simpa using hx
  rcases hc with ⟨hz, hw⟩ | ⟨hp, ξ, hξ, ha, c, hu, hb⟩
  · exact Or.inl ⟨by rw [hz, zero_div], hw⟩
  · refine Or.inr ⟨div_pos hp hd, ξ * d, ?_, ?_, c, hu, ?_⟩
    · rw [abs_mul, abs_of_pos hd, ← le_div_iff₀ hd, sub_div]
      exact hξ
    · rwa [div_div_eq_mul_div] at ha
    · intro n b
      rw [← hb n b]
      unfold verticalPhase
      push_cast
      simp only [mul_assoc]

end Projected
