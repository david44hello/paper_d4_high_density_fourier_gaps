-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Twin
public import FourierGaps.CoherentPhase
public import Projected.Endpoints

/-!
# From two progressions to one comb
Version 1.00. Part V, §4. The harmonic exclusions force opposite first
phases. The normalized offset then puts the second progression halfway
between successive sites of the first.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps FourierGaps.Line

set_option autoImplicit false

/-- The witnesses to `Twins r p` with the origin and offset specified. -/
def TwinBases (r : ℝ) {S : Type} (p : S → ℝ) (t τ : ℝ) : Prop :=
  0 ≤ τ ∧ τ < 1 / r ∧ ∃ e : ℤ × Bool ≃ S,
    ∀ n b, p (e (n, b)) = t + (n : ℝ) / r + if b then τ else 0

private theorem norm_verticalPhase (r t : ℝ) : ‖verticalPhase r t‖ = 1 := by
  simp [verticalPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- Opposite phases put the normalized offset exactly half a period away. -/
theorem twin_offset_of_opposite {q t τ : ℝ} (hq : 0 < q)
    (h₀ : 0 ≤ τ) (h₁ : τ < 1 / (q / 2))
    (hop : verticalPhase (q / 2) t + verticalPhase (q / 2) (t + τ) = 0) :
    τ = 1 / q := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, q / 2 * τ - 1 / 2 = (k : ℝ) := by
    rw [← exp_two_pi_I_mul_real_eq_one_iff]
    calc
      _ = verticalPhase (q / 2) t / verticalPhase (q / 2) (t + τ) /
          Complex.exp (Real.pi * Complex.I) := by
        unfold verticalPhase
        rw [← Complex.exp_sub, ← Complex.exp_sub]
        congr 1
        push_cast
        ring
      _ = 1 := by
        have hn : verticalPhase (q / 2) (t + τ) ≠ 0 := Complex.exp_ne_zero _
        rw [div_eq_one_iff_eq (Complex.exp_ne_zero _), div_eq_iff hn, Complex.exp_pi_mul_I,
          neg_one_mul]
        exact eq_neg_of_add_eq_zero_left hop
  have hlo : (-1 : ℝ) < k := by
    linarith only [hk, mul_nonneg (half_pos hq).le h₀]
  have hhi : (k : ℝ) < 1 := by
    linarith only [hk, (lt_div_iff₀ (half_pos hq)).mp h₁]
  norm_cast at hlo hhi
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero] at hk
  apply (eq_div_iff hq.ne').mpr
  linarith only [hk]

/-- The two labels enumerate even and odd integers, including negative ones. -/
private def interleave : ℤ × Bool ≃ ℤ where
  toFun x := 2 * x.1 + if x.2 then 1 else 0
  invFun k := (k / 2, decide (k % 2 = 1))
  left_inv := by
    rintro ⟨n, b⟩
    cases b <;> simp
    omega
  right_inv := by
    intro k
    simp only [decide_eq_true_eq]
    split <;> omega

/-- Interleave the two labeled progressions without losing any occurrences. -/
theorem comb_of_opposite_twins {S : Type} {p : S → ℝ} {q t τ : ℝ}
    (hq : 0 < q) (hb : TwinBases (q / 2) p t τ)
    (hop : verticalPhase (q / 2) t + verticalPhase (q / 2) (t + τ) = 0) :
    Comb q p := by
  obtain ⟨h₀, h₁, e, he⟩ := hb
  have hτ := twin_offset_of_opposite hq h₀ h₁ hop
  refine ⟨t, interleave.symm.trans e, fun k => ?_⟩
  obtain ⟨⟨n, b⟩, rfl⟩ := interleave.surjective k
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, he, hτ]
  cases b <;> simp [interleave, div_div_eq_mul_div] <;> ring

/-- Part V, §4. For any choice of twin bases, suppose the first sums agree
up to sign and constant second and fourth sums must vanish. Then every
line is a single comb of density `q`. -/
theorem comb_of_twins {I : Type*} {S : I → Type} {p : ∀ i, S i → ℝ} {q : ℝ}
    (hq : 0 < q) (ht : ∀ i, Twins (q / 2) (p i))
    (hh : ∀ t τ : I → ℝ, (∀ i, TwinBases (q / 2) (p i) (t i) (τ i)) →
      let a := fun i => verticalPhase (q / 2) (t i)
      let b := fun i => verticalPhase (q / 2) (t i + τ i)
      Endpoints.SignedPhaseSums a b ∧
      (∀ c : ℂ, (∀ i, a i ^ 2 + b i ^ 2 = c) → c = 0) ∧
      (∀ c : ℂ, (∀ i, a i ^ 4 + b i ^ 4 = c) → c = 0)) :
    ∀ i, Comb q (p i) := by
  unfold Twins at ht
  choose t τ hb using ht
  obtain ⟨hs, h₂, h₄⟩ := hh t τ hb
  have hop := Endpoints.phase_line_endpoint
    (fun i => norm_verticalPhase (q / 2) (t i))
    (fun i => norm_verticalPhase (q / 2) (t i + τ i)) hs h₂ h₄
  exact fun i => comb_of_opposite_twins hq (hb i) (hop i)

end Projected
