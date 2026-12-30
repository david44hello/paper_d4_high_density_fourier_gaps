-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ExactComb
public import FourierGaps.HeightDensity
public import FourierGaps.ModeArc
public import FourierGaps.ArbitraryArc
public import FourierGaps.CoherentPhase

/-!
# Recovering transverse rows from the two height tests
Version 1.00. Part III, §5. Keep the original occurrence labels when recovering
the comb. At low first frequency the shifts are affine modulo the row step.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps FourierGaps.Line

set_option autoImplicit false

variable {I : Type} {p t : I → ℝ} {ρ q b d δ η : ℝ}

/-- The unweighted test determines the heights with multiplicity. The same test
at the first reciprocal frequency excludes a spacing larger than one. -/
theorem row_heights (hρ : 0 < ρ) (hu : ρ < 2) (ht : LineTB p)
    (hg : heightGap p (fun _ => 1) ρ 1) :
    1 / 2 < 1 / ρ ∧ 1 / ρ ≤ 1 ∧
      ∃ (e : ℤ ≃ I) (z : ℝ), ∀ j, p (e j) = 1 / ρ * (j : ℝ) + z := by
  have hc := exact_comb hρ (by linarith only [hu] : ρ / 2 < 1) ht hg
  have hl := comb_density hρ hc hg
  obtain ⟨z, e, he⟩ := hc
  refine ⟨(lt_div_iff₀ hρ).mpr (by linarith only [hu]),
    (div_le_iff₀ hρ).mpr (by simpa using hl), e, z, fun j => ?_⟩
  rw [he]
  ring

/-- At the endpoint 24/25 the normalized gap still strictly exceeds 1/4. -/
theorem row_normalized_gap (hq : 0 < q) (hu : q ≤ 24 / 25) (hb : 1 / 2 < b)
    (hqb : q ≤ b) : 1 / 4 < b * Real.sqrt (1 - q ^ 2) := by
  rcases le_total q (1 / 2) with hs | hs
  · have hr : 1 / 2 < Real.sqrt (1 - q ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith only [hq, hs])
    calc
      (1 : ℝ) / 4 = 1 / 2 * (1 / 2) := by norm_num
      _ < b * (1 / 2) := mul_lt_mul_of_pos_right hb (by norm_num)
      _ < b * Real.sqrt (1 - q ^ 2) := mul_lt_mul_of_pos_left hr (by linarith only [hb])
  -- For x = q², (x - (7/25)²)((24/25)² - x) gives a lower bound on x(1-x).
  have hl : 0 ≤ q ^ 2 - (7 / 25) ^ 2 := by nlinarith only [hs]
  have hh : 0 ≤ (24 / 25) ^ 2 - q ^ 2 := by nlinarith only [hq, hu]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hqb (Real.sqrt_nonneg _))
  apply (sq_lt_sq₀ (by norm_num) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by linarith only [hh] : 0 ≤ 1 - q ^ 2)]
  linarith only [mul_nonneg hl hh]

/-- The first shift phases on the recovered comb are a character times their
value at zero. Centering at -1/2 undoes the modulation in `height_arc`. -/
theorem row_phase_character {e : ℤ ≃ I} {z : ℝ} (hρ : 0 < ρ)
    (he : ∀ j, p (e j) = 1 / ρ * (j : ℝ) + z)
    (hr : 1 / 4 < 1 / ρ * Real.sqrt (1 - q ^ 2))
    (hg : heightGap p (fun i => freq q (t i : ℂ)) 0 (Real.sqrt (1 - q ^ 2))) :
    Line.pure (fun j => freq q (t (e j) : ℂ)) := by
  let a : SeqC := fun j => freq q (t (e j) : ℂ)
  have ha (j : ℤ) : ‖a j‖ = 1 := by simp [a, norm_freq]
  have he' (j : ℤ) : p (e j) = z + (j : ℝ) / ρ := by rw [he]; ring
  have hg' : heightGap (fun j : ℤ => z + (j : ℝ) / ρ) a 0 (Real.sqrt (1 - q ^ 2)) := by
    intro φ hc hs
    simpa only [Function.comp_def, he', a] using e.hasSum_iff.mpr (hg φ hc hs)
  have hw : 1 / 2 - Real.sqrt (1 - q ^ 2) / ρ < 1 / 4 := by
    rw [show Real.sqrt (1 - q ^ 2) / ρ = 1 / ρ * Real.sqrt (1 - q ^ 2) by ring]
    linarith only [hr]
  refine ArcAt.character (-(1 / 2)) _ a ?_ hw ha
  rw [arcAt_iff_modulation, neg_neg]
  exact height_arc a (fun j => (ha j).le) ρ z _ hρ hg'

/-- Lift a character of the first shift phases back to real shifts modulo `d`.
The integer correction can be different on each row. -/
theorem row_shifts_affine {u : ℤ → ℝ} (hd : 0 < d)
    (h : Line.pure (fun j => freq (1 / d) (u j : ℂ))) :
    ∃ s : ℝ, ∀ j : ℤ, ∃ k : ℤ, u j = u 0 + s * (j : ℝ) + d * (k : ℝ) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨d * r, fun j => ?_⟩
  have hint : ∃ k : ℤ, (u j - u 0) / d - r * (j : ℝ) = (k : ℝ) := by
    rw [← exp_two_pi_I_mul_real_eq_one_iff]
    have hj := hr j
    simp only [freq] at hj
    rw [← Complex.exp_add, ← div_eq_one_iff_eq (Complex.exp_ne_zero _),
      ← Complex.exp_sub] at hj
    convert hj using 2
    push_cast
    ring
  obtain ⟨k, hk⟩ := hint
  refine ⟨k, ?_⟩
  linarith only [(div_eq_iff hd.ne').mp (sub_eq_iff_eq_add.mp hk)]

/-- Part III, §5 after averaging. The unweighted gap fixes the row indexing
in both branches. Only the low-frequency branch needs the weighted gap, with
`freq q (t i)` equal to the positive phase exp(2πi q tᵢ). -/
theorem rowTest (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hd : 0 < d)
    (hρ : 0 < δ * d) (hu : δ * d ≤ 2 - η) (hη : 2 - η < 2)
    (ht : LineTB p) (hg : heightGap p (fun _ => 1) (δ * d) 1)
    (hw : 1 / d ≤ 24 / 25 →
      heightGap p (fun i => freq (1 / d) (t i : ℂ)) 0 (Real.sqrt (1 - (1 / d) ^ 2))) :
    let b := 1 / (δ * d)
    let q := 1 / d
    1 / 2 < b ∧ b ≤ 1 ∧ q = b * δ ∧ q ≤ b ∧
      ∃ (e : ℤ ≃ I) (z : ℝ), (∀ j, p (e j) = b * (j : ℝ) + z) ∧
        (q ≤ 24 / 25 → Line.pure (fun j => freq q (t (e j) : ℂ)) ∧
          ∃ s : ℝ, ∀ j : ℤ, ∃ k : ℤ,
            t (e j) = t (e 0) + s * (j : ℝ) + d * (k : ℝ)) := by
  obtain ⟨hb, hb₁, e, z, he⟩ := row_heights hρ (hu.trans_lt hη) ht hg
  have hq : 1 / d = 1 / (δ * d) * δ := by field_simp
  have hqb : 1 / d ≤ 1 / (δ * d) :=
    hq.le.trans (mul_le_of_le_one_right (by positivity) hδ₁)
  refine ⟨hb, hb₁, hq, hqb, e, z, he, fun hlo => ?_⟩
  have hr := row_normalized_gap (one_div_pos.mpr hd) hlo hb hqb
  have hc := row_phase_character hρ he hr (hw hlo)
  exact ⟨hc, row_shifts_affine hd hc⟩

end Projected
