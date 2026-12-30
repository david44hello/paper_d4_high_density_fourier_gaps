-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Planar
public import Projected.Collapse
public import FourierGaps.ModeArc
public import FourierGaps.ArbitraryArc
import all Projected.PeriodHeight

/-!
# The first two frequencies on the endpoint row grid
Version 1.00. Part VI, §1. Count both horizontal progressions on each row.
The first phase sum alternates, and a constant second sum must vanish.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line FourierTransform Endpoints
open scoped InnerProductSpace

set_option autoImplicit false

variable {X : Config} {S : Set X.Site} {a u : Pair} {k τ W q M R : ℝ}
    {f : S → ℤ} {t r : ℤ → ℝ}

/-- Sample horizontal harmonic `l` with a separate orbit for each of the two
shifts, then sum the two contributions at each height. -/
theorem DiskGap.grid_twin_heightGap (hg : DiskGap X S a q M) (hu : Axes a u)
    (hW : 0 < W) (hf : ∀ i, ⟪u 1, X.pos i.val⟫_ℝ = τ + (f i : ℝ) / k)
    (ht : ∀ j, TwinBases W (fun i : {i : S // f i = j} => ⟪u 0, X.pos i.val.val⟫_ℝ)
      (t j) (r j))
    (l : ℕ) (hl : l ≠ 0) (hR : ((l : ℝ) * W) ^ 2 + R ^ 2 ≤ M) :
    heightGap (fun j : ℤ => τ + (j : ℝ) / k)
      (fun j => verticalPhase W (t j) ^ l + verticalPhase W (t j + r j) ^ l) 0 R := by
  choose e he using fun j => (ht j).2.2
  let E : (ℤ × Bool) × ℤ ≃ S :=
    (Equiv.prodAssoc ℤ Bool ℤ).trans ((Equiv.prodCongr (Equiv.refl ℤ)
      (Equiv.prodComm Bool ℤ)).trans ((Equiv.sigmaEquivProdOfEquiv
        (fun j => (e j).symm)).symm.trans (Equiv.sigmaFiberEquiv f)))
  let s (i : ℤ × Bool) := t i.1 + if i.2 then r i.1 else 0
  let y (i : ℤ × Bool) := τ + (i.1 : ℝ) / k
  have first (i : ℤ × Bool) (n : ℤ) :
      ⟪u 0, X.pos (E (i, n)).val⟫_ℝ = s i + (n : ℝ) / W :=
    (he i.1 n i.2).trans (add_right_comm _ _ _)
  have second (i : ℤ × Bool) (n : ℤ) :
      ⟪u 1, X.pos (E (i, n)).val⟫_ℝ = y i := by
    rw [hf]
    change τ + (f (e i.1 (n, i.2)).val : ℝ) / k = _
    rw [(e i.1 (n, i.2)).property]
  have gap := hg.period_harmonic hu hW E first second (l : ℤ) R
    (by simpa only [Int.cast_natCast] using hR)
  rw [ite_eq_right (Int.natCast_ne_zero.mpr hl), Int.cast_natCast] at gap
  have hp (x : ℝ) : verticalPhase (l * W) x = verticalPhase W x ^ l := by
    rw [verticalPhase, verticalPhase, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  intro φ hc hs
  refine (gap φ hc hs).prod_fiberwise fun j => ?_
  simpa [s, y, Fintype.sum_bool, hp, add_mul, add_comm] using
    hasSum_fintype (fun b : Bool => verticalPhase (l * W) (s (j, b)) * (𝓕 φ) (y (j, b)))

private theorem grid_phase_norm (W x : ℝ) : ‖verticalPhase W x‖ = 1 := by
  simp [verticalPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- Normalize the two phase powers by their total multiplicity to apply
the unit-disk arc theorem. The shift of the grid origin is arbitrary. -/
theorem DiskGap.grid_twin_arc (hg : DiskGap X S a q M) (hu : Axes a u)
    (hW : 0 < W) (hk : 0 < k) (hf : ∀ i, ⟪u 1, X.pos i.val⟫_ℝ = τ + (f i : ℝ) / k)
    (ht : ∀ j, TwinBases W (fun i : {i : S // f i = j} => ⟪u 0, X.pos i.val.val⟫_ℝ)
      (t j) (r j))
    (l : ℕ) (hl : l ≠ 0) (hR : ((l : ℝ) * W) ^ 2 + R ^ 2 ≤ M) :
    ArcAt (-(1 / 2)) (1 / 2 - R / k)
      (fun j => (verticalPhase W (t j) ^ l + verticalPhase W (t j + r j) ^ l) / 2) := by
  rw [arcAt_iff_modulation, neg_neg]
  refine height_arc _ ?_ k τ R hk ?_
  · intro j
    rw [norm_div, Complex.norm_two, div_le_iff₀ (by norm_num), one_mul]
    apply (norm_add_le _ _).trans
    norm_num [norm_pow, grid_phase_norm]
  · intro φ hc hs
    have h := (hg.grid_twin_heightGap hu hW hf ht l hl hR φ hc hs).mul_right (2 : ℂ)⁻¹
    rw [Complex.ofReal_zero, zero_mul, zero_mul] at h
    rw [Complex.ofReal_zero, zero_mul]
    refine h.congr_fun fun j => ?_
    dsimp only
    rw [div_eq_mul_inv, mul_right_comm]

private theorem grid_half_freq (j : ℤ) : freq (-(1 / 2)) (j : ℂ) = (-1 : ℂ) ^ j := by
  have he : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [freq, ← he, ← Complex.exp_intCast_mul]
  congr 1
  push_cast
  ring

variable {α : ℝ}

private theorem grid_endpoint_bounds (hk : k = threshold) (hα : α = (1 / 2) / k) :
    0 < k ∧ 0 < α / 2 ∧ (α / 2) ^ 2 + (k / 2) ^ 2 = 1 / 2 ∧ α ^ 2 < 1 / 2 := by
  have hs : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hk₀ : 0 < k := by rw [hk, threshold]; positivity
  have ha : α = (Real.sqrt 3 - 1) / 2 := by
    rw [hα, div_eq_iff hk₀.ne', hk, threshold]
    linarith only [hs₂]
  refine ⟨hk₀, by rw [hα]; positivity, ?_, ?_⟩
  · rw [ha, hk, threshold]
    linarith only [hs₂]
  · rw [ha]
    linarith only [hs, hs₂]

namespace DiskGap

variable (hg : DiskGap X S a (1 / 2) (1 / 2)) (hu : Axes a u)
    (hk : k = threshold) (hα : α = (1 / 2) / k)
    (hf : ∀ i, ⟪u 1, X.pos i.val⟫_ℝ = τ + (f i : ℝ) / k)
    (ht : ∀ j, TwinBases (α / 2)
      (fun i : {i : S // f i = j} => ⟪u 0, X.pos i.val.val⟫_ℝ) (t j) (r j))

include hg hu hk hα hf ht

/-- At the first frequency the spectral arc shrinks to the single
class of one half, even when the two phases cancel. -/
theorem grid_first_sum :
    ∃ c : ℂ, ∀ j : ℤ, verticalPhase (α / 2) (t j) + verticalPhase (α / 2) (t j + r j) =
      c * (-1 : ℂ) ^ j := by
  obtain ⟨hk₀, hW, he, _⟩ := grid_endpoint_bounds hk hα
  have harc := hg.grid_twin_arc hu hW hk₀ hf ht 1 one_ne_zero (R := k / 2)
    (by simpa using he.le)
  rw [show 1 / 2 - k / 2 / k = 0 by field_simp; ring] at harc
  refine ⟨verticalPhase (α / 2) (t 0) + verticalPhase (α / 2) (t 0 + r 0), fun j => ?_⟩
  have hj := ArcAt.single _ _ harc j
  simp only [pow_one, grid_half_freq] at hj
  linear_combination (2 : ℂ) * hj

/-- The second harmonic still has an open gap at zero. A nonzero
constant would have a frequency there. -/
theorem grid_second_sum (c : ℂ)
    (hc : ∀ j, verticalPhase (α / 2) (t j) ^ 2 + verticalPhase (α / 2) (t j + r j) ^ 2 = c) :
    c = 0 := by
  obtain ⟨hk₀, hW, _, hlt⟩ := grid_endpoint_bounds hk hα
  let R := Real.sqrt (1 / 2 - α ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
  have harc := hg.grid_twin_arc hu hW hk₀ hf ht 2 (by decide) (R := R) (by
    unfold R
    rw [Real.sq_sqrt (sub_nonneg.mpr hlt.le)]
    norm_num
    linarith)
  have hd := div_pos hR hk₀
  by_contra hn
  apply harc.2 0 ⟨by linarith only [hd], by linarith only [hd]⟩
  refine wave_mode ?_ ?_
  · simpa only [hc] using div_ne_zero hn (by norm_num : (2 : ℂ) ≠ 0)
  · intro j
    simp [hc, freq]

/-- Part VI, §1. Either every pair is antipodal, or the unordered pair
on even rows consists of adjacent quarter turns and odd rows carry its negative. -/
theorem grid_endpoint :
    (∀ j, verticalPhase (α / 2) (t j) + verticalPhase (α / 2) (t j + r j) = 0) ∨
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ j : ℤ,
      if Even j then
        SamePhasePair (verticalPhase (α / 2) (t j)) (verticalPhase (α / 2) (t j + r j))
          z (Complex.I * z)
      else
        SamePhasePair (verticalPhase (α / 2) (t j)) (verticalPhase (α / 2) (t j + r j))
          (-z) (-(Complex.I * z)) := by
  let A (j : ℤ) := verticalPhase (α / 2) (t j)
  let B (j : ℤ) := verticalPhase (α / 2) (t j + r j)
  obtain ⟨c, hc⟩ := hg.grid_first_sum hu hk hα hf ht
  by_cases h0 : c = 0
  · exact Or.inl fun j => by rw [hc, h0, zero_mul]
  have hsum : ∀ j, A j + B j = c * (-1 : ℂ) ^ j := hc
  have hp : A 0 + B 0 = c := by simpa using hsum 0
  have hs : SignedPhaseSums A B := by
    refine signedPhaseSums_of_signs (ε := fun j : ℤ => (-1 : ℂ) ^ j) ?_ hsum
    intro j
    rw [neg_one_zpow_eq_ite]
    split <;> simp
  obtain ⟨z, hz, _, _, hpair⟩ := phase_row_quarter_pairs
    (fun j => grid_phase_norm _ (t j)) (fun j => grid_phase_norm _ (t j + r j))
    hs (hg.grid_second_sum hu hk hα hf ht) (hp ▸ h0 : A 0 + B 0 ≠ 0)
  refine Or.inr ⟨z, hz, fun j => ?_⟩
  have hne : c ≠ -c := mt CharZero.eq_neg_self_iff.mp h0
  have h := hpair j
  rw [hsum j, hp, neg_one_zpow_eq_ite] at h
  split
  · rename_i hj
    rw [ite_eq_left hj, mul_one] at h
    exact (h.resolve_right (fun hh => hne hh.1)).2
  · rename_i hj
    rw [ite_eq_right hj, mul_neg_one] at h
    exact (h.resolve_left (fun hh => hne hh.1.symm)).2

end DiskGap

end Projected
