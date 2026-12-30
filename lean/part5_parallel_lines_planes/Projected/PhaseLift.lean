-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Harmonics
public import Projected.Comparison

/-!
# Turning the first harmonic into a lattice
Version 1.00. The integer ambiguity of each shift just reindexes that line.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line
open scoped InnerProductSpace Matrix

variable {X : Config} {b : Frame} {v p : E4} {q : ℝ}

theorem character_phase {s : (Fin 3 → ℤ) → ℝ}
    (hc : Character₃ (fun z => harmonic q 1 (s (labels z)))) :
    ∃ c : Fin 3 → ℝ, ∀ m : Fin 3 → ℤ, ∃ j : ℤ,
      q * (s m - s 0) = (j : ℝ) + ∑ i, c i * (m i : ℝ) := by
  obtain ⟨r,u,t,h⟩ := hc
  refine ⟨![-r,-u,-t], fun m => ?_⟩
  have he := h (labels.symm m)
  have h0 : labels (0,0,0) = 0 := by funext i; fin_cases i <;> rfl
  simp only [Equiv.apply_symm_apply, h0] at he
  have hz : ∃ k : ℤ, -s m * q - (-s 0 * q + r * (m 0 : ℝ) + u * (m 1 : ℝ) +
      t * (m 2 : ℝ)) = (k : ℝ) := by
    rw [← exp_two_pi_I_mul_real_eq_one_iff, Complex.ofReal_sub, mul_sub,
      Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    have hh (a : ℝ) : Complex.exp (2 * Real.pi * Complex.I * ((-a*q : ℝ) : ℂ)) =
        harmonic q 1 a := by
      unfold harmonic
      congr 1
      push_cast
      ring
    rw [hh, he]
    change harmonic q 1 (s 0) * freq r (m 0 : ℂ) * freq u (m 1 : ℂ) * freq t (m 2 : ℂ) = _
    unfold harmonic freq
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  obtain ⟨k,hk⟩ := hz
  refine ⟨-k, ?_⟩
  rw [Int.cast_neg, ← hk]
  simp [Fin.sum_univ_three]
  ring

theorem AffineLines.single (A : AffineLines X) : Single X :=
  ⟨A.injective,A.basis,A.t,A.basis_volume.1,A.basis_volume.2.le,A.range_eq_dual⟩

theorem combs_single (hn : NormalFrame v b) (hq : 0 < q) (hd : q * covol b = 1 / 2)
    (hf : ∀ i j, ∃ n : ℤ, ⟪b j, X.pos i - p⟫_ℝ = (n:ℝ))
    (s : (Fin 3 → ℤ) → ℝ)
    (hcomb : ∀ m, ∃ e : ℤ ≃ lineSites X b p m, ∀ j,
      ⟪v, X.pos (e j).val - p⟫_ℝ = s m + (j : ℝ) / q)
    (hc : Character₃ (fun z => harmonic q 1 (s (labels z)))) : Single X := by
  choose f he using hf
  obtain ⟨c,hphase⟩ := character_phase hc
  suffices h : ∀ m, ∃ e : ℤ ≃ {x // f x = m}, ∀ k,
      ⟪v, X.pos (e k).val - p⟫_ℝ = s m + (k:ℝ)/q from
    (AffineLines.of_combs hn hq hd f he s h c hphase).single
  intro m
  obtain ⟨e,h⟩ := hcomb m
  let eq : lineSites X b p m ≃ {x // f x = m} := Equiv.subtypeEquivRight fun i => by
    change (∀ j, ⟪b j, X.pos i - p⟫_ℝ = (m j:ℝ)) ↔ _
    constructor
    · intro hh
      exact funext fun j => Int.cast_injective (α := ℝ) ((he i j).symm.trans (hh j))
    · intro hh
      rw [← hh]
      exact he i
  exact ⟨e.trans eq, h⟩

def PhaseCriterion (b : Frame) (q : ℝ) : Prop :=
  ∀ A : Triple → ℂ, (∀ z, ‖A z‖ = 1) →
    BoxGap₃ A (b 0) (b 1) (b 2) (1-q^2) →
    BoxGap₃ (fun z => A z ^ 2) (b 0) (b 1) (b 2) (1-(2*q)^2) → Character₃ A

theorem single_of_combs (hg : X.UnitGap) (hn : NormalFrame v b)
    (hf : ∀ i j, ∃ n : ℤ, ⟪b j, X.pos i - p⟫_ℝ = (n:ℝ))
    (hq : 0 < q) (hd : q * covol b = 1 / 2)
    (hc : ∀ m, Comb q (fun i : lineSites X b p m => ⟪v, X.pos i.val - p⟫_ℝ))
    (hp : PhaseCriterion b q) : Single X := by
  choose s e he using hc
  have hcomb : ∀ m, ∃ d : ℤ ≃ lineSites X b p m, ∀ j,
      ⟪v, X.pos (d j).val - p⟫_ℝ = s m + (j:ℝ)/q := fun m => ⟨e m, he m⟩
  apply combs_single hn hq hd hf s hcomb
  apply hp _ (fun _ => harmonic_unit _ _ _)
  · simpa using comb_boxGap hg hn hf hq (k := 1) (by decide) s hcomb
  · have hh (x : ℝ) : harmonic q 1 x ^ 2 = harmonic q 2 x := by
      unfold harmonic
      rw [sq, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simpa only [hh, Int.cast_ofNat] using comb_boxGap hg hn hf hq (k := 2) (by decide) s hcomb

end Projected
