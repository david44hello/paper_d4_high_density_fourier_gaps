-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Definitions

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical Matrix

private theorem strain_perm (i j : Fin 4) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have h₀ : τ 0 = i := Equiv.swap_apply_left _ _
  have h₁ : i ≠ τ 1 := fun h =>
    (by decide : (0 : Fin 4) ≠ 1) (τ.injective (h₀.trans h))
  refine ⟨τ.trans (Equiv.swap (τ 1) j), ?_, ?_⟩
  · change Equiv.swap (τ 1) j (τ 0) = i
    rw [h₀, Equiv.swap_apply_of_ne_of_ne h₁ hij]
  · change Equiv.swap (τ 1) j (τ 1) = j
    rw [Equiv.swap_apply_left]

private theorem strain_sum (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → ℝ) :
    (∑ i, f i) = f (σ 0) + f (σ 1) + f (σ 2) + f (σ 3) := by
  rw [← Equiv.sum_comp σ f, Fin.sum_univ_four]

-- Averaging over one free sign removes its linear coefficient.
private theorem strain_cancel {x M : ℝ} (y : ℝ)
    (h : ∀ b : ℝ, (b = 1 ∨ b = -1) → x + b * y ≤ M) :
    x ≤ M := by
  have hp := h 1 (Or.inl rfl)
  have hn := h (-1) (Or.inr rfl)
  rw [one_mul] at hp
  rw [neg_one_mul] at hn
  linarith only [hp, hn]

/-- The algebraic strain bounds of Part I (3), including both root signs. -/
theorem root_strain (E : Matrix (Fin 4) (Fin 4) ℝ) (γ : ℝ)
    (hsymm : E.IsSymm) (htrace : E.trace = 0)
    (hdiag : ∀ i, E i i ≤ γ)
    (hsign : ∀ s : Fin 4 → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
      (∑ i, ∑ j, s i * E i j * s j) ≤ 4 * γ) :
    ∀ i j : Fin 4, i ≠ j →
      |E i i + E j j| ≤ 2 * γ ∧
      |2 * E i j| ≤ 4 * γ ∧
      ∀ a : ℝ, (a = 1 ∨ a = -1) →
        |E i i + E j j + a * 2 * E i j| ≤ 6 * γ := by
  intro i j hij
  obtain ⟨σ, hi, hj⟩ := strain_perm i j hij
  have htr : E.trace = ∑ k, E k k := rfl
  -- Trace zero identifies the negative diagonal sum with the complementary pair.
  have hd : |E i i + E j j| ≤ 2 * γ := by
    rw [htr, strain_sum σ, hi, hj] at htrace
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [htrace, hdiag (σ 2), hdiag (σ 3)]
    · rw [two_mul]
      exact add_le_add (hdiag i) (hdiag j)
  -- Fix the first two signs at 1 and a, then average over the remaining two.
  have htest (a : ℝ) (ha : a = 1 ∨ a = -1) :
      E.trace + a * (2 * E (σ 0) (σ 1)) ≤ 4 * γ := by
    let mixed (u v : Fin 4) : ℝ :=
      E (σ u) (σ v) + E (σ v) (σ u)
    refine strain_cancel (mixed 0 2 + a * mixed 1 2) ?_
    intro b hb
    refine strain_cancel (mixed 0 3 + a * mixed 1 3 + b * mixed 2 3) ?_
    intro c hc
    let s : Fin 4 → ℝ := ![1, a, b, c]
    have hs (k : Fin 4) : s k = 1 ∨ s k = -1 := by
      fin_cases k
      · exact Or.inl rfl
      · exact ha
      · exact hb
      · exact hc
    have hsq (k : Fin 4) :
        s k * E (σ k) (σ k) * s k = E (σ k) (σ k) := by
      rcases hs k with h | h <;> rw [h] <;> ring
    have hji : E (σ 1) (σ 0) = E (σ 0) (σ 1) := by
      simpa only [Matrix.transpose_apply] using
        congrFun (congrFun hsymm.eq (σ 0)) (σ 1)
    have h := hsign (fun k => s (σ.symm k)) (fun k => hs (σ.symm k))
    refine le_trans (le_of_eq ?_) h
    simp only [htr, strain_sum σ, Equiv.symm_apply_apply, hsq]
    have hs0 : s 0 = 1 := rfl
    have hs1 : s 1 = a := rfl
    have hs2 : s 2 = b := rfl
    have hs3 : s 3 = c := rfl
    simp only [mixed, hs0, hs1, hs2, hs3, hji]
    ring
  have hoff : |2 * E i j| ≤ 4 * γ := by
    simp only [htrace, zero_add, hi, hj] at htest
    refine abs_le.mpr ⟨?_, ?_⟩
    · simpa only [neg_one_mul, neg_neg] using
        neg_le_neg (htest (-1) (Or.inr rfl))
    · simpa only [one_mul] using htest 1 (Or.inl rfl)
  refine ⟨hd, hoff, ?_⟩
  intro a ha
  have ha' : |a| = 1 := by
    rcases ha with rfl | rfl <;> simp
  calc
    |E i i + E j j + a * 2 * E i j|
        ≤ |E i i + E j j| + |a * 2 * E i j| := abs_add_le _ _
    _ = |E i i + E j j| + |2 * E i j| := by
      rw [mul_assoc a, abs_mul, ha', one_mul]
    _ ≤ 2 * γ + 4 * γ := add_le_add hd hoff
    _ = 6 * γ := by ring

end BallRigidity
