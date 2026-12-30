-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Collapse
public import Projected.FiberRows
public import Projected.HighLengths

/-!
# Exchanging axes at the row endpoint
Version 1.00. Part VI, §1. A quarter turn in phase separates adjacent columns.
The parity of the old row selects two of the four column classes.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps Endpoints
open scoped InnerProductSpace

set_option autoImplicit false

namespace SwapGrid

/-- Equal phases allow an integral shift of the progression index. -/
private theorem shift_of_phase {w s x : ℝ} (hw : 0 < w)
    (h : verticalPhase w s = verticalPhase w x) :
    ∃ n : ℤ, s + (n : ℝ) / w = x := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, w * (x - s) = (n : ℝ) := by
    rw [← exp_two_pi_I_mul_real_eq_one_iff]
    calc
      _ = verticalPhase w s / verticalPhase w x := by
        unfold verticalPhase
        rw [← Complex.exp_sub]
        congr 1
        push_cast
        ring
      _ = 1 := (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr h
  exact ⟨n, by rw [← hn, mul_div_cancel_left₀ _ hw.ne']; ring⟩

/-- Match the two translates with their chosen origins, allowing either order
and a separate integral shift on each translate. -/
private theorem rebase {S : Type} {p : S → ℝ} {w t r x k : ℝ}
    (hw : 0 < w) (hb : TwinBases w p t r)
    (hp : SamePhasePair (verticalPhase w t) (verticalPhase w (t + r))
      (verticalPhase w (x + k)) (verticalPhase w x)) :
    ∃ e : ℤ × Bool ≃ S, ∀ n b,
      p (e (n, b)) = x + (if b then k else 0) + (n : ℝ) / w := by
  obtain ⟨_, _, e, he⟩ := hb
  let s (b : Bool) := t + if b then r else 0
  let y (b : Bool) := x + if b then k else 0
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm Bool,
      ∀ b, verticalPhase w (s (σ b)) = verticalPhase w (y b) := by
    rcases hp with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · refine ⟨Equiv.swap false true, fun b => ?_⟩
      cases b <;> simp [s, y, h₀, h₁]
    · refine ⟨Equiv.refl Bool, fun b => ?_⟩
      cases b <;> simp [s, y, h₀, h₁]
  choose d hd using fun b => shift_of_phase hw (hσ b)
  let l : Equiv.Perm (ℤ × Bool) :=
    { toFun := fun z => (z.1 + d z.2, σ z.2)
      invFun := fun z => (z.1 - d (σ.symm z.2), σ.symm z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  refine ⟨l.trans e, fun n b => ?_⟩
  change p (e (n + d b, σ b)) = y b + _
  rw [he, Int.cast_add, ← hd b]
  unfold s
  ring

private theorem quarter_step {w k : ℝ} (h : w * k = 1 / 4) (x : ℝ) :
    verticalPhase w (x + k) = -Complex.I * verticalPhase w x := by
  unfold verticalPhase
  rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_add]
  congr 1
  have h' := congrArg Complex.ofReal h
  push_cast at h' ⊢
  linear_combination -2 * (Real.pi : ℂ) * Complex.I * h'

/-- The negative exponential orders the four columns as I*z, z, -(I*z), -z. -/
private theorem column_phases {w k x : ℝ} {z : ℂ}
    (h : w * k = 1 / 4) (hx : verticalPhase w x = Complex.I * z) (j : ℤ) :
    let y := x + 2 * ((j % 2 : ℤ) : ℝ) * k
    verticalPhase w (y + k) = (if Even j then z else -z) ∧
    verticalPhase w y = (if Even j then Complex.I * z else -(Complex.I * z)) := by
  have h₁ := quarter_step h x
  rw [hx, neg_mul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg] at h₁
  by_cases hj : Even j
  · simp [hj, Int.even_iff.mp hj, hx, h₁]
  · have hm : j % 2 = 1 := by rw [Int.even_iff] at hj; omega
    have h₂ := quarter_step h (x + k)
    rw [h₁, neg_mul] at h₂
    have h₃ := quarter_step h (x + k + k)
    rw [h₂, neg_mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul] at h₃
    simp [hj, hm, show x + 2 * k = x + k + k by ring, h₂, h₃]

/-- The old row and its progression label determine the new column. -/
private def column (j n : ℤ) (b : Bool) : ℤ :=
  4 * n + 2 * (j % 2) + if b then 1 else 0

private def labels : Label ≃ ℤ × ℤ × Bool where
  toFun z := (2 * z.1 + z.2 / 2 % 2, z.2 / 4, decide (z.2 % 2 = 1))
  invFun z := (z.1 / 2, column z.1 z.2.1 z.2.2)
  left_inv := by
    rintro ⟨i, m⟩
    simp only [column, Prod.mk.injEq, decide_eq_true_eq]
    split <;> omega
  right_inv := by
    rintro ⟨j, n, b⟩
    cases b <;> simp [column] <;> omega

private theorem enumerate {S : Type} {p : S → ℝ} {w t r x k : ℝ} {z : ℂ} {j : ℤ}
    (hw : 0 < w) (h : w * k = 1 / 4) (hx : verticalPhase w x = Complex.I * z)
    (hb : TwinBases w p t r)
    (hp : if Even j then
        SamePhasePair (verticalPhase w t) (verticalPhase w (t + r)) z (Complex.I * z)
      else
        SamePhasePair (verticalPhase w t) (verticalPhase w (t + r)) (-z) (-(Complex.I * z))) :
    ∃ e : ℤ × Bool ≃ S, ∀ n b, p (e (n, b)) = x + (column j n b : ℝ) * k := by
  let y := x + 2 * ((j % 2 : ℤ) : ℝ) * k
  obtain ⟨h₁, h₀⟩ := column_phases h hx j
  have hp' : SamePhasePair (verticalPhase w t) (verticalPhase w (t + r))
      (verticalPhase w (y + k)) (verticalPhase w y) := by
    rw [h₁, h₀]
    split <;> simp_all only [↓reduceIte]
  obtain ⟨e, he⟩ := rebase hw hb hp'
  have hi : w⁻¹ = 4 * k := by
    rw [← one_div, div_eq_iff hw.ne']
    linarith only [h]
  refine ⟨e, fun n b => ?_⟩
  rw [he, div_eq_mul_inv, hi]
  cases b <;> simp [y, column] <;> ring

private theorem assemble {X : Config} {S : Set X.Site} {a u : Pair} {k τ x : ℝ}
    (hu : Axes a u) (hk : k = threshold) (f : S → ℤ)
    (hf : ∀ i, ⟪u 1, X.pos i.val⟫_ℝ = τ + (f i : ℝ) / k)
    (e : ∀ j, ℤ × Bool ≃ {i : S // f i = j})
    (he : ∀ j n b, ⟪u 0, X.pos (e j (n, b)).val.val⟫_ℝ = x + (column j n b : ℝ) * k) :
    Nonempty (FiberRows X S a (1/2) (1/2)) := by
  let v : Pair := u ∘ Equiv.swap 0 1
  have hv : Axes a v :=
    ⟨hu.1.comp _ (Equiv.swap (0 : Fin 2) 1).injective, fun i => hu.2 _⟩
  have hk₀ : 0 < k := hk.symm ▸ (zero_lt_one.trans_le one_le_threshold)
  have hk₂ : 9/5 < k ^ 2 ∧ k ^ 2 < 2 := by
    rw [hk, threshold_sq]
    exact maximumD_bounds
  let L := (Equiv.sigmaEquivProdOfEquiv fun j => (e j).symm).symm.trans
    (Equiv.sigmaFiberEquiv f)
  let s (m : ℤ) := τ + ((m / 2 % 2 : ℤ) : ℝ) / k
  refine ⟨⟨v, k / 2, 1 / k, s, x, labels.trans L, hv, half_pos hk₀, by positivity,
    by field_simp, ?_, ?_, ?_, ?_⟩⟩
  · rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    linarith only [hk₂.2]
  · rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
    linarith only [hk₂.1]
  · intro i m
    have hrow (j n : ℤ) (b : Bool) : f (L (j, n, b)) = j := (e j (n, b)).property
    rw [show v 0 = u 1 by simp [v], hf]
    change τ + (f (L (2 * i + m / 2 % 2, m / 4, decide (m % 2 = 1))) : ℝ) / k = _
    rw [hrow, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    unfold s
    ring
  · intro i m
    have hcol : column (2 * i + m / 2 % 2) (m / 4) (decide (m % 2 = 1)) = m :=
      congrArg Prod.snd (labels.left_inv (i, m))
    rw [show v 1 = u 0 by simp [v]]
    change ⟪u 0, X.pos (e (2 * i + m / 2 % 2) (m / 4, decide (m % 2 = 1))).val.val⟫_ℝ = _
    rw [he, hcol, one_div, div_eq_mul_inv, inv_inv]

end SwapGrid

/-- Part VI, §1. An alternating unordered pair of quarter-turn phases gives a
row grid with axes exchanged, indexing density 1/k and within-row density k/2. -/
theorem rows_of_alternating_twins {X : Config} {S : Set X.Site} {a u : Pair} {k α τ : ℝ}
    (hu : Axes a u) (hk : k = threshold) (hα : α = (1/2) / k) (f : S → ℤ)
    (hf : ∀ i, ⟪u 1, X.pos i.val⟫_ℝ = τ + (f i : ℝ) / k)
    (t r : ℤ → ℝ)
    (hb : ∀ j, TwinBases (α / 2) (fun i : {i : S // f i = j} =>
      ⟪u 0, X.pos i.val.val⟫_ℝ) (t j) (r j))
    (hp : ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ j : ℤ,
      if Even j then
        SamePhasePair (verticalPhase (α / 2) (t j)) (verticalPhase (α / 2) (t j + r j))
          z (Complex.I * z)
      else
        SamePhasePair (verticalPhase (α / 2) (t j)) (verticalPhase (α / 2) (t j + r j))
          (-z) (-(Complex.I * z))) :
    Nonempty (FiberRows X S a (1/2) (1/2)) := by
  obtain ⟨z, _, hp⟩ := hp
  have hk₀ : 0 < k := hk.symm ▸ (zero_lt_one.trans_le one_le_threshold)
  have hw : 0 < α / 2 := by rw [hα]; positivity
  have h : α / 2 * k = 1 / 4 := by rw [hα]; field_simp; ring
  obtain ⟨x, hx⟩ : ∃ x, verticalPhase (α / 2) x = Complex.I * z := by
    have h₀ := hp 0
    rw [ite_eq_left (show Even (0 : ℤ) by decide)] at h₀
    rcases h₀ with ⟨_, h₀⟩ | ⟨h₀, _⟩
    · exact ⟨t 0 + r 0, h₀⟩
    · exact ⟨t 0, h₀⟩
  choose e he using fun j => SwapGrid.enumerate hw h hx (hb j) (hp j)
  exact SwapGrid.assemble hu hk f hf e he

end Projected
