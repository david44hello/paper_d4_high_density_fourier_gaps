-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.FiberRows
public import FourierGaps.Slices
import all FourierGaps.HeightCount

/-!
# Occurrences modulo a short period
Version 1.00. A half-open strip selects one site from each orbit of the
period permutation. Distinct occurrences may have the same height.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps
open scoped InnerProductSpace

set_option autoImplicit false

private theorem orbit_shift {B : Type} (σ : Equiv.Perm B) (x : B → ℝ) (d : ℝ)
    (hx : ∀ i, x (σ i) = x i + d) (i : B) (n : ℤ) :
    x ((σ ^ n) i) = x i + (n : ℝ) * d := by
  induction n using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hx, Int.cast_add, Int.cast_one]
    ring
  | pred n ih =>
    have hinv : x (σ⁻¹ i) = x i - d := by
      apply eq_sub_iff_add_eq.mpr
      rw [← hx, Equiv.Perm.inv_def, σ.apply_symm_apply]
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hinv, Int.cast_sub, Int.cast_one]
    ring

/-- An integer coordinate increasing by one distinguishes the translates
and provides the return time to the zero strip. -/
private theorem strip_bijective {B : Type} (σ : Equiv.Perm B) (m : B → ℤ)
    (hm : ∀ (i : B) (n : ℤ), m ((σ ^ n) i) = m i + n) :
    Function.Bijective (fun p : {i // m i = 0} × ℤ => (σ ^ p.2) p.1.val) := by
  constructor
  · rintro ⟨i, n⟩ ⟨j, k⟩ h
    change (σ ^ n) i.val = (σ ^ k) j.val at h
    have hnk := congrArg m h
    rw [hm, hm, i.property, j.property, zero_add, zero_add] at hnk
    subst k
    exact Prod.ext (Subtype.ext ((σ ^ n).injective h)) rfl
  · intro i
    have hz : m ((σ ^ (-m i)) i) = 0 := by rw [hm, add_neg_cancel]
    refine ⟨(⟨_, hz⟩, m i), ?_⟩
    change (σ ^ m i) ((σ ^ (-m i)) i) = i
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]

variable {X : Config} {S : Set X.Site} {a u : Pair}

/-- Two representatives in a unit height window are at most six apart,
so a single ambient ball counts the entire window, with multiplicities. -/
private theorem strip_height_tb (hf : Flat X S a) (ha : LinearIndependent ℝ a)
    (ht : X.TranslationBounded) (hu : Axes a u) {I : Type} (r : I → S)
    (hr : Function.Injective r)
    (hb : ∀ i, ⟪u 0, X.pos (r i).val⟫_ℝ ∈ Set.Ico (0 : ℝ) 4) :
    LineTB (fun i => ⟪u 1, X.pos (r i).val⟫_ℝ) := by
  classical
  obtain ⟨N, hN⟩ := height_ball_sites ht 6
  refine ⟨N, fun x => ?_⟩
  by_cases hx : ∃ j, |⟪u 1, X.pos (r j).val⟫_ℝ - x| ≤ 1
  · obtain ⟨j, hj⟩ := hx
    obtain ⟨s, hs, hmem⟩ := hN (X.pos (r j).val)
    let f : I → X.Site := fun i => (r i).val
    have hinj : Function.Injective f := Subtype.val_injective.comp hr
    refine ⟨s.preimage f hinj.injOn, ?_, fun i hi => ?_⟩
    · rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hs
    · apply Finset.mem_preimage.mpr
      apply hmem
      rw [hu.eq_sum_hcoords ha (hf (r i) (r j)), Fin.sum_univ_two]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, hu.1.norm_eq_one, mul_one, hcoords,
        inner_sub_right]
      have h₀ : |⟪u 0, X.pos (r i).val⟫_ℝ - ⟪u 0, X.pos (r j).val⟫_ℝ| ≤ 4 := by
        obtain ⟨hi₀, hi₁⟩ := hb i
        obtain ⟨hj₀, hj₁⟩ := hb j
        rw [abs_le]
        constructor <;> linarith
      have h₁ : |⟪u 1, X.pos (r i).val⟫_ℝ - ⟪u 1, X.pos (r j).val⟫_ℝ| ≤ 2 := by
        rw [abs_le] at hi hj ⊢
        constructor <;> linarith
      linarith
  · exact ⟨∅, Nat.zero_le _, fun i hi => (hx ⟨i, hi⟩).elim⟩

/-- Orient the first axis along the period and label each orbit by its
unique occurrence in the fundamental strip. The height list is translation bounded. -/
theorem ShortPeriod.orbits (hp : ShortPeriod X S a 4) (hf : Flat X S a)
    (ha : LinearIndependent ℝ a) (ht : X.TranslationBounded) :
    ∃ u : Pair, Axes a u ∧ ∃ α : ℝ, 1 / 4 ≤ α ∧
      ∃ (I : Type) (t h : I → ℝ) (e : I × ℤ ≃ S), LineTB h ∧
        (∀ i n, ⟪u 0, X.pos (e (i, n)).val⟫_ℝ = t i + (n : ℝ) / α) ∧
        (∀ i n, ⟪u 1, X.pos (e (i, n)).val⟫_ℝ = h i) ∧
        ∀ i, 0 ≤ t i ∧ t i < 1 / α := by
  obtain ⟨v, hv, hn, hd, σ, hσ⟩ := hp
  have hpos := norm_pos_iff.mpr hn
  have hw : horizontal a (‖v‖⁻¹ • v) := fun k => by
    rw [real_inner_smul_right, hv k, mul_zero]
  obtain ⟨u, hu, hu₀⟩ := axes_first ha hw (norm_smul_inv_norm (𝕜 := ℝ) hn)
  have hvu : v = ‖v‖ • u 0 := by rw [hu₀, smul_inv_smul₀ hpos.ne']
  let x (i : S) := ⟪u 0, X.pos i.val⟫_ℝ
  let y (i : S) := ⟪u 1, X.pos i.val⟫_ℝ
  have hx (i : S) : x (σ i) = x i + ‖v‖ := by
    unfold x
    rw [hσ, inner_add_right]
    conv_lhs => rw [hvu]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu.1.norm_eq_one, one_pow, mul_one]
  have hy (i : S) : y (σ i) = y i + 0 := by
    unfold y
    rw [hσ, inner_add_right, hvu, real_inner_smul_right,
      hu.1.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0), mul_zero]
  let m (i : S) := ⌊x i / ‖v‖⌋
  have hm (i : S) (n : ℤ) : m ((σ ^ n) i) = m i + n := by
    unfold m
    rw [orbit_shift σ x _ hx, add_div, mul_div_cancel_right₀ _ hpos.ne', Int.floor_add_intCast]
  let I := {i : S // m i = 0}
  let e : I × ℤ ≃ S := Equiv.ofBijective _ (strip_bijective σ m hm)
  have hb (i : I) : 0 ≤ x i.val ∧ x i.val < ‖v‖ := by
    obtain ⟨hl, hr⟩ := Int.floor_eq_zero_iff.mp (show ⌊x i.val / ‖v‖⌋ = 0 from i.property)
    rw [le_div_iff₀ hpos, zero_mul] at hl
    rw [div_lt_iff₀ hpos, one_mul] at hr
    exact ⟨hl, hr⟩
  refine ⟨u, hu, ‖v‖⁻¹, ?_, I, fun i => x i.val, fun i => y i.val, e, ?_, ?_, ?_, ?_⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le hpos hd
  · exact strip_height_tb hf ha ht hu (fun i : I => i.val) Subtype.val_injective
      fun i => ⟨(hb i).1, (hb i).2.trans_le hd⟩
  · intro i n
    rw [div_inv_eq_mul]
    exact orbit_shift σ x _ hx i.val n
  · intro i n
    exact (orbit_shift σ y _ hy i.val n).trans (by rw [mul_zero, add_zero])
  · intro i
    rw [div_inv_eq_mul, one_mul]
    exact hb i

end Projected
