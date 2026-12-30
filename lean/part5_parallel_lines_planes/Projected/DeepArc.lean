-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Spectrum
public import Projected.Cardinal
public import Projected.Endpoints

/-!
# The first harmonic at a unique deep hole
Version 1.00. A wave on a coordinate line lifts to the complement of the
open gap. Uniqueness modulo integers and reflection force its square to
be the trivial character.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line

set_option autoImplicit false

variable {A : Triple → ℂ} {a b c : E4} {R : ℝ}

private theorem isOpen_near₃ (a b c : E4) (R : ℝ) :
    IsOpen {p : ℝ × ℝ × ℝ | Near₃ a b c R p.1 p.2.1 p.2.2} := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨i, j, k, h⟩
  refine ⟨{q : ℝ × ℝ × ℝ |
      ‖(q.1 - i) • a + (q.2.1 - j) • b + (q.2.2 - k) • c‖ ^ 2 < R},
    fun _ hq => ⟨i, j, k, hq⟩, ?_, h⟩
  exact isOpen_lt (by fun_prop) continuous_const

/-- Each wave on a first-axis row is the first coordinate of a point outside the gap. -/
theorem BoxGap₃.wave_lift_first (h : BoxGap₃ A a b c R) (m n : ℤ) (s : ℝ)
    (hw : Wave (fun i => A (i, m, n)) s) :
    ∃ t u : ℝ, ¬ Near₃ a b c R s t u := by
  by_contra! hall
  obtain ⟨g, hgc, _, hg⟩ := cardinal m
  obtain ⟨k, hkc, _, hk⟩ := cardinal n
  have hsub : ({s} : Set ℝ) ×ˢ (tsupport g ×ˢ tsupport k) ⊆
      {p : ℝ × ℝ × ℝ | Near₃ a b c R p.1 p.2.1 p.2.2} := by
    rintro ⟨x, t, u⟩ ⟨hx, _⟩
    change x = s at hx
    subst x
    exact hall t u
  obtain ⟨U, V, hU, _, hsU, hV, hUV⟩ := generalized_tube_lemma isCompact_singleton
    (hgc.isCompact.prod hkc.isCompact) (isOpen_near₃ a b c R) hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU s (hsU (Set.mem_singleton s))
  rw [Real.ball_eq_Ioo] at hball
  obtain ⟨f, hfc, hf, hn⟩ := hw ε hε
  apply hn
  have hbox := h f g k hfc hgc hkc fun x hx t ht u hu =>
    @hUV (x, t, u) ⟨hball (hf hx), hV ⟨ht, hu⟩⟩
  refine hbox.prod_fiberwise fun i => ?_
  let F (z : ℤ × ℤ) := A (i, z) * (atInt f i * atInt g z.1 * atInt k z.2)
  have hzero (z : ℤ × ℤ) (hz : z ≠ (m, n)) : F z = 0 := by
    by_cases hm : z.1 = m
    · have hn' : z.2 ≠ n := fun he => hz (Prod.ext hm he)
      simp only [F, atInt, hk, ite_eq_right hn', mul_zero]
    · simp only [F, atInt, hg, ite_eq_right hm, mul_zero, zero_mul]
  simpa only [F, atInt, hg, hk, ite_true, mul_one] using hasSum_single (m, n) hzero

private theorem Near₃.deep_neg {s t u : ℝ} (h : Near₃ a b c R s t u) :
    Near₃ a b c R (-s) (-t) (-u) := by
  obtain ⟨i, j, k, h⟩ := h
  refine ⟨-i, -j, -k, ?_⟩
  have he (x y : ℝ) : -x - -y = -(x - y) := by abel
  simpa only [Int.cast_neg, he, neg_smul, ← neg_add, norm_neg] using h

private theorem Near₃.deep_cycle {s t u : ℝ} (h : Near₃ a b c R s t u) :
    Near₃ b c a R t u s := by
  obtain ⟨i, j, k, h⟩ := h
  exact ⟨j, k, i, by rwa [add_comm _ ((s - i) • a), ← add_assoc]⟩

private theorem BoxGap₃.deep_cycle (h : BoxGap₃ A a b c R) :
    BoxGap₃ (fun z => A (z.2.2, z.1, z.2.1)) b c a R := by
  intro g k f hg hk hf hnear
  have hs := h f g k hf hg hk fun s hs t ht u hu =>
    (hnear t ht u hu s hs).deep_cycle.deep_cycle
  let e : Triple ≃ Triple :=
    ⟨fun z => (z.2.2, z.1, z.2.1), fun z => (z.2.1, z.2.2, z.1),
      fun _ => rfl, fun _ => rfl⟩
  refine (e.hasSum_iff.mpr hs).congr_fun ?_
  rintro ⟨j, l, i⟩
  change A (i, j, l) * (atInt g j * atInt k l * atInt f i) =
    A (i, j, l) * (atInt f i * atInt g j * atInt k l)
  rw [mul_assoc (atInt f i), mul_comm (atInt f i)]

/-- Lift a wave on a second-axis row by cycling the coordinates. -/
theorem BoxGap₃.wave_lift_second (h : BoxGap₃ A a b c R) (m n : ℤ) (t : ℝ)
    (hw : Wave (fun j => A (m, j, n)) t) :
    ∃ s u : ℝ, ¬ Near₃ a b c R s t u := by
  obtain ⟨u, s, hp⟩ := h.deep_cycle.wave_lift_first n m t hw
  exact ⟨s, u, fun p => hp p.deep_cycle⟩

/-- Lift a wave on a third-axis row by cycling the coordinates twice. -/
theorem BoxGap₃.wave_lift_third (h : BoxGap₃ A a b c R) (m n : ℤ) (u : ℝ)
    (hw : Wave (fun k => A (m, n, k)) u) :
    ∃ s t : ℝ, ¬ Near₃ a b c R s t u := by
  obtain ⟨s, t, hp⟩ := h.deep_cycle.deep_cycle.wave_lift_first m n u hw
  exact ⟨s, t, fun p => hp p.deep_cycle.deep_cycle⟩

private theorem deep_freq_sq {s : ℝ} {l : ℤ} (hl : s - -s = (l : ℝ)) (i : ℤ) :
    freq s (i : ℂ) ^ 2 = 1 := by
  rw [sub_neg_eq_add] at hl
  rw [pow_two, ← freq_add, hl, freq]
  convert Complex.exp_int_mul_two_pi_mul_I (l * i) using 2
  push_cast
  ring

-- Only uniqueness in the varying coordinate is needed on each row.
private theorem BoxGap₃.deep_first_sq (h : BoxGap₃ A a b c R) (hb : ∀ z, ‖A z‖ ≤ 2)
    (hu : ∀ s t u s' t' u', ¬ Near₃ a b c R s t u → ¬ Near₃ a b c R s' t' u' →
      ∃ i : ℤ, s - s' = i) (m n i j : ℤ) :
    A (i, m, n) ^ 2 = A (j, m, n) ^ 2 := by
  let B : SeqC := fun l => A (l, m, n)
  change B i ^ 2 = B j ^ 2
  by_cases hw : ∃ s, Wave B s
  · obtain ⟨s, hs⟩ := hw
    obtain ⟨t, u, hstu⟩ := h.wave_lift_first m n s hs
    obtain ⟨l, hl⟩ := hu s t u (-s) (-t) (-u) hstu
      (fun hneg => hstu (by simpa only [neg_neg] using hneg.deep_neg))
    have hmode := single_wave_bounded B s ⟨2, fun r => hb (r, m, n)⟩ (by
      intro x hx
      obtain ⟨y, z, hxyz⟩ := h.wave_lift_first m n x hx
      exact hu x y z s t u hxyz hstu)
    rw [hmode i, hmode j, mul_pow, mul_pow, deep_freq_sq hl, deep_freq_sq hl]
  · push Not at hw
    rw [absent_zero hw i, absent_zero hw j]

/-- Part V, §4. If the complement of the gap has at most one class modulo
integer translations, any two coefficients agree up to sign. -/
theorem BoxGap₃.signed_of_unique (h : BoxGap₃ A a b c R) (hb : ∀ z, ‖A z‖ ≤ 2)
    (huniq : ∀ s t u s' t' u', ¬ Near₃ a b c R s t u → ¬ Near₃ a b c R s' t' u' →
      (∃ i : ℤ, s - s' = i) ∧ (∃ j : ℤ, t - t' = j) ∧ (∃ k : ℤ, u - u' = k)) :
    ∀ x y, A x = A y ∨ A x = -A y := by
  rintro ⟨i, j, k⟩ ⟨l, m, n⟩
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  calc
    A (i, j, k) ^ 2 = A (l, j, k) ^ 2 :=
      h.deep_first_sq hb (fun s t u s' t' u' hp hq => (huniq s t u s' t' u' hp hq).1) j k i l
    _ = A (l, m, k) ^ 2 :=
      h.deep_cycle.deep_first_sq (fun _ => hb _) (fun t u s t' u' s' hp hq =>
        (huniq s t u s' t' u' (fun p => hp p.deep_cycle) (fun q => hq q.deep_cycle)).2.1)
        k l j m
    _ = A (l, m, n) ^ 2 :=
      h.deep_cycle.deep_cycle.deep_first_sq (fun _ => hb _) (fun u s t u' s' t' hp hq =>
        (huniq s t u s' t' u' (fun p => hp p.deep_cycle.deep_cycle)
          (fun q => hq q.deep_cycle.deep_cycle)).2.2) l m k n

/-- Apply the first-harmonic conclusion to a sum of two phases at every site. -/
theorem BoxGap₃.signedPhaseSums (h : BoxGap₃ A a b c R) (hb : ∀ z, ‖A z‖ ≤ 2)
    (huniq : ∀ s t u s' t' u', ¬ Near₃ a b c R s t u → ¬ Near₃ a b c R s' t' u' →
      (∃ i : ℤ, s - s' = i) ∧ (∃ j : ℤ, t - t' = j) ∧ (∃ k : ℤ, u - u' = k))
    {a' b' : Triple → ℂ} (hs : ∀ z, A z = a' z + b' z) :
    Endpoints.SignedPhaseSums a' b' := by
  intro x y
  rw [← hs x, ← hs y]
  exact h.signed_of_unique hb huniq x y


end Projected
