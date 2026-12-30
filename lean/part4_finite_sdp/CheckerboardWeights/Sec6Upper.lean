-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CheckerboardWeights.Core
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Sections 6.2–6.4: Pair-Class Test, Quaternion 1D Circle Rotation, and Upper Bound on L(r) - W(r)

Proves:
For sufficiently small `r > 0`, `symWorstL r - worstCost r ≤ C * r^6 * distOdd (1 / r)`
using the pair-class test `D₀`, the 1D circle of quaternion skew-orthogonal rotations
`R(θ) = √(1 - δ) I + √δ (cos θ • I_q + sin θ • J_q)`, bounded-`x` estimate `(B)`,
rotation gain `(C)–(D)`, and odd-shift reduction `(E)`.
-/

@[expose] public section
noncomputable section

namespace CheckerboardWeights

open Real MeasureTheory Filter
open scoped InnerProductSpace Matrix Topology ENNReal Classical BigOperators

/-! ## 1. Elementary Trigonometry & `rem(t) = cos t - 1 + t² / 2` -/

private def cosRem (t : ℝ) : ℝ := Real.cos t - 1 + t ^ 2 / 2

private lemma hasDerivAt_cosRem (t : ℝ) : HasDerivAt cosRem (-Real.sin t + t) t := by
  unfold cosRem
  have h1 : HasDerivAt (fun x => Real.cos x - 1) (-Real.sin t) t :=
    (Real.hasDerivAt_cos t).sub_const 1
  have h2 : HasDerivAt (fun x => x ^ 2 / 2) t t := by
    have := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    convert this using 1; ring
  exact h1.add h2

private lemma hasDerivAt_cosRem' (t : ℝ) :
    HasDerivAt (fun x => -Real.sin x + x) (1 - Real.cos t) t := by
  have h1 : HasDerivAt (fun x => -Real.sin x) (-Real.cos t) t := (Real.hasDerivAt_sin t).neg
  have h2 : HasDerivAt (fun x => -Real.sin x + x) (-Real.cos t + 1) t := h1.add (hasDerivAt_id t)
  exact h2.congr_deriv (by ring)

private lemma one_sub_cos_le_half_sq' (t : ℝ) : 1 - Real.cos t ≤ t ^ 2 / 2 := by
  have h1 : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul' (t / 2)
    have hst : Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at h; linarith
  rw [h1]
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (t / 2)), sq_abs (t / 2),
      abs_nonneg (Real.sin (t / 2)), abs_nonneg (t / 2)]
  nlinarith

private lemma cosRem_nonneg (t : ℝ) : 0 ≤ cosRem t := by
  unfold cosRem; linarith [one_sub_cos_le_half_sq' t]

private lemma abs_cosRem_deriv_le (t : ℝ) : |-Real.sin t + t| ≤ |t| ^ 3 / 6 := by
  have hpos : ∀ s : ℝ, 0 ≤ s → 0 ≤ s - Real.sin s ∧ s - Real.sin s ≤ s ^ 3 / 6 := by
    intro s hs
    have h1 : 0 ≤ s - Real.sin s := by
      have hmono : MonotoneOn (fun x => x - Real.sin x) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (continuous_id.sub Real.continuous_sin).continuousOn
          (fun x _ => ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).differentiableAt.differentiableWithinAt)
          (fun x _ => by
            have hd : HasDerivAt (fun y => y - Real.sin y) (1 - Real.cos x) x :=
              (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
            rw [hd.deriv]
            linarith [Real.cos_le_one x])
      have := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hs hs
      simpa using this
    have h2 : s - Real.sin s ≤ s ^ 3 / 6 := by
      have hmono : MonotoneOn (fun x => x ^ 3 / 6 - (x - Real.sin x)) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (by fun_prop)
          (fun x _ => ((((hasDerivAt_pow 3 x).div_const 6).sub
            ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)))).differentiableAt.differentiableWithinAt)
          (fun x _ => by
            have h : HasDerivAt (fun y => y ^ 3 / 6 - (y - Real.sin y))
                ((3 : ℕ) * x ^ (3 - 1) / 6 - (1 - Real.cos x)) x :=
              ((hasDerivAt_pow 3 x).div_const (6 : ℝ)).sub
                ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x))
            have hd : HasDerivAt (fun y => y ^ 3 / 6 - (y - Real.sin y))
                (x ^ 2 / 2 - (1 - Real.cos x)) x := h.congr_deriv (by push_cast; ring)
            rw [hd.deriv]
            linarith [one_sub_cos_le_half_sq' x])
      have := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hs hs
      simp at this; linarith
    exact ⟨h1, h2⟩
  rcases le_total 0 t with ht | ht
  · have ⟨h1, h2⟩ := hpos t ht
    rw [abs_of_nonneg ht, show -Real.sin t + t = t - Real.sin t by ring, abs_of_nonneg h1]
    exact h2
  · have ⟨h1, h2⟩ := hpos (-t) (by linarith)
    rw [Real.sin_neg] at h1 h2
    have hrew : -Real.sin t + t = -((-t) - (-Real.sin t)) := by ring
    rw [hrew, abs_neg, abs_of_nonneg h1, abs_of_nonpos ht]
    exact h2

private lemma cosRem_le_quartic (t : ℝ) : cosRem t ≤ t ^ 4 / 24 := by
  have hpos : ∀ s : ℝ, 0 ≤ s → cosRem s ≤ s ^ 4 / 24 := by
    intro s hs
    have hmono : MonotoneOn (fun x => x ^ 4 / 24 - cosRem x) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by unfold cosRem; fun_prop)
        (fun x _ => (((hasDerivAt_pow 4 x).div_const 24).sub (hasDerivAt_cosRem x)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have h : HasDerivAt (fun y => y ^ 4 / 24 - cosRem y)
              ((4 : ℕ) * x ^ (4 - 1) / 24 - (-Real.sin x + x)) x :=
            ((hasDerivAt_pow 4 x).div_const (24 : ℝ)).sub (hasDerivAt_cosRem x)
          have hd : HasDerivAt (fun y => y ^ 4 / 24 - cosRem y) (x ^ 3 / 6 - (-Real.sin x + x)) x :=
            h.congr_deriv (by push_cast; ring)
          rw [hd.deriv]
          have h3 := abs_cosRem_deriv_le x
          have hx0 : 0 ≤ x := interior_subset hx
          rw [abs_of_nonneg hx0] at h3
          linarith [(abs_le.mp h3).2])
    have := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hs hs
    have h0 : cosRem 0 = 0 := by simp [cosRem]
    simp only [zero_pow (by norm_num : 4 ≠ 0), zero_div, h0, sub_zero] at this
    linarith
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · have h := hpos (-t) (by linarith)
    have hev : cosRem (-t) = cosRem t := by unfold cosRem; rw [Real.cos_neg]; ring
    rw [hev] at h
    convert h using 1; ring

private lemma cosRem_taylor_bound (a b : ℝ) :
    |cosRem b - cosRem a - (-Real.sin a + a) * (b - a)| ≤
      (max |a| |b|) ^ 2 / 4 * (b - a) ^ 2 := by
  set M : ℝ := max |a| |b|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  let g (t : ℝ) : ℝ := cosRem t - cosRem a - (-Real.sin a + a) * (t - a)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ((-Real.sin t + t) - (-Real.sin a + a)) t := fun t => by
    have h1 : HasDerivAt (fun x => cosRem x - cosRem a) (-Real.sin t + t) t :=
      (hasDerivAt_cosRem t).sub_const (cosRem a)
    have h2 : HasDerivAt (fun x => (-Real.sin a + a) * (x - a)) ((-Real.sin a + a) * 1) t :=
      ((hasDerivAt_id t).sub_const a).const_mul (-Real.sin a + a)
    exact (h1.sub h2).congr_deriv (by ring)
  have hbound : ∀ t : ℝ, |t| ≤ M →
      |(-Real.sin t + t) - (-Real.sin a + a)| ≤ M ^ 2 / 2 * |t - a| := by
    intro t ht
    by_cases hta : t = a
    · subst hta; simp
    · have hmv : ∃ c ∈ Set.Ioo (min a t) (max a t),
          1 - Real.cos c = ((-Real.sin t + t) - (-Real.sin a + a)) / (t - a) := by
        rcases lt_or_gt_of_ne hta with hlt | hgt
        · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun x => -Real.sin x + x)
            (fun x => 1 - Real.cos x) hlt
            (by fun_prop) (fun x _ => hasDerivAt_cosRem' x)
          refine ⟨c, by rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact hc, ?_⟩
          have : ((-Real.sin a + a) - (-Real.sin t + t)) / (a - t) =
              ((-Real.sin t + t) - (-Real.sin a + a)) / (t - a) := by
            have hne : a - t ≠ 0 := sub_ne_zero.mpr (Ne.symm hta)
            have hne' : t - a ≠ 0 := sub_ne_zero.mpr hta
            field_simp; ring
          linarith
        · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun x => -Real.sin x + x)
            (fun x => 1 - Real.cos x) hgt
            (by fun_prop) (fun x _ => hasDerivAt_cosRem' x)
          refine ⟨c, by rw [min_eq_left hgt.le, max_eq_right hgt.le]; exact hc, hce⟩
      obtain ⟨c, hc, hce⟩ := hmv
      have hc_le : |c| ≤ M := by
        rw [abs_le]
        have haM := abs_le.mp (le_max_left |a| |b|)
        have htM := abs_le.mp ht
        exact ⟨le_trans (le_min haM.1 htM.1) hc.1.le, le_trans hc.2.le (max_le haM.2 htM.2)⟩
      have h1mc : |1 - Real.cos c| ≤ M ^ 2 / 2 := by
        rw [abs_of_nonneg (by linarith [Real.cos_le_one c])]
        have hc2 : c ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs c, abs_nonneg c]
        linarith [one_sub_cos_le_half_sq' c]
      have hdiv : |(-Real.sin t + t) - (-Real.sin a + a)| = |1 - Real.cos c| * |t - a| := by
        rw [hce, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hta))]
      rw [hdiv]
      exact mul_le_mul_of_nonneg_right h1mc (abs_nonneg _)
  -- Integrate `g'` from `a` to `b` (or use `MonotoneOn` on `g(t) ± M²/4 * (t - a)²`)
  have hpos : ∀ s : ℝ, a ≤ s → s ≤ max a b → |g s| ≤ M ^ 2 / 4 * (s - a) ^ 2 := by
    intro s has hsmax
    have hq_d : ∀ t : ℝ, HasDerivAt (fun y => M ^ 2 / 4 * (y - a) ^ 2) (M ^ 2 / 2 * (t - a)) t :=
      fun t => (((hasDerivAt_id t).sub_const a).pow 2 |>.const_mul (M ^ 2 / 4)).congr_deriv (by
        simp only [id_eq]; ring)
    have hupper : g s ≤ M ^ 2 / 4 * (s - a) ^ 2 := by
      have hmono : MonotoneOn (fun t => M ^ 2 / 4 * (t - a) ^ 2 - g t) (Set.Icc a (max a b)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (by unfold g cosRem; fun_prop)
          (fun t _ => ((hq_d t).sub (hg_deriv t)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have ht' : t ∈ Set.Icc a (max a b) := interior_subset ht
            have hd : HasDerivAt (fun y => M ^ 2 / 4 * (y - a) ^ 2 - g y)
                (M ^ 2 / 2 * (t - a) - ((-Real.sin t + t) - (-Real.sin a + a))) t :=
              (hq_d t).sub (hg_deriv t)
            rw [hd.deriv]
            have htM : |t| ≤ M := by
              rw [abs_le]
              have haM := abs_le.mp (le_max_left |a| |b|)
              have hbM := abs_le.mp (le_max_right |a| |b|)
              exact ⟨le_trans haM.1 ht'.1, le_trans ht'.2 (max_le haM.2 hbM.2)⟩
            have hb := hbound t htM
            rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)] at hb
            linarith [(abs_le.mp hb).2])
      have := hmono ⟨le_rfl, le_max_left a b⟩ ⟨has, hsmax⟩ has
      simp [g] at this; linarith
    have hlower : -(M ^ 2 / 4 * (s - a) ^ 2) ≤ g s := by
      have hmono : MonotoneOn (fun t => M ^ 2 / 4 * (t - a) ^ 2 + g t) (Set.Icc a (max a b)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (by unfold g cosRem; fun_prop)
          (fun t _ => ((hq_d t).add (hg_deriv t)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have ht' : t ∈ Set.Icc a (max a b) := interior_subset ht
            have hd : HasDerivAt (fun y => M ^ 2 / 4 * (y - a) ^ 2 + g y)
                (M ^ 2 / 2 * (t - a) + ((-Real.sin t + t) - (-Real.sin a + a))) t :=
              (hq_d t).add (hg_deriv t)
            rw [hd.deriv]
            have htM : |t| ≤ M := by
              rw [abs_le]
              have haM := abs_le.mp (le_max_left |a| |b|)
              have hbM := abs_le.mp (le_max_right |a| |b|)
              exact ⟨le_trans haM.1 ht'.1, le_trans ht'.2 (max_le haM.2 hbM.2)⟩
            have hb := hbound t htM
            rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)] at hb
            linarith [(abs_le.mp hb).1])
      have := hmono ⟨le_rfl, le_max_left a b⟩ ⟨has, hsmax⟩ has
      simp [g] at this; linarith
    exact abs_le.mpr ⟨hlower, hupper⟩
  rcases le_total a b with hab | hba
  · exact hpos b hab (le_max_right a b)
  · have hq_d : ∀ t : ℝ, HasDerivAt (fun y => M ^ 2 / 4 * (y - a) ^ 2) (M ^ 2 / 2 * (t - a)) t :=
      fun t => (((hasDerivAt_id t).sub_const a).pow 2 |>.const_mul (M ^ 2 / 4)).congr_deriv (by
        simp only [id_eq]; ring)
    have hneg : ∀ s : ℝ, min a b ≤ s → s ≤ a → |g s| ≤ M ^ 2 / 4 * (s - a) ^ 2 := by
      intro s hsmin hsa
      have hupper : g s ≤ M ^ 2 / 4 * (s - a) ^ 2 := by
        have hanti : AntitoneOn (fun t => M ^ 2 / 4 * (t - a) ^ 2 - g t) (Set.Icc (min a b) a) :=
          antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            (by unfold g cosRem; fun_prop)
            (fun t _ => ((hq_d t).sub (hg_deriv t)).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              have ht' : t ∈ Set.Icc (min a b) a := interior_subset ht
              have hd : HasDerivAt (fun y => M ^ 2 / 4 * (y - a) ^ 2 - g y)
                  (M ^ 2 / 2 * (t - a) - ((-Real.sin t + t) - (-Real.sin a + a))) t :=
                (hq_d t).sub (hg_deriv t)
              rw [hd.deriv]
              have htM : |t| ≤ M := by
                rw [abs_le]
                have haM := abs_le.mp (le_max_left |a| |b|)
                have hbM := abs_le.mp (le_max_right |a| |b|)
                exact ⟨le_trans (le_min haM.1 hbM.1) ht'.1, le_trans ht'.2 haM.2⟩
              have hb := hbound t htM
              rw [abs_of_nonpos (sub_nonpos.mpr ht'.2)] at hb
              linarith [(abs_le.mp hb).1])
        have := hanti ⟨hsmin, hsa⟩ ⟨min_le_left a b, le_rfl⟩ hsa
        simp [g] at this; linarith
      have hlower : -(M ^ 2 / 4 * (s - a) ^ 2) ≤ g s := by
        have hanti : AntitoneOn (fun t => M ^ 2 / 4 * (t - a) ^ 2 + g t) (Set.Icc (min a b) a) :=
          antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            (by unfold g cosRem; fun_prop)
            (fun t _ => ((hq_d t).add (hg_deriv t)).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              have ht' : t ∈ Set.Icc (min a b) a := interior_subset ht
              have hd : HasDerivAt (fun y => M ^ 2 / 4 * (y - a) ^ 2 + g y)
                  (M ^ 2 / 2 * (t - a) + ((-Real.sin t + t) - (-Real.sin a + a))) t :=
                (hq_d t).add (hg_deriv t)
              rw [hd.deriv]
              have htM : |t| ≤ M := by
                rw [abs_le]
                have haM := abs_le.mp (le_max_left |a| |b|)
                have hbM := abs_le.mp (le_max_right |a| |b|)
                exact ⟨le_trans (le_min haM.1 hbM.1) ht'.1, le_trans ht'.2 haM.2⟩
              have hb := hbound t htM
              rw [abs_of_nonpos (sub_nonpos.mpr ht'.2)] at hb
              linarith [(abs_le.mp hb).2])
        have := hanti ⟨hsmin, hsa⟩ ⟨min_le_left a b, le_rfl⟩ hsa
        simp [g] at this; linarith
      exact abs_le.mpr ⟨hlower, hupper⟩
    exact hneg b (min_le_right a b) hba

/-! ## 2. Three Classes `Ucls`, Cosets `cosetP`, Pair-Class Transform `D₀`, and `B_r` -/

private def halfSignEven : Finset E4 :=
  ((Finset.univ : Finset (Fin 4 → Bool)).filter (fun ε => (∏ i : Fin 4, boolSign (ε i)) = 1)).image
    halfSignVec

private def halfSignOdd : Finset E4 :=
  ((Finset.univ : Finset (Fin 4 → Bool)).filter (fun ε => (∏ i : Fin 4, boolSign (ε i)) = -1)).image
    halfSignVec

private def Ucls : Fin 3 → Finset E4
  | 0 => shellAxes
  | 1 => halfSignEven
  | 2 => halfSignOdd

private lemma halfSign_prod_eq_one_or_neg_one (ε : Fin 4 → Bool) :
    (∏ i : Fin 4, boolSign (ε i)) = 1 ∨ (∏ i : Fin 4, boolSign (ε i)) = -1 := by
  have h1 : ∀ b : Bool, boolSign b = 1 ∨ boolSign b = -1 := fun b => by
    cases b <;> simp [boolSign]
  rw [Fin.prod_univ_four]
  rcases h1 (ε 0) with h0 | h0 <;> rcases h1 (ε 1) with h1' | h1' <;>
    rcases h1 (ε 2) with h2 | h2 <;> rcases h1 (ε 3) with h3 | h3 <;>
    simp [h0, h1', h2, h3]

private lemma Ucls_card (i : Fin 3) : (Ucls i).card = 8 := by
  fin_cases i
  · exact shellAxes_card
  · dsimp [Ucls, halfSignEven]
    rw [Finset.card_image_of_injective _ halfSignVec_injective]
    have hdec : ((Finset.univ : Finset (Fin 4 → Bool)).filter
        (fun ε => (ε 0).xor ((ε 1).xor ((ε 2).xor (ε 3))) = false)).card = 8 := by decide
    convert hdec using 2
    ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.prod_univ_four]
    cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> cases ε 3 <;> norm_num [boolSign]
  · dsimp [Ucls, halfSignOdd]
    rw [Finset.card_image_of_injective _ halfSignVec_injective]
    have hdec : ((Finset.univ : Finset (Fin 4 → Bool)).filter
        (fun ε => (ε 0).xor ((ε 1).xor ((ε 2).xor (ε 3))) = true)).card = 8 := by decide
    convert hdec using 2
    ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.prod_univ_four]
    cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> cases ε 3 <;> norm_num [boolSign]

private lemma Ucls_subset_shellU (i : Fin 3) : Ucls i ⊆ shellU := by
  intro u hu
  fin_cases i
  · exact Finset.mem_union_left _ hu
  · refine Finset.mem_union_right _ ?_
    dsimp [Ucls, halfSignEven] at hu
    rw [Finset.mem_image] at hu
    obtain ⟨ε, _, rfl⟩ := hu
    exact Finset.mem_image.mpr ⟨ε, Finset.mem_univ _, rfl⟩
  · refine Finset.mem_union_right _ ?_
    dsimp [Ucls, halfSignOdd] at hu
    rw [Finset.mem_image] at hu
    obtain ⟨ε, _, rfl⟩ := hu
    exact Finset.mem_image.mpr ⟨ε, Finset.mem_univ _, rfl⟩

private lemma neg_mem_Ucls {i : Fin 3} {u : E4} (hu : u ∈ Ucls i) : -u ∈ Ucls i := by
  fin_cases i
  · dsimp [Ucls, shellAxes] at hu ⊢
    rw [Finset.mem_image] at hu ⊢
    obtain ⟨⟨k, s⟩, _, rfl⟩ := hu
    exact ⟨(k, !s), Finset.mem_univ _, (neg_signedAxisVec k s).symm⟩
  · dsimp [Ucls, halfSignEven] at hu ⊢
    rw [Finset.mem_image] at hu ⊢
    obtain ⟨ε, hε, rfl⟩ := hu
    refine ⟨fun k => !(ε k), ?_, (neg_halfSignVec ε).symm⟩
    rw [Finset.mem_filter] at hε ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hneg : ∀ b : Bool, boolSign (!b) = -boolSign b := fun b => by cases b <;> simp [boolSign]
    simp_rw [hneg]
    rw [Fin.prod_univ_four] at hε ⊢
    linarith [hε.2]
  · dsimp [Ucls, halfSignOdd] at hu ⊢
    rw [Finset.mem_image] at hu ⊢
    obtain ⟨ε, hε, rfl⟩ := hu
    refine ⟨fun k => !(ε k), ?_, (neg_halfSignVec ε).symm⟩
    rw [Finset.mem_filter] at hε ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hneg : ∀ b : Bool, boolSign (!b) = -boolSign b := fun b => by cases b <;> simp [boolSign]
    simp_rw [hneg]
    rw [Fin.prod_univ_four] at hε ⊢
    linarith [hε.2]

private lemma sum_shellU_eq_sum_Ucls {E : Type*} [AddCommMonoid E] (f : E4 → E) :
    ∑ u ∈ shellU, f u = ∑ i : Fin 3, ∑ u ∈ Ucls i, f u := by
  rw [Fin.sum_univ_three]
  dsimp [Ucls]
  have hunion : shellHalfSigns = halfSignEven ∪ halfSignOdd := by
    ext u
    simp only [shellHalfSigns, halfSignEven, halfSignOdd, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ε, rfl⟩
      rcases halfSign_prod_eq_one_or_neg_one ε with h | h
      · left; exact ⟨ε, h, rfl⟩
      · right; exact ⟨ε, h, rfl⟩
    · rintro (⟨ε, _, rfl⟩ | ⟨ε, _, rfl⟩) <;> exact ⟨ε, rfl⟩
  have hdisj : Disjoint halfSignEven halfSignOdd := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    dsimp [halfSignEven, halfSignOdd] at h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨ε₁, hε₁, rfl⟩ := h1
    obtain ⟨ε₂, hε₂, heq⟩ := h2
    have hEq := halfSignVec_injective heq
    subst hEq
    rw [Finset.mem_filter] at hε₁ hε₂
    linarith [hε₁.2, hε₂.2]
  rw [shellU_eq_union, Finset.sum_union disjoint_shellAxes_shellHalfSigns,
    hunion, Finset.sum_union hdisj, add_assoc]

private def Mcls (i : Fin 3) (x : E4) : ℝ :=
  (1 / 8 : ℝ) * ∑ u ∈ Ucls i, Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ)

private lemma shellM_eq_avg_Mcls (x : E4) :
    shellM x = (1 / 3 : ℝ) * (Mcls 0 x + Mcls 1 x + Mcls 2 x) := by
  unfold shellM Mcls
  rw [sum_shellU_eq_sum_Ucls, Fin.sum_univ_three]
  ring

private lemma Mcls_abs_le_one (i : Fin 3) (x : E4) : |Mcls i x| ≤ 1 := by
  unfold Mcls
  rw [abs_mul, abs_of_pos (by positivity)]
  calc (1 / 8 : ℝ) * |∑ u ∈ Ucls i, Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ)|
      ≤ (1 / 8 : ℝ) * ∑ u ∈ Ucls i, |Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / 8 : ℝ) * ∑ _u ∈ Ucls i, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _) (by positivity)
    _ = 1 := by rw [Finset.sum_const, Ucls_card, nsmul_eq_mul]; norm_num

private lemma Mcls_even (i : Fin 3) (x : E4) : Mcls i (-x) = Mcls i x := by
  unfold Mcls
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [inner_neg_left, mul_neg, Real.cos_neg]

private lemma Mcls_zero (i : Fin 3) : Mcls i 0 = 1 := by
  unfold Mcls
  simp [Finset.sum_const, Ucls_card]

private lemma sum_sin_Ucls_eq_zero (i : Fin 3) (x : E4) :
    ∑ u ∈ Ucls i, Real.sin (2 * Real.pi * ⟪x, u⟫_ℝ) = 0 := by
  have hneg : ∑ u ∈ Ucls i, Real.sin (2 * Real.pi * ⟪x, u⟫_ℝ) =
      ∑ u ∈ Ucls i, Real.sin (2 * Real.pi * ⟪x, -u⟫_ℝ) := by
    refine Finset.sum_bij (fun u _ => -u) (fun _ hu => neg_mem_Ucls hu)
      (fun _ _ _ _ h => neg_inj.mp h)
      (fun u hu => ⟨-u, neg_mem_Ucls hu, neg_neg u⟩) (fun u _ => by rw [neg_neg])
  have hflip : ∑ u ∈ Ucls i, Real.sin (2 * Real.pi * ⟪x, -u⟫_ℝ) =
      -(∑ u ∈ Ucls i, Real.sin (2 * Real.pi * ⟪x, u⟫_ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [inner_neg_right, mul_neg, Real.sin_neg]
  linarith

private lemma sum_sq_inner_Ucls (i : Fin 3) (x : E4) :
    ∑ u ∈ Ucls i, ⟪x, u⟫_ℝ ^ 2 = 2 * ‖x‖ ^ 2 := by
  rw [norm_sq_E4, Fin.sum_univ_four]
  fin_cases i
  · dsimp [Ucls, shellAxes]
    rw [Finset.sum_image (fun _ _ _ _ h => signedAxisVec_injective h)]
    rw [Fintype.sum_prod_type]
    simp only [inner_signedAxisVec, Fin.sum_univ_four, Fintype.sum_bool, boolSign]
    norm_num; ring
  · dsimp [Ucls, halfSignEven]
    rw [Finset.sum_image (fun _ _ _ _ h => halfSignVec_injective h)]
    have hfilt : ∀ ε : Fin 4 → Bool,
        (if (∏ k : Fin 4, boolSign (ε k)) = 1 then ⟪x, halfSignVec ε⟫_ℝ ^ 2 else 0) =
        ((1 + ∏ k : Fin 4, boolSign (ε k)) / 2) * ⟪x, halfSignVec ε⟫_ℝ ^ 2 := by
      intro ε
      rcases halfSign_prod_eq_one_or_neg_one ε with h | h <;> rw [h] <;> norm_num
    rw [Finset.sum_filter]
    simp_rw [hfilt, inner_halfSignVec, Fin.sum_univ_four, Fin.prod_univ_four]
    let e : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool :=
      { toFun := fun ε => (ε 0, ε 1, ε 2, ε 3)
        invFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
        left_inv := fun ε => by ext k; fin_cases k <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    exact (Fintype.sum_equiv e _
      (fun p => ((1 + boolSign p.1 * boolSign p.2.1 * boolSign p.2.2.1 * boolSign p.2.2.2) / 2) *
        (1 / 2 * (boolSign p.1 * x 0 + boolSign p.2.1 * x 1 +
          boolSign p.2.2.1 * x 2 + boolSign p.2.2.2 * x 3)) ^ 2)
      (fun _ => rfl)).trans (by simp only [Fintype.sum_prod_type, Fintype.sum_bool, boolSign]; norm_num; ring)
  · dsimp [Ucls, halfSignOdd]
    rw [Finset.sum_image (fun _ _ _ _ h => halfSignVec_injective h)]
    have hfilt : ∀ ε : Fin 4 → Bool,
        (if (∏ k : Fin 4, boolSign (ε k)) = -1 then ⟪x, halfSignVec ε⟫_ℝ ^ 2 else 0) =
        ((1 - ∏ k : Fin 4, boolSign (ε k)) / 2) * ⟪x, halfSignVec ε⟫_ℝ ^ 2 := by
      intro ε
      rcases halfSign_prod_eq_one_or_neg_one ε with h | h <;> rw [h] <;> norm_num
    rw [Finset.sum_filter]
    simp_rw [hfilt, inner_halfSignVec, Fin.sum_univ_four, Fin.prod_univ_four]
    let e : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool :=
      { toFun := fun ε => (ε 0, ε 1, ε 2, ε 3)
        invFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
        left_inv := fun ε => by ext k; fin_cases k <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    exact (Fintype.sum_equiv e _
      (fun p => ((1 - boolSign p.1 * boolSign p.2.1 * boolSign p.2.2.1 * boolSign p.2.2.2) / 2) *
        (1 / 2 * (boolSign p.1 * x 0 + boolSign p.2.1 * x 1 +
          boolSign p.2.2.1 * x 2 + boolSign p.2.2.2 * x 3)) ^ 2)
      (fun _ => rfl)).trans (by simp only [Fintype.sum_prod_type, Fintype.sum_bool, boolSign]; norm_num; ring)

private lemma Mcls_eq_quad_add_rem (i : Fin 3) (x : E4) :
    Mcls i x = 1 - Real.pi ^ 2 / 2 * ‖x‖ ^ 2 +
      (1 / 8 : ℝ) * ∑ u ∈ Ucls i, cosRem (2 * Real.pi * ⟪x, u⟫_ℝ) := by
  unfold Mcls cosRem
  have hrew : ∀ u ∈ Ucls i,
      Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ) =
      1 - (2 * Real.pi * ⟪x, u⟫_ℝ) ^ 2 / 2 +
        (Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ) - 1 + (2 * Real.pi * ⟪x, u⟫_ℝ) ^ 2 / 2) := fun _ _ => by ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Ucls_card, nsmul_eq_mul, mul_one]
  have hsq : ∑ u ∈ Ucls i, (2 * Real.pi * ⟪x, u⟫_ℝ) ^ 2 / 2 =
      2 * Real.pi ^ 2 * ∑ u ∈ Ucls i, ⟪x, u⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hsq, sum_sq_inner_Ucls]
  ring

private lemma Mcls_rem_bound (i : Fin 3) (x : E4) :
    |Mcls i x - (1 - Real.pi ^ 2 / 2 * ‖x‖ ^ 2)| ≤ 2 * Real.pi ^ 4 / 3 * ‖x‖ ^ 4 := by
  rw [Mcls_eq_quad_add_rem]
  have hsub : 1 - Real.pi ^ 2 / 2 * ‖x‖ ^ 2 +
      (1 / 8 : ℝ) * ∑ u ∈ Ucls i, cosRem (2 * Real.pi * ⟪x, u⟫_ℝ) -
      (1 - Real.pi ^ 2 / 2 * ‖x‖ ^ 2) =
      (1 / 8 : ℝ) * ∑ u ∈ Ucls i, cosRem (2 * Real.pi * ⟪x, u⟫_ℝ) := by ring
  rw [hsub, abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => cosRem_nonneg _))]
  calc (1 / 8 : ℝ) * ∑ u ∈ Ucls i, cosRem (2 * Real.pi * ⟪x, u⟫_ℝ)
      ≤ (1 / 8 : ℝ) * ∑ u ∈ Ucls i, ((2 * Real.pi * ⟪x, u⟫_ℝ) ^ 4 / 24) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => cosRem_le_quartic _) (by positivity)
    _ ≤ (1 / 8 : ℝ) * ∑ _u ∈ Ucls i, ((2 * Real.pi * ‖x‖) ^ 4 / 24) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => ?_) (by positivity)
        have hcs : |⟪x, u⟫_ℝ| ≤ ‖x‖ := by
          calc |⟪x, u⟫_ℝ| ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
            _ = ‖x‖ := by rw [norm_eq_one_of_mem_shellU (Ucls_subset_shellU i hu), mul_one]
        have h4 : (2 * Real.pi * ⟪x, u⟫_ℝ) ^ 4 ≤ (2 * Real.pi * ‖x‖) ^ 4 := by
          have hab : |2 * Real.pi * ⟪x, u⟫_ℝ| ≤ 2 * Real.pi * ‖x‖ := by
            rw [abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul_of_nonneg_left hcs (by positivity)
          have hpow := pow_le_pow_left₀ (abs_nonneg _) hab 4
          have h4eq : |2 * Real.pi * ⟪x, u⟫_ℝ| ^ 4 = (2 * Real.pi * ⟪x, u⟫_ℝ) ^ 4 := by
            have : |2 * Real.pi * ⟪x, u⟫_ℝ| ^ 4 = (|2 * Real.pi * ⟪x, u⟫_ℝ| ^ 2) ^ 2 := by ring
            rw [this, sq_abs]; ring
          linarith [h4eq ▸ hpow]
        linarith
    _ = 2 * Real.pi ^ 4 / 3 * ‖x‖ ^ 4 := by
        rw [Finset.sum_const, Ucls_card, nsmul_eq_mul]; ring

/-- Coset representatives `p_0, p_1, p_2, p_3` of `P / D₄`. -/
private def cosetP : Fin 4 → E4
  | 0 => 0
  | 1 => stdBasis 0
  | 2 => halfSignVec (fun _ => true)
  | 3 => halfSignVec ![true, true, true, false]

private lemma cosetP_mem_dualD4 (j : Fin 4) : cosetP j ∈ dualD4 := by
  fin_cases j
  · exact Or.inl ⟨fun _ => 0, fun _ => by simp [cosetP]⟩
  · exact mem_dualD4_of_mem_shellU (by
      change stdBasis 0 ∈ shellU
      have : stdBasis 0 = signedAxisVec 0 true := by simp [signedAxisVec, boolSign]
      rw [this, shellU_eq_union]; exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(0, true), Finset.mem_univ _, rfl⟩))
  · exact mem_dualD4_of_mem_shellU (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨fun _ => true, Finset.mem_univ _, rfl⟩))
  · exact mem_dualD4_of_mem_shellU (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨![true, true, true, false], Finset.mem_univ _, rfl⟩))

private def charChi : Fin 3 → Fin 4 → ℝ
  | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => -1 | 0, 3 => -1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1

private lemma Mcls_add_cosetP (i : Fin 3) (j : Fin 4) (x : E4) :
    Mcls i (x + cosetP j) = charChi i j * Mcls i x := by
  have hcos_shift : ∀ u ∈ Ucls i,
      Real.cos (2 * Real.pi * ⟪x + cosetP j, u⟫_ℝ) =
      charChi i j * Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ) := by
    intro u hu
    rw [inner_add_left, mul_add]
    have hval : ∃ k : ℤ, 2 * Real.pi * ⟪cosetP j, u⟫_ℝ = (k : ℝ) * Real.pi ∧
        Real.cos ((k : ℝ) * Real.pi) = charChi i j := by
      have hcos_neg2 : Real.cos (((-2 : ℤ) : ℝ) * Real.pi) = 1 := by
        rw [show ((-2 : ℤ) : ℝ) * Real.pi = -(2 * Real.pi) by push_cast; ring, Real.cos_neg, Real.cos_two_pi]
      have hcos_neg1 : Real.cos (((-1 : ℤ) : ℝ) * Real.pi) = -1 := by
        rw [show ((-1 : ℤ) : ℝ) * Real.pi = -Real.pi by push_cast; ring, Real.cos_neg, Real.cos_pi]
      fin_cases j <;> fin_cases i <;> dsimp only [cosetP, charChi, Ucls, shellAxes, halfSignEven, halfSignOdd] at hu ⊢
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨0, by simp, by simp⟩
      · rw [Finset.mem_image] at hu; obtain ⟨⟨k, s⟩, _, rfl⟩ := hu
        rw [inner_signedAxisVec]
        by_cases hk : k = 0
        · subst hk; cases s
          · exact ⟨-2, by simp [stdBasis, boolSign], hcos_neg2⟩
          · exact ⟨2, by simp [stdBasis, boolSign], by simp⟩
        · exact ⟨0, by simp [stdBasis, hk], by simp⟩
      · rw [Finset.mem_image] at hu; obtain ⟨ε, _, rfl⟩ := hu
        rw [inner_halfSignVec, Fin.sum_univ_four]
        cases ε 0 <;> simp [stdBasis, boolSign]
        · exact ⟨-1, by ring, hcos_neg1⟩
        · exact ⟨1, by ring, by simp⟩
      · rw [Finset.mem_image] at hu; obtain ⟨ε, _, rfl⟩ := hu
        rw [inner_halfSignVec, Fin.sum_univ_four]
        cases ε 0 <;> simp [stdBasis, boolSign]
        · exact ⟨-1, by ring, hcos_neg1⟩
        · exact ⟨1, by ring, by simp⟩
      · rw [Finset.mem_image] at hu; obtain ⟨⟨k, s⟩, _, rfl⟩ := hu
        rw [inner_signedAxisVec]
        cases s <;> simp [halfSignVec, boolSign]
        · exact ⟨-1, by ring, hcos_neg1⟩
        · exact ⟨1, by ring, by simp⟩
      · rw [Finset.mem_image] at hu; obtain ⟨ε, hε, rfl⟩ := hu
        rw [Finset.mem_filter] at hε; rw [Fin.prod_univ_four] at hε
        rw [inner_halfSignVec, Fin.sum_univ_four]
        cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3 <;>
          (simp only [halfSignVec, boolSign, PiLp.toLp_apply, h0, h1, h2, h3, ↓reduceIte,
            Bool.false_eq_true] at hε ⊢;
           try (norm_num at hε; done))
        all_goals first
          | (refine ⟨2, ?_, by simp⟩; push_cast; ring1)
          | (refine ⟨0, ?_, by simp⟩; push_cast; ring1)
          | (refine ⟨-2, ?_, hcos_neg2⟩; push_cast; ring1)
      · rw [Finset.mem_image] at hu; obtain ⟨ε, hε, rfl⟩ := hu
        rw [Finset.mem_filter] at hε; rw [Fin.prod_univ_four] at hε
        rw [inner_halfSignVec, Fin.sum_univ_four]
        cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3 <;>
          (simp only [halfSignVec, boolSign, PiLp.toLp_apply, h0, h1, h2, h3, ↓reduceIte,
            Bool.false_eq_true] at hε ⊢;
           try (norm_num at hε; done))
        all_goals first
          | (refine ⟨1, ?_, by simp⟩; push_cast; ring1)
          | (refine ⟨-1, ?_, hcos_neg1⟩; push_cast; ring1)
      · rw [Finset.mem_image] at hu; obtain ⟨⟨k, s⟩, _, rfl⟩ := hu
        rw [inner_signedAxisVec]
        fin_cases k <;> cases s <;>
          (simp [halfSignVec, boolSign];
           first
           | (refine ⟨1, ?_, by simp⟩; push_cast; ring1)
           | (refine ⟨-1, ?_, hcos_neg1⟩; push_cast; ring1))
      · rw [Finset.mem_image] at hu; obtain ⟨ε, hε, rfl⟩ := hu
        rw [Finset.mem_filter] at hε; rw [Fin.prod_univ_four] at hε
        rw [inner_halfSignVec, Fin.sum_univ_four]
        cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3 <;>
          (simp only [halfSignVec, boolSign, PiLp.toLp_apply, h0, h1, h2, h3, ↓reduceIte,
            Bool.false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hε ⊢;
           try (norm_num at hε; done))
        all_goals first
          | (refine ⟨1, ?_, by simp⟩; push_cast; ring1)
          | (refine ⟨-1, ?_, hcos_neg1⟩; push_cast; ring1)
      · rw [Finset.mem_image] at hu; obtain ⟨ε, hε, rfl⟩ := hu
        rw [Finset.mem_filter] at hε; rw [Fin.prod_univ_four] at hε
        rw [inner_halfSignVec, Fin.sum_univ_four]
        cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3 <;>
          (simp only [halfSignVec, boolSign, PiLp.toLp_apply, h0, h1, h2, h3, ↓reduceIte,
            Bool.false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hε ⊢;
           try (norm_num at hε; done))
        all_goals first
          | (refine ⟨2, ?_, by simp⟩; push_cast; ring1)
          | (refine ⟨0, ?_, by simp⟩; push_cast; ring1)
          | (refine ⟨-2, ?_, hcos_neg2⟩; push_cast; ring1)
    obtain ⟨k, hk, hcosk⟩ := hval
    rw [Real.cos_add, hk, hcosk, Real.sin_int_mul_pi, mul_zero, sub_zero, mul_comm]
  unfold Mcls
  rw [Finset.sum_congr rfl hcos_shift, ← Finset.mul_sum]
  ring

private def pairT (x y : E4) : ℝ :=
  (1 / 3 : ℝ) * (Mcls 0 x * Mcls 0 y + Mcls 1 x * Mcls 1 y + Mcls 2 x * Mcls 2 y)

private def D0 (x y : E4) : ℝ :=
  (1 + 3 * pairT x y) / 4

private lemma sum_shellH_cosetP (x : E4) : ∑ j : Fin 4, shellH (x + cosetP j) = 1 := by
  rw [Fin.sum_univ_four]
  simp only [shellH, shellM_eq_avg_Mcls, Mcls_add_cosetP, charChi]
  ring

private lemma D0_eq_sum_shellH (x y : E4) :
    D0 x y = ∑ j : Fin 4, shellH (x + cosetP j) * shellH (y + cosetP j) := by
  rw [Fin.sum_univ_four]
  simp only [D0, pairT, shellH, shellM_eq_avg_Mcls, Mcls_add_cosetP, charChi]
  ring

private lemma D0_nonneg (x y : E4) : 0 ≤ D0 x y := by
  rw [D0_eq_sum_shellH]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (shellH_nonneg _) (shellH_nonneg _)

private lemma D0_comm (x y : E4) : D0 x y = D0 y x := by
  unfold D0 pairT; ring

private lemma D0_periodic_left {v : E4} (hv : v ∈ D4) (x y : E4) : D0 (x + v) y = D0 x y := by
  rw [D0_eq_sum_shellH, D0_eq_sum_shellH]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show x + v + cosetP j = (x + cosetP j) + v by abel, shellH_periodic hv]

private lemma D0_periodic_right {v : E4} (hv : v ∈ D4) (x y : E4) : D0 x (y + v) = D0 x y := by
  rw [D0_comm, D0_periodic_left hv, D0_comm]

private lemma D0_add_cosetP (j : Fin 4) (x y : E4) :
    D0 (x + cosetP j) (y + cosetP j) = D0 x y := by
  unfold D0 pairT
  simp only [Mcls_add_cosetP]
  fin_cases j <;> (simp only [charChi]; ring)

private def Bfun (r : ℝ) (x : E4) : ℝ :=
  (1 - r) * D0 x (r • x) + r * shellH ((1 - r) • x)

private lemma D0_stdBasis_zero (y : E4) : D0 (stdBasis 0) y = shellH (stdBasis 0 + y) := by
  have h1 : stdBasis 0 = 0 + cosetP 1 := by simp [cosetP]
  have h2 : Mcls 0 (stdBasis 0) = 1 ∧ Mcls 1 (stdBasis 0) = -1 ∧ Mcls 2 (stdBasis 0) = -1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [h1, Mcls_add_cosetP, Mcls_zero]; simp [charChi]
  rw [D0, pairT, h2.1, h2.2.1, h2.2.2]
  have h3 : stdBasis 0 + y = y + cosetP 1 := by simp [cosetP, add_comm]
  rw [h3, shellH, shellM_eq_avg_Mcls, Mcls_add_cosetP, Mcls_add_cosetP, Mcls_add_cosetP]
  simp only [charChi]

private lemma Bfun_stdBasis_zero (r : ℝ) : Bfun r (stdBasis 0) = symWorstL r := by
  unfold Bfun
  rw [D0_stdBasis_zero]
  have h1 : stdBasis 0 + r • stdBasis 0 = (1 + r) • stdBasis 0 := by rw [add_smul, one_smul]
  have h2 : shellH ((1 - r) • stdBasis 0) = shellH ((1 + r) • stdBasis 0) := by
    have hneg : (1 - r) • stdBasis 0 = -((1 + r) • stdBasis 0) + (2 : ℝ) • stdBasis 0 := by
      rw [sub_smul, add_smul, one_smul]; module
    have h2e : (2 : ℝ) • stdBasis 0 ∈ D4 := by
      refine ⟨fun i => if i = 0 then 2 else 0, fun i => ?_, ?_⟩
      · fin_cases i <;> simp [stdBasis]
      · simp [Fin.sum_univ_four]
    rw [hneg, shellH_periodic h2e]
    unfold shellH
    rw [shellM_eq_avg_Mcls, shellM_eq_avg_Mcls, Mcls_even, Mcls_even, Mcls_even]
  rw [h1, h2, ← symWorstL_eq_shellH]
  ring

/-! ## 3. Lattice `D₄` / `dualD₄` Properties and Quadratic Lower Bounds on `shellH` and `D₀` -/

private lemma dualD4_add {x y : E4} (hx : x ∈ dualD4) (hy : y ∈ dualD4) : x + y ∈ dualD4 := by
  rcases hx with ⟨zx, hzx⟩ | ⟨zx, hzx⟩ <;> rcases hy with ⟨zy, hzy⟩ | ⟨zy, hzy⟩
  · left; exact ⟨fun i => zx i + zy i, fun i => by simp [hzx, hzy]⟩
  · right; exact ⟨fun i => zx i + zy i, fun i => by simp [hzx, hzy]; ring⟩
  · right; exact ⟨fun i => zx i + zy i, fun i => by simp [hzx, hzy]; ring⟩
  · left; exact ⟨fun i => zx i + zy i + 1, fun i => by simp [hzx, hzy]; ring⟩

private lemma dualD4_neg {x : E4} (hx : x ∈ dualD4) : -x ∈ dualD4 := by
  rcases hx with ⟨z, hz⟩ | ⟨z, hz⟩
  · left; exact ⟨fun i => -z i, fun i => by simp [hz]⟩
  · right; exact ⟨fun i => -z i - 1, fun i => by simp [hz]; ring⟩

private lemma dualD4_sub {x y : E4} (hx : x ∈ dualD4) (hy : y ∈ dualD4) : x - y ∈ dualD4 := by
  rw [sub_eq_add_neg]; exact dualD4_add hx (dualD4_neg hy)

private lemma D4_sub_D4 {x y : E4} (hx : x ∈ D4) (hy : y ∈ D4) : x - y ∈ D4 := by
  obtain ⟨zx, hzx, hex⟩ := hx
  obtain ⟨zy, hzy, hey⟩ := hy
  refine ⟨fun i => zx i - zy i, fun i => by simp [hzx, hzy], ?_⟩
  rw [Finset.sum_sub_distrib]
  rcases hex with ⟨a, ha⟩
  rcases hey with ⟨b, hb⟩
  exact ⟨a - b, by omega⟩

private lemma two_smul_mem_D4 {p : E4} (hp : p ∈ dualD4) : (2 : ℝ) • p ∈ D4 := by
  rcases hp with ⟨z, hz⟩ | ⟨z, hz⟩
  · refine ⟨fun i => 2 * z i, fun i => by simp [hz], ?_⟩
    rw [← Finset.mul_sum]; exact ⟨∑ i : Fin 4, z i, by ring⟩
  · refine ⟨fun i => 2 * z i + 1, fun i => by simp [hz]; ring, ?_⟩
    rw [Fin.sum_univ_four]
    exact ⟨z 0 + z 1 + z 2 + z 3 + 2, by ring⟩

private lemma even_int_smul_mem_D4 {p : E4} (hp : p ∈ dualD4) (m : ℤ) :
    ((2 * m : ℤ) : ℝ) • p ∈ D4 := by
  have h2 := two_smul_mem_D4 hp
  obtain ⟨z, hz, hev⟩ := h2
  refine ⟨fun i => m * z i, fun i => ?_, ?_⟩
  · have h := hz i
    simp only [PiLp.smul_apply, smul_eq_mul] at h ⊢
    push_cast; rw [← h]; ring
  · rw [← Finset.mul_sum]
    rcases hev with ⟨a, ha⟩
    exact ⟨m * a, by rw [ha]; ring⟩

private lemma mem_dualD4_coset {p : E4} (hp : p ∈ dualD4) :
    ∃ j : Fin 4, p - cosetP j ∈ D4 := by
  rcases hp with ⟨z, hz⟩ | ⟨z, hz⟩
  · rcases Int.even_or_odd (∑ i : Fin 4, z i) with hev | hodd
    · refine ⟨0, ?_⟩
      simp only [cosetP, sub_zero]
      exact ⟨z, hz, hev⟩
    · refine ⟨1, ?_⟩
      refine ⟨fun i => z i - if i = 0 then 1 else 0, fun i => ?_, ?_⟩
      · fin_cases i <;> simp [cosetP, stdBasis, hz]
      · rw [Finset.sum_sub_distrib]
        have h1 : (∑ i : Fin 4, if i = (0 : Fin 4) then (1 : ℤ) else 0) = 1 := by decide
        rw [h1]
        rcases hodd with ⟨k, hk⟩
        exact ⟨k, by omega⟩
  · rcases Int.even_or_odd (∑ i : Fin 4, z i) with hev | hodd
    · refine ⟨2, ?_⟩
      refine ⟨z, fun i => ?_, hev⟩
      have hco : (cosetP 2) i = 1 / 2 := by simp [cosetP, halfSignVec, boolSign]
      change p i - (cosetP 2) i = (z i : ℝ)
      rw [hz i, hco]
      ring
    · refine ⟨3, ?_⟩
      refine ⟨fun i => if i = 3 then z 3 + 1 else z i, fun i => ?_, ?_⟩
      · fin_cases i
        · change p 0 - (cosetP 3) 0 = _; simp [cosetP, halfSignVec, boolSign, hz]
        · change p 1 - (cosetP 3) 1 = _; simp [cosetP, halfSignVec, boolSign, hz]
        · change p 2 - (cosetP 3) 2 = _; simp [cosetP, halfSignVec, boolSign, hz]
        · change p 3 - (cosetP 3) 3 = _; simp [cosetP, halfSignVec, boolSign, hz]; ring
      · rw [Fin.sum_univ_four]
        rcases hodd with ⟨k, hk⟩
        rw [Fin.sum_univ_four] at hk
        exact ⟨k + 1, by simp only [show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]; omega⟩

private lemma norm_ge_one_of_mem_dualD4_ne_zero {p : E4} (hp : p ∈ dualD4) (hne : p ≠ 0) :
    1 ≤ ‖p‖ := by
  have hsq : 1 ≤ ‖p‖ ^ 2 := by
    rw [norm_sq_E4]
    rcases hp with ⟨z, hz⟩ | ⟨z, hz⟩
    · have hex : ∃ i : Fin 4, z i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hne; ext i; rw [hz i, hall i]; simp
      obtain ⟨i₀, hi₀⟩ := hex
      have h1 : (1 : ℝ) ≤ (z i₀ : ℝ) ^ 2 := by
        have hiz : (1 : ℤ) ≤ (z i₀) ^ 2 := by
          have := Int.one_le_abs hi₀
          nlinarith [sq_abs (z i₀)]
        exact_mod_cast hiz
      have hle := Finset.single_le_sum (f := fun i : Fin 4 => (p i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
      rw [hz i₀] at hle; linarith
    · have hterm : ∀ i : Fin 4, (1 / 4 : ℝ) ≤ (p i) ^ 2 := by
        intro i
        rw [hz i]
        have h2 : (1 : ℝ) ≤ |2 * (z i : ℝ) + 1| := by
          have hz2 : (1 : ℤ) ≤ |2 * z i + 1| := Int.one_le_abs (by omega)
          have hcast : ((1 : ℤ) : ℝ) ≤ ((|2 * z i + 1| : ℤ) : ℝ) := by exact_mod_cast hz2
          simpa [Int.cast_abs] using hcast
        nlinarith [sq_abs (2 * (z i : ℝ) + 1), abs_nonneg (2 * (z i : ℝ) + 1)]
      calc (1 : ℝ) = ∑ _i : Fin 4, (1 / 4 : ℝ) := by norm_num
        _ ≤ ∑ i : Fin 4, (p i) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
  nlinarith [norm_nonneg p]

private lemma norm_sq_mem_int_of_mem_dualD4 {p : E4} (hp : p ∈ dualD4) :
    ∃ k : ℤ, ‖p‖ ^ 2 = (k : ℝ) := by
  rw [norm_sq_E4]
  rcases hp with ⟨z, hz⟩ | ⟨z, hz⟩
  · refine ⟨∑ i : Fin 4, (z i) ^ 2, ?_⟩
    simp [hz]
  · refine ⟨(∑ i : Fin 4, ((z i) ^ 2 + z i)) + 1, ?_⟩
    simp only [hz, Int.cast_add, Int.cast_sum, Int.cast_pow, Int.cast_one, Fin.sum_univ_four]
    ring

private lemma exists_D4_shift_in_box (x : E4) :
    ∃ v ∈ D4, ∀ i : Fin 4, |(x - v) i| ≤ 1 := by
  let z0 : ℤ := round (x 0)
  let z1 : ℤ := round (x 1)
  let z2 : ℤ := round (x 2)
  let a3 : ℤ := ⌊x 3⌋
  let z3 : ℤ := if Even (z0 + z1 + z2 + a3) then a3 else a3 + 1
  let z : Fin 4 → ℤ := ![z0, z1, z2, z3]
  have hev : Even (∑ i : Fin 4, z i) := by
    rw [Fin.sum_univ_four]
    dsimp [z, z3]
    split_ifs with h
    · exact h
    · rw [Int.not_even_iff_odd] at h
      rcases h with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
  let v : E4 := WithLp.toLp 2 (fun i => (z i : ℝ))
  refine ⟨v, ⟨z, fun _ => rfl, hev⟩, fun i => ?_⟩
  simp only [PiLp.sub_apply, v, PiLp.toLp_apply]
  fin_cases i
  · exact (abs_sub_round (x 0)).trans (by norm_num)
  · exact (abs_sub_round (x 1)).trans (by norm_num)
  · exact (abs_sub_round (x 2)).trans (by norm_num)
  · dsimp [z, z3]
    have hfl1 : (a3 : ℝ) ≤ x 3 := Int.floor_le (x 3)
    have hfl2 : x 3 < (a3 : ℝ) + 1 := Int.lt_floor_add_one (x 3)
    split_ifs
    · rw [abs_le]; constructor <;> linarith
    · push_cast; rw [abs_le]; constructor <;> linarith

private lemma dualD4_inter_closedBall_finite (x : E4) (R : ℝ) :
    (dualD4 ∩ Metric.closedBall x R).Finite := by
  let N : ℤ := ⌈‖x‖ + max R 0⌉ + 2
  let box : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-N) N
  let f1 (z : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => (z i : ℝ))
  let f2 (z : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => (z i : ℝ) + 1 / 2)
  refine ((box.finite_toSet.image f1).union (box.finite_toSet.image f2)).subset fun p hp => ?_
  have hnorm : ‖p‖ ≤ ‖x‖ + max R 0 := by
    have hd : dist p x ≤ R := Metric.mem_closedBall.mp hp.2
    rw [dist_eq_norm] at hd
    have := norm_sub_le p x
    have htri : ‖p‖ ≤ ‖p - x‖ + ‖x‖ := by
      have := norm_add_le (p - x) x; simpa using this
    linarith [le_max_left R 0]
  have hN : ‖x‖ + max R 0 + 1 ≤ (N : ℝ) := by
    dsimp [N]; push_cast; linarith [Int.le_ceil (‖x‖ + max R 0)]
  rcases hp.1 with ⟨z, hz⟩ | ⟨z, hz⟩
  · left
    refine ⟨z, Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_, by ext i; exact (hz i).symm⟩
    have hi : |(z i : ℝ)| ≤ (N : ℝ) := by
      have h1 : |(z i : ℝ)| ≤ ‖x‖ + max R 0 := by
        rw [← hz i, ← Real.norm_eq_abs]; exact (PiLp.norm_apply_le p i).trans hnorm
      linarith
    have hle := abs_le.mp hi
    exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
  · right
    refine ⟨z, Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_, by ext i; exact (hz i).symm⟩
    have hi : |(z i : ℝ) + 1 / 2| ≤ ‖x‖ + max R 0 := by
      rw [← hz i, ← Real.norm_eq_abs]; exact (PiLp.norm_apply_le p i).trans hnorm
    have hle := abs_le.mp hi
    exact ⟨by exact_mod_cast (show -(N : ℝ) ≤ (z i : ℝ) by linarith),
      by exact_mod_cast (show (z i : ℝ) ≤ (N : ℝ) by linarith)⟩

private lemma exists_nearest_dualD4 (x : E4) :
    ∃ p ∈ dualD4, dist x p = Metric.infDist x dualD4 ∧ dist x p ≤ 1 := by
  let q : E4 := WithLp.toLp 2 (fun i => ((round (x i) : ℤ) : ℝ))
  have hq_mem : q ∈ dualD4 := Or.inl ⟨fun i => round (x i), fun _ => rfl⟩
  have hq_dist : dist x q ≤ 1 := by
    rw [dist_eq_norm]
    have hsq : ‖x - q‖ ^ 2 ≤ 1 := by
      rw [norm_sq_E4]
      calc ∑ i : Fin 4, ((x - q) i) ^ 2 ≤ ∑ _i : Fin 4, (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            simp only [PiLp.sub_apply, q, PiLp.toLp_apply]
            have h := abs_sub_round (x i)
            nlinarith [sq_abs (x i - (round (x i) : ℝ)), abs_nonneg (x i - (round (x i) : ℝ))]
        _ = 1 := by norm_num
    nlinarith [norm_nonneg (x - q)]
  have hinf_le : Metric.infDist x dualD4 ≤ 1 := (Metric.infDist_le_dist_of_mem hq_mem).trans hq_dist
  let S : Finset E4 := (dualD4_inter_closedBall_finite x 1).toFinset
  have hqS : q ∈ S := (dualD4_inter_closedBall_finite x 1).mem_toFinset.mpr
    ⟨hq_mem, by rw [Metric.mem_closedBall, dist_comm]; exact hq_dist⟩
  obtain ⟨p, hpS, hpmin⟩ := S.exists_min_image (fun y => dist x y) ⟨q, hqS⟩
  have hp_mem : p ∈ dualD4 := ((dualD4_inter_closedBall_finite x 1).mem_toFinset.mp hpS).1
  have hp_dist : dist x p ≤ 1 := by
    have := ((dualD4_inter_closedBall_finite x 1).mem_toFinset.mp hpS).2
    rwa [Metric.mem_closedBall, dist_comm] at this
  refine ⟨p, hp_mem, le_antisymm ?_ (Metric.infDist_le_dist_of_mem hp_mem), hp_dist⟩
  refine (Metric.le_infDist ⟨q, hq_mem⟩).mpr fun y hy => ?_
  by_cases hy1 : dist x y ≤ 1
  · exact hpmin y ((dualD4_inter_closedBall_finite x 1).mem_toFinset.mpr
      ⟨hy, by rw [Metric.mem_closedBall, dist_comm]; exact hy1⟩)
  · push Not at hy1; linarith

private lemma shellH_near_e0_exact (δ : E4) :
    shellH (stdBasis 0 + δ) =
      Real.pi ^ 2 / 8 * ‖δ‖ ^ 2 +
        (1 / 32 : ℝ) * (∑ u ∈ Ucls 0, cosRem (2 * Real.pi * ⟪δ, u⟫_ℝ) -
          ∑ u ∈ Ucls 1, cosRem (2 * Real.pi * ⟪δ, u⟫_ℝ) -
          ∑ u ∈ Ucls 2, cosRem (2 * Real.pi * ⟪δ, u⟫_ℝ)) := by
  have h1 : stdBasis 0 + δ = δ + cosetP 1 := by simp [cosetP, add_comm]
  rw [h1, shellH, shellM_eq_avg_Mcls, Mcls_add_cosetP, Mcls_add_cosetP, Mcls_add_cosetP]
  simp only [charChi, Mcls_eq_quad_add_rem]
  ring

private lemma shellH_near_e0_lower8 {δ : E4} (hδ : ‖δ‖ ≤ 1 / 8) :
    Real.pi ^ 2 / 16 * ‖δ‖ ^ 2 ≤ shellH (stdBasis 0 + δ) := by
  rw [shellH_near_e0_exact]
  have hrem_bd : ∀ i : Fin 3,
      ∑ u ∈ Ucls i, cosRem (2 * Real.pi * ⟪δ, u⟫_ℝ) ≤ 16 * Real.pi ^ 4 / 3 * ‖δ‖ ^ 4 := by
    intro i
    calc ∑ u ∈ Ucls i, cosRem (2 * Real.pi * ⟪δ, u⟫_ℝ)
        ≤ ∑ u ∈ Ucls i, ((2 * Real.pi * ⟪δ, u⟫_ℝ) ^ 4 / 24) :=
          Finset.sum_le_sum fun u _ => cosRem_le_quartic _
      _ ≤ ∑ _u ∈ Ucls i, ((2 * Real.pi * ‖δ‖) ^ 4 / 24) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hcs : |⟪δ, u⟫_ℝ| ≤ ‖δ‖ := by
            calc |⟪δ, u⟫_ℝ| ≤ ‖δ‖ * ‖u‖ := abs_real_inner_le_norm δ u
              _ = ‖δ‖ := by rw [norm_eq_one_of_mem_shellU (Ucls_subset_shellU i hu), mul_one]
          have hab : |2 * Real.pi * ⟪δ, u⟫_ℝ| ≤ 2 * Real.pi * ‖δ‖ := by
            rw [abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul_of_nonneg_left hcs (by positivity)
          have hpow := pow_le_pow_left₀ (abs_nonneg _) hab 4
          have h4eq : |2 * Real.pi * ⟪δ, u⟫_ℝ| ^ 4 = (2 * Real.pi * ⟪δ, u⟫_ℝ) ^ 4 := by
            have : |2 * Real.pi * ⟪δ, u⟫_ℝ| ^ 4 = (|2 * Real.pi * ⟪δ, u⟫_ℝ| ^ 2) ^ 2 := by ring
            rw [this, sq_abs]; ring
          linarith [h4eq ▸ hpow]
      _ = 16 * Real.pi ^ 4 / 3 * ‖δ‖ ^ 4 := by rw [Finset.sum_const, Ucls_card, nsmul_eq_mul]; ring
  have h0_nn : 0 ≤ ∑ u ∈ Ucls 0, cosRem (2 * Real.pi * ⟪δ, u⟫_ℝ) :=
    Finset.sum_nonneg fun _ _ => cosRem_nonneg _
  have h1_le := hrem_bd 1
  have h2_le := hrem_bd 2
  have hpi2 : Real.pi ^ 2 < 12 := by
    have hlt : Real.pi < 3.4 := lt_trans Real.pi_lt_d2 (by norm_num)
    nlinarith [Real.pi_pos]
  have hδ2 : ‖δ‖ ^ 2 ≤ 1 / 64 := by nlinarith [norm_nonneg δ]
  have hrem_small : (1 / 3 : ℝ) * Real.pi ^ 4 * ‖δ‖ ^ 4 ≤ Real.pi ^ 2 / 16 * ‖δ‖ ^ 2 := by
    have h1 : (1 / 3 : ℝ) * Real.pi ^ 2 * ‖δ‖ ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg Real.pi]
    have h2 : (1 / 3 : ℝ) * Real.pi ^ 4 * ‖δ‖ ^ 4 =
        ((1 / 3 : ℝ) * Real.pi ^ 2 * ‖δ‖ ^ 2) * (Real.pi ^ 2 * ‖δ‖ ^ 2) := by ring
    have h3 : Real.pi ^ 2 / 16 * ‖δ‖ ^ 2 = (1 / 16 : ℝ) * (Real.pi ^ 2 * ‖δ‖ ^ 2) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith

private lemma shellH_near_dualMinusD4_lower {p : E4} (hp : p ∈ dualMinusD4)
    {δ : E4} (hδ : ‖δ‖ ≤ 1 / 8) :
    Real.pi ^ 2 / 16 * ‖δ‖ ^ 2 ≤ shellH (p + δ) := by
  obtain ⟨j, hj⟩ := mem_dualD4_coset hp.1
  have hj0 : j ≠ 0 := by
    intro h0; subst h0; simp only [cosetP, sub_zero] at hj; exact hp.2 hj
  have hcosU : cosetP j ∈ shellU := by
    fin_cases j
    · exact absurd rfl hj0
    · change stdBasis 0 ∈ shellU
      have : stdBasis 0 = signedAxisVec 0 true := by simp [signedAxisVec, boolSign]
      rw [this, shellU_eq_union]; exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(0, true), Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨fun _ => true, Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨![true, true, true, false], Finset.mem_univ _, rfl⟩)
  obtain ⟨g, hg_sym, hg_e0⟩ := shellU_transitive hcosU
  have heq : shellH (p + δ) = shellH (stdBasis 0 + g.symm δ) := by
    have hsh : p + δ = (cosetP j + δ) + (p - cosetP j) := by abel
    rw [hsh, shellH_periodic hj, ← shellH_comp_sym hg_sym (stdBasis 0 + g.symm δ)]
    simp [hg_e0]
  rw [heq]
  have hgnorm : ‖g.symm δ‖ = ‖δ‖ := g.symm.norm_map δ
  have hlow := shellH_near_e0_lower8 (δ := g.symm δ) (by rwa [hgnorm])
  rwa [hgnorm] at hlow

private lemma shellH_near_D4_lower {v : E4} (hv : v ∈ D4) {δ : E4} (hδ : ‖δ‖ ≤ 1 / 8) :
    1 / 2 ≤ shellH (v + δ) := by
  rw [add_comm, shellH_periodic hv]
  rw [shellH, shellM_eq_avg_Mcls]
  have h1 : ∀ i : Fin 3, 1 - Real.pi ^ 2 / 2 * ‖δ‖ ^ 2 ≤ Mcls i δ := fun i => by
    rw [Mcls_eq_quad_add_rem]
    have hnn : 0 ≤ (1 / 8 : ℝ) * ∑ u ∈ Ucls i, cosRem (2 * Real.pi * ⟪δ, u⟫_ℝ) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => cosRem_nonneg _)
    linarith
  have hpi2 : Real.pi ^ 2 < 12 := by
    have hlt : Real.pi < 3.4 := lt_trans Real.pi_lt_d2 (by norm_num)
    nlinarith [Real.pi_pos]
  have hδ2 : ‖δ‖ ^ 2 ≤ 1 / 64 := by nlinarith [norm_nonneg δ]
  have hprod : Real.pi ^ 2 / 2 * ‖δ‖ ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg Real.pi]
  have hM : 3 / 4 ≤ (1 / 3 : ℝ) * (Mcls 0 δ + Mcls 1 δ + Mcls 2 δ) := by
    linarith [h1 0, h1 1, h1 2]
  linarith

private lemma shellH_global_dualD4_lower :
    ∃ cP : ℝ, 0 < cP ∧ ∀ z : E4, cP * (Metric.infDist z dualD4) ^ 2 ≤ shellH z := by
  let Box : Set E4 := {x : E4 | ∀ i : Fin 4, (-1 : ℝ) ≤ x i ∧ x i ≤ 1}
  have hBox_comp : IsCompact Box := by
    have hcl : IsClosed Box := by
      have heq : Box = ⋂ i : Fin 4, (EuclideanSpace.proj i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
        ext x; simp [Box]
      rw [heq]
      exact isClosed_iInter fun i => isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
    have hbd : Bornology.IsBounded Box := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : E4)]
      refine ⟨2, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ 4 := by
        rw [norm_sq_E4]
        calc ∑ i : Fin 4, (x i) ^ 2 ≤ ∑ _i : Fin 4, (1 : ℝ) ^ 2 :=
              Finset.sum_le_sum fun i _ => by
                have hi := abs_le.mpr (hx i)
                nlinarith [sq_abs (x i), abs_nonneg (x i)]
          _ = 4 := by norm_num
      nlinarith [norm_nonneg x]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  let K : Set E4 := Box ∩ {z : E4 | 1 / 8 ≤ Metric.infDist z dualMinusD4}
  have hK_comp : IsCompact K :=
    hBox_comp.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt dualMinusD4))
  have hH_cont : Continuous shellH := admissible_continuous shellH_admissible
  have hmin_pos : ∃ c0 : ℝ, 0 < c0 ∧ ∀ z ∈ K, c0 ≤ shellH z := by
    by_cases hne : K.Nonempty
    · obtain ⟨z0, hz0_mem, hz0_min⟩ := hK_comp.exists_isMinOn hne hH_cont.continuousOn
      have hz0_pos : 0 < shellH z0 := by
        refine lt_of_le_of_ne (shellH_nonneg z0) (Ne.symm ?_)
        intro h0
        have hmem : z0 ∈ dualMinusD4 := (shellH_eq_zero_iff z0).mp h0
        have hinf0 : Metric.infDist z0 dualMinusD4 = 0 := Metric.infDist_zero_of_mem hmem
        have := hz0_mem.2; dsimp at this; linarith
      exact ⟨shellH z0, hz0_pos, fun z hz => hz0_min hz⟩
    · exact ⟨1, one_pos, fun z hz => absurd ⟨z, hz⟩ hne⟩
  obtain ⟨c0, hc0_pos, hc0⟩ := hmin_pos
  refine ⟨min c0 (Real.pi ^ 2 / 16), lt_min hc0_pos (by positivity), fun z => ?_⟩
  obtain ⟨p, hp_mem, hp_dist, hp_le1⟩ := exists_nearest_dualD4 z
  by_cases hnear : dist z p ≤ 1 / 8
  · by_cases hpD : p ∈ D4
    · have hH : 1 / 2 ≤ shellH z := by
        have hz : z = p + (z - p) := by abel
        rw [hz]
        exact shellH_near_D4_lower hpD (by rwa [← dist_eq_norm])
      have hmin_le : min c0 (Real.pi ^ 2 / 16) ≤ Real.pi ^ 2 / 16 := min_le_right _ _
      have hpi2 : Real.pi ^ 2 < 12 := by
        have hlt : Real.pi < 3.4 := lt_trans Real.pi_lt_d2 (by norm_num)
        nlinarith [Real.pi_pos]
      have hsq : (Metric.infDist z dualD4) ^ 2 ≤ 1 / 64 := by
        rw [← hp_dist]; nlinarith [dist_nonneg (x := z) (y := p)]
      have h1 : min c0 (Real.pi ^ 2 / 16) * (Metric.infDist z dualD4) ^ 2 ≤ 1 / 2 := by
        have hnn : 0 ≤ (Metric.infDist z dualD4) ^ 2 := sq_nonneg _
        nlinarith [min_le_right c0 (Real.pi ^ 2 / 16)]
      linarith
    · have hpM : p ∈ dualMinusD4 := ⟨hp_mem, hpD⟩
      have hH : Real.pi ^ 2 / 16 * ‖z - p‖ ^ 2 ≤ shellH z := by
        have hz : p + (z - p) = z := add_sub_cancel p z
        conv_rhs => rw [← hz]
        exact shellH_near_dualMinusD4_lower hpM (by rwa [← dist_eq_norm])
      rw [← dist_eq_norm, hp_dist] at hH
      have h1 := mul_le_mul_of_nonneg_right (min_le_right c0 (Real.pi ^ 2 / 16))
        (sq_nonneg (Metric.infDist z dualD4))
      linarith
  · push Not at hnear
    obtain ⟨v, hvD, hvbox⟩ := exists_D4_shift_in_box z
    have hinf_ge : 1 / 8 ≤ Metric.infDist (z - v) dualMinusD4 := by
      have he0_notD : stdBasis 0 ∉ D4 := fun hD => by
        obtain ⟨z', hz', hev⟩ := hD
        have hsum : ∑ i : Fin 4, z' i = 1 := by
          have h1 : ((∑ i : Fin 4, z' i : ℤ) : ℝ) = 1 := by
            rw [Int.cast_sum, Fin.sum_univ_four]
            have h0' := hz' 0; have h1' := hz' 1; have h2' := hz' 2; have h3' := hz' 3
            simp [stdBasis] at h0' h1' h2' h3'
            linarith
          exact_mod_cast h1
        rw [hsum] at hev; rcases hev with ⟨k, hk⟩; omega
      have hne : dualMinusD4.Nonempty := ⟨stdBasis 0, cosetP_mem_dualD4 1, he0_notD⟩
      refine (Metric.le_infDist hne).mpr fun q hq => ?_
      have hqv : q + v ∈ dualD4 := dualD4_add hq.1 (by
        obtain ⟨zv, hzv, _⟩ := hvD; exact Or.inl ⟨zv, hzv⟩)
      have hd : dist (z - v) q = dist z (q + v) := by
        rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
      rw [hd]
      have hge := Metric.infDist_le_dist_of_mem (x := z) hqv
      linarith
    have hzvK : z - v ∈ K := ⟨fun i => abs_le.mp (hvbox i), hinf_ge⟩
    have hH : c0 ≤ shellH z := by
      have hz : z = (z - v) + v := by abel
      rw [hz, shellH_periodic hvD]
      exact hc0 (z - v) hzvK
    have hsq1 : (Metric.infDist z dualD4) ^ 2 ≤ 1 := by
      rw [← hp_dist]; nlinarith [dist_nonneg (x := z) (y := p)]
    calc min c0 (Real.pi ^ 2 / 16) * (Metric.infDist z dualD4) ^ 2
        ≤ c0 * 1 := mul_le_mul (min_le_left _ _) hsq1 (sq_nonneg _) hc0_pos.le
      _ = c0 := mul_one _
      _ ≤ shellH z := hH

private lemma D0_ge_infDist_sq :
    ∃ cP : ℝ, 0 < cP ∧ ∀ x y : E4, cP * (Metric.infDist y dualD4) ^ 2 ≤ D0 x y := by
  obtain ⟨cP, hcP_pos, hcP⟩ := shellH_global_dualD4_lower
  refine ⟨cP, hcP_pos, fun x y => ?_⟩
  rw [D0_eq_sum_shellH]
  have hshift : ∀ j : Fin 4, Metric.infDist (y + cosetP j) dualD4 = Metric.infDist y dualD4 := by
    intro j
    have himg : (fun q => q + cosetP j) '' dualD4 = dualD4 := by
      ext q; constructor
      · rintro ⟨w, hw, rfl⟩; exact dualD4_add hw (cosetP_mem_dualD4 j)
      · intro hq; exact ⟨q - cosetP j, dualD4_sub hq (cosetP_mem_dualD4 j), sub_add_cancel _ _⟩
    have hne : dualD4.Nonempty := ⟨0, Or.inl ⟨fun _ => 0, fun _ => by simp⟩⟩
    apply le_antisymm
    · refine (Metric.le_infDist hne).mpr fun q hq => ?_
      have h1 : Metric.infDist (y + cosetP j) dualD4 ≤ dist (y + cosetP j) (q + cosetP j) :=
        Metric.infDist_le_dist_of_mem (dualD4_add hq (cosetP_mem_dualD4 j))
      simpa [dist_eq_norm] using h1
    · refine (Metric.le_infDist hne).mpr fun q hq => ?_
      have h1 : Metric.infDist y dualD4 ≤ dist y (q - cosetP j) :=
        Metric.infDist_le_dist_of_mem (dualD4_sub hq (cosetP_mem_dualD4 j))
      have hd : dist y (q - cosetP j) = dist (y + cosetP j) q := by
        rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
      rwa [hd] at h1
  calc cP * (Metric.infDist y dualD4) ^ 2
      = (∑ j : Fin 4, shellH (x + cosetP j)) * (cP * (Metric.infDist y dualD4) ^ 2) := by
        rw [sum_shellH_cosetP, one_mul]
    _ = ∑ j : Fin 4, shellH (x + cosetP j) * (cP * (Metric.infDist (y + cosetP j) dualD4) ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by rw [hshift j]
    _ ≤ ∑ j : Fin 4, shellH (x + cosetP j) * shellH (y + cosetP j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcP _) (shellH_nonneg _)

private lemma D0_small_implies_distinct_cosets :
    ∃ ε0 C0 : ℝ, 0 < ε0 ∧ 0 < C0 ∧
      ∀ x y : E4, D0 x y ≤ ε0 →
        ∃ p q : E4, p ∈ dualD4 ∧ q ∈ dualD4 ∧ p - q ∈ dualMinusD4 ∧
          dist x p ≤ C0 * Real.sqrt (D0 x y) ∧ dist y q ≤ C0 * Real.sqrt (D0 x y) := by
  obtain ⟨cP, hcP_pos, hcP⟩ := D0_ge_infDist_sq
  let ε0 : ℝ := min (cP / 64) (1 / 8)
  refine ⟨ε0, 1 / Real.sqrt cP, lt_min (by positivity) (by norm_num), by positivity, fun x y hxy => ?_⟩
  obtain ⟨p, hp_mem, hp_dist, _⟩ := exists_nearest_dualD4 x
  obtain ⟨q, hq_mem, hq_dist, _⟩ := exists_nearest_dualD4 y
  have hdx_sq : dist x p ^ 2 ≤ D0 x y / cP := by
    rw [le_div_iff₀ hcP_pos, hp_dist, mul_comm]
    rw [D0_comm]; exact hcP y x
  have hdy_sq : dist y q ^ 2 ≤ D0 x y / cP := by
    rw [le_div_iff₀ hcP_pos, hq_dist, mul_comm]
    exact hcP x y
  have hdx : dist x p ≤ (1 / Real.sqrt cP) * Real.sqrt (D0 x y) := by
    rw [one_div, inv_mul_eq_div, ← Real.sqrt_div (D0_nonneg x y)]
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt hdx_sq
  have hdy : dist y q ≤ (1 / Real.sqrt cP) * Real.sqrt (D0 x y) := by
    rw [one_div, inv_mul_eq_div, ← Real.sqrt_div (D0_nonneg x y)]
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt hdy_sq
  have hdx8 : dist x p ≤ 1 / 8 := by
    have h1 : D0 x y / cP ≤ 1 / 64 := by
      rw [div_le_iff₀ hcP_pos]
      have := hxy.trans (min_le_left _ _); linarith
    nlinarith [dist_nonneg (x := x) (y := p)]
  have hdy8 : dist y q ≤ 1 / 8 := by
    have h1 : D0 x y / cP ≤ 1 / 64 := by
      rw [div_le_iff₀ hcP_pos]
      have := hxy.trans (min_le_left _ _); linarith
    nlinarith [dist_nonneg (x := y) (y := q)]
  have hpq_notD : p - q ∉ D4 := by
    intro hD
    obtain ⟨j, hj⟩ := mem_dualD4_coset hp_mem
    have hpj : p + cosetP j ∈ D4 := by
      have h2 := two_smul_mem_D4 (cosetP_mem_dualD4 j)
      have heq : p + cosetP j = (p - cosetP j) + (2 : ℝ) • cosetP j := by module
      rw [heq]
      obtain ⟨z1, hz1, he1⟩ := hj; obtain ⟨z2, hz2, he2⟩ := h2
      refine ⟨fun i => z1 i + z2 i, fun i => by simp [hz1, hz2], ?_⟩
      rw [Finset.sum_add_distrib]
      rcases he1 with ⟨a, ha⟩; rcases he2 with ⟨b, hb⟩; exact ⟨a + b, by omega⟩
    have hqj : q + cosetP j ∈ D4 := by
      have heq : q + cosetP j = (p + cosetP j) - (p - q) := by abel
      rw [heq]; exact D4_sub_D4 hpj hD
    have hHx : 1 / 2 ≤ shellH (x + cosetP j) := by
      have heq : x + cosetP j = (p + cosetP j) + (x - p) := by abel
      rw [heq]; exact shellH_near_D4_lower hpj (by rwa [← dist_eq_norm])
    have hHy : 1 / 2 ≤ shellH (y + cosetP j) := by
      have heq : y + cosetP j = (q + cosetP j) + (y - q) := by abel
      rw [heq]; exact shellH_near_D4_lower hqj (by rwa [← dist_eq_norm])
    have hD0_ge : 1 / 4 ≤ D0 x y := by
      rw [D0_eq_sum_shellH]
      have hterm := Finset.single_le_sum (f := fun k : Fin 4 => shellH (x + cosetP k) * shellH (y + cosetP k))
        (fun k _ => mul_nonneg (shellH_nonneg _) (shellH_nonneg _)) (Finset.mem_univ j)
      nlinarith
    have hD0_le : D0 x y ≤ 1 / 8 := hxy.trans (min_le_right _ _)
    linarith
  exact ⟨p, q, hp_mem, hq_mem, ⟨dualD4_sub hp_mem hq_mem, hpq_notD⟩, hdx, hdy⟩

/-! ## 4. Bounded-`x` Estimate `(B)`: `‖x‖ ≤ M₀ → Bfun r x ≥ symWorstL r` for Small `r` -/

private lemma symWorstL_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4) :
    Real.pi ^ 2 / 16 * r ^ 2 ≤ symWorstL r ∧ symWorstL r ≤ Real.pi ^ 2 / 4 * r ^ 2 := by
  rw [symWorstL_eq_shellH]
  have h1 : (1 + r) • stdBasis 0 = stdBasis 0 + r • stdBasis 0 := by rw [add_smul, one_smul]
  rw [h1]
  have hnorm : ‖r • stdBasis 0‖ = r := by
    rw [norm_smul, norm_stdBasis, mul_one, Real.norm_of_nonneg hr0]
  constructor
  · by_cases hr8 : r ≤ 1 / 8
    · simpa [hnorm] using shellH_near_e0_lower8 (δ := r • stdBasis 0) (by rwa [hnorm])
    · push Not at hr8
      -- For `1/8 < r ≤ 1/4`: directly from `symWorstL r = (3 + cos²(πr) - 4 cos(πr)) / 8 = (1 - cos(πr)) * (3 - cos(πr)) / 8`
      rw [← h1, ← symWorstL_eq_shellH]
      unfold symWorstL
      have hfac : (3 + Real.cos (Real.pi * r) ^ 2 - 4 * Real.cos (Real.pi * r)) / 8 =
          (1 - Real.cos (Real.pi * r)) * (3 - Real.cos (Real.pi * r)) / 8 := by ring
      rw [hfac]
      -- `1 - cos(πr) = 2 sin²(πr/2)` and `πr/2 ∈ (0, π/8] ⊂ (0, 1/2]` where `sin t ≥ 3/4 * t`!
      have hsin : 3 / 8 * (Real.pi * r) ≤ Real.sin (Real.pi * r / 2) := by
        have hlt : Real.pi * r / 2 ≤ 1 / 2 := by
          have := Real.pi_lt_four; nlinarith
        have hnn : 0 ≤ Real.pi * r / 2 := by positivity
        have h3 := abs_cosRem_deriv_le (Real.pi * r / 2)
        have hpos : 0 ≤ Real.pi * r / 2 - Real.sin (Real.pi * r / 2) := by
          have := Real.sin_le hnn; linarith
        rw [show -Real.sin (Real.pi * r / 2) + Real.pi * r / 2 =
          Real.pi * r / 2 - Real.sin (Real.pi * r / 2) by ring,
          abs_of_nonneg hpos, abs_of_nonneg hnn] at h3
        have hsq : (Real.pi * r / 2) ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith [sq_nonneg (Real.pi * r / 2)]
      have h1mc : Real.pi ^ 2 * r ^ 2 / 4 ≤ 1 - Real.cos (Real.pi * r) := by
        have h := Real.cos_two_mul' (Real.pi * r / 2)
        have hst := Real.sin_sq_add_cos_sq (Real.pi * r / 2)
        have h2 : 2 * (Real.pi * r / 2) = Real.pi * r := by ring
        rw [h2] at h
        have hsq : (3 / 8 * (Real.pi * r)) ^ 2 ≤ Real.sin (Real.pi * r / 2) ^ 2 := by
          nlinarith [show 0 ≤ 3 / 8 * (Real.pi * r) by positivity]
        nlinarith
      have h3mc : 2 ≤ 3 - Real.cos (Real.pi * r) := by linarith [Real.cos_le_one (Real.pi * r)]
      have h1mc_nn : 0 ≤ 1 - Real.cos (Real.pi * r) := by linarith [Real.cos_le_one (Real.pi * r)]
      have hmul := mul_le_mul h1mc h3mc (by norm_num) h1mc_nn
      linarith
  · rw [← h1, ← symWorstL_eq_shellH]
    unfold symWorstL
    have hfac : (3 + Real.cos (Real.pi * r) ^ 2 - 4 * Real.cos (Real.pi * r)) / 8 =
        (1 - Real.cos (Real.pi * r)) * (3 - Real.cos (Real.pi * r)) / 8 := by ring
    rw [hfac]
    have h1mc : 1 - Real.cos (Real.pi * r) ≤ (Real.pi * r) ^ 2 / 2 := one_sub_cos_le_half_sq' _
    have h1mc_nn : 0 ≤ 1 - Real.cos (Real.pi * r) := by linarith [Real.cos_le_one (Real.pi * r)]
    have h3mc : 3 - Real.cos (Real.pi * r) ≤ 4 := by linarith [Real.neg_one_le_cos (Real.pi * r)]
    nlinarith

private lemma shellSymmetry_preserves_D0 {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsShellSymmetry g) (x y : E4) :
    D0 (g x) (g y) = D0 x y := by
  -- `g` preserves `shellH` and permutes the 4 cosets `dualD4 / D4`!
  -- Actually `g` maps `dualD4` to `dualD4` (since `dualD4 = ℤ-span of shellU`) and `D4` to `D4` (even squared norms)!
  -- Even simpler: prove `g '' dualMinusD4 = dualMinusD4` via `shellH_eq_zero_iff` and `shellH_comp_sym`!
  -- Then `g` preserves `D4 = {v | ∀ x, shellH (x + v) = shellH x}`? Wait: check `shellH (g x + g (cosetP j)) = shellH (x + cosetP j)`!
  have hcos_mem : ∀ j : Fin 4, g (cosetP j) ∈ dualD4 := by
    intro j
    fin_cases j
    · simp [cosetP]; exact Or.inl ⟨fun _ => 0, fun _ => by simp⟩
    · have h1 : cosetP 1 ∈ shellU := by
        have : cosetP 1 = signedAxisVec 0 true := by simp [cosetP, signedAxisVec, boolSign]
        rw [this, shellU_eq_union]; exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(0, true), Finset.mem_univ _, rfl⟩)
      have h2 : g (cosetP 1) ∈ (shellU : Set E4) := by rw [← hg]; exact ⟨_, h1, rfl⟩
      exact mem_dualD4_of_mem_shellU h2
    · have h1 : cosetP 2 ∈ shellU := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨fun _ => true, Finset.mem_univ _, rfl⟩)
      have h2 : g (cosetP 2) ∈ (shellU : Set E4) := by rw [← hg]; exact ⟨_, h1, rfl⟩
      exact mem_dualD4_of_mem_shellU h2
    · have h1 : cosetP 3 ∈ shellU := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨![true, true, true, false], Finset.mem_univ _, rfl⟩)
      have h2 : g (cosetP 3) ∈ (shellU : Set E4) := by rw [← hg]; exact ⟨_, h1, rfl⟩
      exact mem_dualD4_of_mem_shellU h2
  have hcos_idx : ∀ j : Fin 4, ∃ k : Fin 4, g (cosetP j) - cosetP k ∈ D4 :=
    fun j => mem_dualD4_coset (hcos_mem j)
  choose σ hσ using hcos_idx
  have hσ_inj : Function.Injective σ := by
    intro j₁ j₂ heq
    by_contra hne
    have hdiff_D : g (cosetP j₁ - cosetP j₂) ∈ D4 := by
      have h1 : g (cosetP j₁ - cosetP j₂) = (g (cosetP j₁) - cosetP (σ j₁)) -
          (g (cosetP j₂) - cosetP (σ j₂)) := by rw [heq, map_sub]; abel
      rw [h1]; exact D4_sub_D4 (hσ j₁) (hσ j₂)
    -- `shellH (g (cosetP j₁ - cosetP j₂)) = 1`, yet `cosetP j₁ - cosetP j₂ ∈ dualMinusD4` so `shellH = 0`!
    have hH1 : shellH (g (cosetP j₁ - cosetP j₂)) = 1 := by
      have h := shellH_periodic hdiff_D 0
      rw [zero_add] at h
      rw [h, shellH, shellM]
      simp [Finset.sum_const, shellU_card]
      norm_num
    rw [shellH_comp_sym hg] at hH1
    have hH0 : shellH (cosetP j₁ - cosetP j₂) = 0 := by
      rw [shellH_eq_zero_iff]
      refine ⟨dualD4_sub (cosetP_mem_dualD4 j₁) (cosetP_mem_dualD4 j₂), fun hD => ?_⟩
      obtain ⟨z, hz, hev⟩ := hD
      have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3
      have hnot_half : ∀ a : ℤ, (a : ℝ) ≠ 1 / 2 ∧ (a : ℝ) ≠ -(1 / 2) := fun a => by
        constructor <;> intro heq
        · have : ((2 * a : ℤ) : ℝ) = 1 := by push_cast; linarith
          have hi : 2 * a = 1 := by exact_mod_cast this
          omega
        · have : ((2 * a : ℤ) : ℝ) = -1 := by push_cast; linarith
          have hi : 2 * a = -1 := by exact_mod_cast this
          omega
      have hodd_sum : ∑ k : Fin 4, z k ≠ 1 ∧ ∑ k : Fin 4, z k ≠ -1 := by
        rcases hev with ⟨m, hm⟩; omega
      fin_cases j₁ <;> fin_cases j₂
      all_goals first
        | exact absurd rfl hne
        | (simp only [cosetP, PiLp.sub_apply, stdBasis, halfSignVec, boolSign, PiLp.zero_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
            Bool.false_eq_true, Fin.isValue, show (1 : Fin 4) ≠ 0 by decide,
            show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide] at h0 h1 h2 h3
           first
             | exact (hnot_half (z 0)).1 (by linarith)
             | exact (hnot_half (z 0)).2 (by linarith)
             | (have hs : ((∑ k : Fin 4, z k : ℤ) : ℝ) = 1 := by rw [Int.cast_sum, Fin.sum_univ_four]; linarith
                exact hodd_sum.1 (by exact_mod_cast hs))
             | (have hs : ((∑ k : Fin 4, z k : ℤ) : ℝ) = -1 := by rw [Int.cast_sum, Fin.sum_univ_four]; linarith
                exact hodd_sum.2 (by exact_mod_cast hs)))
    linarith
  have hσ_bij : Function.Bijective σ := (Finite.injective_iff_bijective).mp hσ_inj
  rw [D0_eq_sum_shellH, D0_eq_sum_shellH]
  symm
  refine Finset.sum_bij (fun j _ => σ j) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => hσ_inj h)
    (fun k _ => by obtain ⟨j, rfl⟩ := hσ_bij.2 k; exact ⟨j, Finset.mem_univ _, rfl⟩) ?_
  intro j _
  have hterm : ∀ z : E4, shellH (z + cosetP j) = shellH (g z + cosetP (σ j)) := fun z => by
    rw [← shellH_comp_sym hg (z + cosetP j), map_add]
    have hsh : g z + g (cosetP j) = (g z + cosetP (σ j)) + (g (cosetP j) - cosetP (σ j)) := by abel
    rw [hsh, shellH_periodic (hσ j)]
  rw [hterm x, hterm y]

private lemma local_min_Bfun_near_e0 :
    ∃ (c_loc r_loc : ℝ), 0 < c_loc ∧ 0 < r_loc ∧ r_loc ≤ 1 / 8 ∧
      ∀ r : ℝ, 0 < r → r ≤ r_loc →
        ∀ δ : E4, ‖δ‖ ≤ c_loc → symWorstL r ≤ Bfun r (stdBasis 0 + δ) := by
  -- Use 1D convexity along `t ↦ Bfun r (e₀ + t • δ)`!
  -- `f'(0) = 0` identically, and `f''(t) ≥ (π² / 8) ‖δ‖² ≥ 0` for `‖δ‖ ≤ c_loc`, `r ≤ r_loc`!
  refine ⟨1 / 64, 1 / 64, by norm_num, by norm_num, by norm_num, fun r hr0 hr1 δ hδ => ?_⟩
  let f (t : ℝ) : ℝ := Bfun r (stdBasis 0 + t • δ)
  -- Express `Mcls i (stdBasis 0 + t • δ)` and derivatives cleanly
  let α (u : E4) : ℝ := 2 * Real.pi * ⟪stdBasis 0, u⟫_ℝ
  let β (u : E4) : ℝ := 2 * Real.pi * ⟪δ, u⟫_ℝ
  let cU (i : Fin 3) (t : ℝ) : ℝ := Mcls i (t • δ)
  let cU' (i : Fin 3) (t : ℝ) : ℝ :=
    -(1 / 8 : ℝ) * ∑ u ∈ Ucls i, β u * Real.sin (t * β u)
  let cU'' (i : Fin 3) (t : ℝ) : ℝ :=
    -(1 / 8 : ℝ) * ∑ u ∈ Ucls i, β u ^ 2 * Real.cos (t * β u)
  have hcU_d1 : ∀ (i : Fin 3) (t : ℝ), HasDerivAt (cU i) (cU' i t) t := by
    intro i t
    unfold cU Mcls cU'
    have hsum : HasDerivAt (fun s => ∑ u ∈ Ucls i, Real.cos (2 * Real.pi * ⟪s • δ, u⟫_ℝ))
        (∑ u ∈ Ucls i, -(β u * Real.sin (t * β u))) t := by
      refine HasDerivAt.fun_sum fun u _ => ?_
      have harg : (fun s => Real.cos (2 * Real.pi * ⟪s • δ, u⟫_ℝ)) = fun s => Real.cos (s * β u) := by
        ext s; congr 1; rw [inner_smul_left]; simp [β]; ring
      rw [harg]
      have hd := (Real.hasDerivAt_cos (t * β u)).comp t ((hasDerivAt_id t).mul_const (β u))
      exact hd.congr_deriv (by ring)
    have hmul := hsum.const_mul (1 / 8 : ℝ)
    exact hmul.congr_deriv (by rw [Finset.sum_neg_distrib]; ring)
  have hcU_d2 : ∀ (i : Fin 3) (t : ℝ), HasDerivAt (cU' i) (cU'' i t) t := by
    intro i t
    unfold cU' cU''
    have hsum : HasDerivAt (fun s => ∑ u ∈ Ucls i, β u * Real.sin (s * β u))
        (∑ u ∈ Ucls i, β u ^ 2 * Real.cos (t * β u)) t := by
      refine HasDerivAt.fun_sum fun u _ => ?_
      have hd := ((Real.hasDerivAt_sin (t * β u)).comp t
        ((hasDerivAt_id t).mul_const (β u))).const_mul (β u)
      exact hd.congr_deriv (by ring)
    exact hsum.const_mul (-(1 / 8 : ℝ))
  let gU (i : Fin 3) (t : ℝ) : ℝ := Mcls i (r • (stdBasis 0 + t • δ))
  let gU' (i : Fin 3) (t : ℝ) : ℝ :=
    -(1 / 8 : ℝ) * ∑ u ∈ Ucls i, (r * β u) * Real.sin (r * α u + t * (r * β u))
  let gU'' (i : Fin 3) (t : ℝ) : ℝ :=
    -(1 / 8 : ℝ) * ∑ u ∈ Ucls i, (r * β u) ^ 2 * Real.cos (r * α u + t * (r * β u))
  have hgU_d1 : ∀ (i : Fin 3) (t : ℝ), HasDerivAt (gU i) (gU' i t) t := by
    intro i t
    unfold gU Mcls gU'
    have hsum : HasDerivAt (fun s => ∑ u ∈ Ucls i, Real.cos (2 * Real.pi * ⟪r • (stdBasis 0 + s • δ), u⟫_ℝ))
        (∑ u ∈ Ucls i, -((r * β u) * Real.sin (r * α u + t * (r * β u)))) t := by
      refine HasDerivAt.fun_sum fun u _ => ?_
      have harg : (fun s => Real.cos (2 * Real.pi * ⟪r • (stdBasis 0 + s • δ), u⟫_ℝ)) =
          fun s => Real.cos (r * α u + s * (r * β u)) := by
        ext s; congr 1; rw [inner_smul_left, inner_add_left, inner_smul_left]; simp [α, β]; ring
      rw [harg]
      have hd := (Real.hasDerivAt_cos (r * α u + t * (r * β u))).comp t
        (hasDerivAt_const t (r * α u) |>.add ((hasDerivAt_id t).mul_const (r * β u)))
      exact hd.congr_deriv (by ring)
    have hmul := hsum.const_mul (1 / 8 : ℝ)
    exact hmul.congr_deriv (by rw [Finset.sum_neg_distrib]; ring)
  have hgU_d2 : ∀ (i : Fin 3) (t : ℝ), HasDerivAt (gU' i) (gU'' i t) t := by
    intro i t
    unfold gU' gU''
    have hsum : HasDerivAt (fun s => ∑ u ∈ Ucls i, (r * β u) * Real.sin (r * α u + s * (r * β u)))
        (∑ u ∈ Ucls i, (r * β u) ^ 2 * Real.cos (r * α u + t * (r * β u))) t := by
      refine HasDerivAt.fun_sum fun u _ => ?_
      have hd := ((Real.hasDerivAt_sin (r * α u + t * (r * β u))).comp t
        (hasDerivAt_const t (r * α u) |>.add ((hasDerivAt_id t).mul_const (r * β u)))).const_mul (r * β u)
      exact hd.congr_deriv (by ring)
    exact hsum.const_mul (-(1 / 8 : ℝ))
  let hU (t : ℝ) : ℝ := shellH ((1 - r) • (stdBasis 0 + t • δ))
  let hU' (t : ℝ) : ℝ :=
    -(1 / 32 : ℝ) * ∑ u ∈ shellU, ((1 - r) * β u) * Real.sin ((1 - r) * α u + t * ((1 - r) * β u))
  let hU'' (t : ℝ) : ℝ :=
    -(1 / 32 : ℝ) * ∑ u ∈ shellU, ((1 - r) * β u) ^ 2 * Real.cos ((1 - r) * α u + t * ((1 - r) * β u))
  have hhU_d1 : ∀ t : ℝ, HasDerivAt hU (hU' t) t := by
    intro t
    unfold hU shellH shellM hU'
    have hsum : HasDerivAt (fun s => ∑ u ∈ shellU, Real.cos (2 * Real.pi * ⟪(1 - r) • (stdBasis 0 + s • δ), u⟫_ℝ))
        (∑ u ∈ shellU, -(((1 - r) * β u) * Real.sin ((1 - r) * α u + t * ((1 - r) * β u)))) t := by
      refine HasDerivAt.fun_sum fun u _ => ?_
      have harg : (fun s => Real.cos (2 * Real.pi * ⟪(1 - r) • (stdBasis 0 + s • δ), u⟫_ℝ)) =
          fun s => Real.cos ((1 - r) * α u + s * ((1 - r) * β u)) := by
        ext s; congr 1; rw [inner_smul_left, inner_add_left, inner_smul_left]; simp [α, β]; ring
      rw [harg]
      have hd := (Real.hasDerivAt_cos ((1 - r) * α u + t * ((1 - r) * β u))).comp t
        (hasDerivAt_const t ((1 - r) * α u) |>.add ((hasDerivAt_id t).mul_const ((1 - r) * β u)))
      exact hd.congr_deriv (by ring)
    have h1 := ((hsum.const_mul (1 / 24 : ℝ)).const_mul 3).const_add 1 |>.div_const 4
    exact h1.congr_deriv (by rw [Finset.sum_neg_distrib]; ring)
  have hhU_d2 : ∀ t : ℝ, HasDerivAt hU' (hU'' t) t := by
    intro t
    unfold hU' hU''
    have hsum : HasDerivAt (fun s => ∑ u ∈ shellU, ((1 - r) * β u) * Real.sin ((1 - r) * α u + s * ((1 - r) * β u)))
        (∑ u ∈ shellU, ((1 - r) * β u) ^ 2 * Real.cos ((1 - r) * α u + t * ((1 - r) * β u))) t := by
      refine HasDerivAt.fun_sum fun u _ => ?_
      have hd := ((Real.hasDerivAt_sin ((1 - r) * α u + t * ((1 - r) * β u))).comp t
        (hasDerivAt_const t ((1 - r) * α u) |>.add ((hasDerivAt_id t).mul_const ((1 - r) * β u)))).const_mul ((1 - r) * β u)
      exact hd.congr_deriv (by ring)
    exact hsum.const_mul (-(1 / 32 : ℝ))
  -- Rewrite `f t` in terms of `cU`, `gU`, `hU`
  have hf_eq : ∀ t : ℝ, f t =
      (1 - r) * ((1 + cU 0 t * gU 0 t - cU 1 t * gU 1 t - cU 2 t * gU 2 t) / 4) + r * hU t := by
    intro t
    unfold f Bfun D0 pairT cU gU hU
    have hsh : stdBasis 0 + t • δ = t • δ + cosetP 1 := by simp [cosetP, add_comm]
    rw [hsh, Mcls_add_cosetP, Mcls_add_cosetP, Mcls_add_cosetP]
    simp only [charChi]; ring
  let f' (t : ℝ) : ℝ :=
    (1 - r) / 4 * ((cU' 0 t * gU 0 t + cU 0 t * gU' 0 t) -
      (cU' 1 t * gU 1 t + cU 1 t * gU' 1 t) -
      (cU' 2 t * gU 2 t + cU 2 t * gU' 2 t)) + r * hU' t
  let f'' (t : ℝ) : ℝ :=
    (1 - r) / 4 * ((cU'' 0 t * gU 0 t + 2 * cU' 0 t * gU' 0 t + cU 0 t * gU'' 0 t) -
      (cU'' 1 t * gU 1 t + 2 * cU' 1 t * gU' 1 t + cU 1 t * gU'' 1 t) -
      (cU'' 2 t * gU 2 t + 2 * cU' 2 t * gU' 2 t + cU 2 t * gU'' 2 t)) + r * hU'' t
  have hf_d1 : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    rw [show f = fun s => (1 - r) * ((1 + cU 0 s * gU 0 s - cU 1 s * gU 1 s - cU 2 s * gU 2 s) / 4) +
        r * hU s from funext hf_eq]
    have h0 := (hcU_d1 0 t).mul (hgU_d1 0 t)
    have h1 := (hcU_d1 1 t).mul (hgU_d1 1 t)
    have h2 := (hcU_d1 2 t).mul (hgU_d1 2 t)
    have hd := ((((hasDerivAt_const t (1 : ℝ)).add h0).sub h1).sub h2 |>.div_const 4 |>.const_mul (1 - r)).add
      ((hhU_d1 t).const_mul r)
    convert hd using 1; dsimp [f']; ring
  have hf_d2 : ∀ t : ℝ, HasDerivAt f' (f'' t) t := by
    intro t
    have hterm : ∀ i : Fin 3, HasDerivAt (fun s => cU' i s * gU i s + cU i s * gU' i s)
        (cU'' i t * gU i t + 2 * cU' i t * gU' i t + cU i t * gU'' i t) t := fun i => by
      have ha := (hcU_d2 i t).mul (hgU_d1 i t)
      have hb := (hcU_d1 i t).mul (hgU_d2 i t)
      convert ha.add hb using 1; ring
    have hd := (((hterm 0).sub (hterm 1)).sub (hterm 2) |>.const_mul ((1 - r) / 4)).add
      ((hhU_d2 t).const_mul r)
    convert hd using 1
  -- Check `f' 0 = 0`!
  have hf'0 : f' 0 = 0 := by
    have hc0 : ∀ i : Fin 3, cU i 0 = 1 := fun i => by simp [cU, Mcls_zero]
    have hc'0 : ∀ i : Fin 3, cU' i 0 = 0 := fun i => by simp [cU']
    dsimp [f']
    simp only [hc0, hc'0, zero_mul, zero_add, one_mul]
    -- Need `(1 - r) / 4 * (gU' 0 0 - gU' 1 0 - gU' 2 0) + r * hU' 0 = 0`!
    -- For every `u ∈ Ucls i`, `sin((1 - r) * α u) = -charChi i 1 * sin(r * α u)`!
    have hsin_rel : ∀ (i : Fin 3) (u : E4), u ∈ Ucls i →
        Real.sin ((1 - r) * α u) = -charChi i 1 * Real.sin (r * α u) := by
      intro i u hu
      have harg : (1 - r) * α u = α u - r * α u := by ring
      rw [harg, Real.sin_sub]
      -- `α u = 2π ⟪e₀, u⟫`: `0, ±2π` on `Ucls 0` (`cos = 1, sin = 0`), `±π` on `Ucls 1, 2` (`cos = -1, sin = 0`)!
      have hcs : Real.sin (α u) = 0 ∧ Real.cos (α u) = charChi i 1 := by
        fin_cases i
        · dsimp [Ucls, shellAxes] at hu; rw [Finset.mem_image] at hu
          obtain ⟨⟨k, s⟩, _, rfl⟩ := hu
          dsimp [α]; rw [inner_signedAxisVec]
          by_cases hk : k = 0
          · subst hk; cases s <;> simp [stdBasis, boolSign, charChi]
          · simp [stdBasis, hk, charChi]
        · dsimp [Ucls, halfSignEven] at hu; rw [Finset.mem_image] at hu
          obtain ⟨ε, _, rfl⟩ := hu
          dsimp [α]; rw [inner_halfSignVec]
          have hs : (∑ k : Fin 4, boolSign (ε k) * (stdBasis 0) k) = boolSign (ε 0) := by
            rw [Finset.sum_eq_single 0]
            · simp [stdBasis]
            · intro k _ hk; simp [stdBasis, hk]
            · intro h; exact absurd (Finset.mem_univ 0) h
          rw [hs]
          have h2p : 2 * Real.pi * (2⁻¹ : ℝ) = Real.pi := by ring
          have h2pn : 2 * Real.pi * -(2⁻¹ : ℝ) = -Real.pi := by ring
          cases ε 0 <;> simp [boolSign, charChi, h2p, h2pn]
        · dsimp [Ucls, halfSignOdd] at hu; rw [Finset.mem_image] at hu
          obtain ⟨ε, _, rfl⟩ := hu
          dsimp [α]; rw [inner_halfSignVec]
          have hs : (∑ k : Fin 4, boolSign (ε k) * (stdBasis 0) k) = boolSign (ε 0) := by
            rw [Finset.sum_eq_single 0]
            · simp [stdBasis]
            · intro k _ hk; simp [stdBasis, hk]
            · intro h; exact absurd (Finset.mem_univ 0) h
          rw [hs]
          have h2p : 2 * Real.pi * (2⁻¹ : ℝ) = Real.pi := by ring
          have h2pn : 2 * Real.pi * -(2⁻¹ : ℝ) = -Real.pi := by ring
          cases ε 0 <;> simp [boolSign, charChi, h2p, h2pn]
      rw [hcs.1, hcs.2]; ring
    dsimp [gU', hU']
    simp only [zero_mul, add_zero]
    rw [sum_shellU_eq_sum_Ucls, Fin.sum_univ_three]
    have hrew : ∀ i : Fin 3,
        ∑ u ∈ Ucls i, (1 - r) * β u * Real.sin ((1 - r) * α u) =
        -charChi i 1 * (1 - r) * ∑ u ∈ Ucls i, β u * Real.sin (r * α u) := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hsin_rel i u hu]; ring
    rw [hrew 0, hrew 1, hrew 2]
    have hpull : ∀ i : Fin 3,
        ∑ u ∈ Ucls i, r * β u * Real.sin (r * α u) =
        r * ∑ u ∈ Ucls i, β u * Real.sin (r * α u) := fun i => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull 0, hpull 1, hpull 2]
    simp only [charChi]; ring
  -- Bound `f'' t ≥ 0` on `t ∈ [0, 1]`!
  have hf''_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f'' t := by
    intro t ht
    have hβ_le : ∀ u ∈ shellU, |β u| ≤ 2 * Real.pi * ‖δ‖ := by
      intro u hu
      dsimp [β]; rw [abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |⟪δ, u⟫_ℝ| ≤ ‖δ‖ * ‖u‖ := abs_real_inner_le_norm δ u
        _ = ‖δ‖ := by rw [norm_eq_one_of_mem_shellU hu, mul_one]
    have hβ_sum : ∀ i : Fin 3, ∑ u ∈ Ucls i, β u ^ 2 = 8 * Real.pi ^ 2 * ‖δ‖ ^ 2 := fun i => by
      have h1 : ∀ u ∈ Ucls i, β u ^ 2 = 4 * Real.pi ^ 2 * ⟪δ, u⟫_ℝ ^ 2 := fun _ _ => by dsimp [β]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_sq_inner_Ucls]; ring
    -- Bound `cU'' i t`: close to `-π² ‖δ‖²`!
    have hc''_close : ∀ i : Fin 3,
        |cU'' i t - (-(Real.pi ^ 2 * ‖δ‖ ^ 2))| ≤ 2 * Real.pi ^ 4 * ‖δ‖ ^ 4 := by
      intro i
      have heq : cU'' i t - (-(Real.pi ^ 2 * ‖δ‖ ^ 2)) =
          (1 / 8 : ℝ) * ∑ u ∈ Ucls i, β u ^ 2 * (1 - Real.cos (t * β u)) := by
        dsimp [cU'']
        have hsum : (1 / 8 : ℝ) * ∑ u ∈ Ucls i, β u ^ 2 = Real.pi ^ 2 * ‖δ‖ ^ 2 := by
          rw [hβ_sum i]; ring
        rw [← hsum]
        have hsub : ∑ u ∈ Ucls i, β u ^ 2 * (1 - Real.cos (t * β u)) =
            (∑ u ∈ Ucls i, β u ^ 2) - ∑ u ∈ Ucls i, β u ^ 2 * Real.cos (t * β u) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hsub]; ring
      rw [heq, abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ =>
        mul_nonneg (sq_nonneg _) (by linarith [Real.cos_le_one (t * β u)])))]
      calc (1 / 8 : ℝ) * ∑ u ∈ Ucls i, β u ^ 2 * (1 - Real.cos (t * β u))
          ≤ (1 / 8 : ℝ) * ∑ u ∈ Ucls i, β u ^ 2 * ((t * β u) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ =>
              mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq' _) (sq_nonneg _)) (by positivity)
        _ ≤ (1 / 8 : ℝ) * ∑ u ∈ Ucls i, β u ^ 2 * ((2 * Real.pi * ‖δ‖) ^ 2 / 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu =>
              mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by positivity)
            have ht1 : |t * β u| ≤ 2 * Real.pi * ‖δ‖ := by
              rw [abs_mul, abs_of_nonneg ht.1]
              calc t * |β u| ≤ 1 * (2 * Real.pi * ‖δ‖) :=
                    mul_le_mul ht.2 (hβ_le u (Ucls_subset_shellU i hu)) (abs_nonneg _) zero_le_one
                _ = 2 * Real.pi * ‖δ‖ := one_mul _
            have hsq : (t * β u) ^ 2 ≤ (2 * Real.pi * ‖δ‖) ^ 2 := by
              nlinarith [sq_abs (t * β u), abs_nonneg (t * β u)]
            linarith
        _ = 2 * Real.pi ^ 4 * ‖δ‖ ^ 4 := by
            rw [← Finset.sum_mul, hβ_sum i]; ring
    -- Bound `gU i t`: close to `1` (`|gU i t - 1| ≤ 8 * π² * r²`)
    have hg_close : ∀ i : Fin 3, |gU i t - 1| ≤ 2 * Real.pi ^ 2 * r ^ 2 := by
      intro i
      dsimp [gU]
      have hnorm_y : ‖r • (stdBasis 0 + t • δ)‖ ≤ 2 * r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le]
        have h1 : ‖stdBasis 0 + t • δ‖ ≤ 2 := by
          calc ‖stdBasis 0 + t • δ‖ ≤ ‖stdBasis 0‖ + ‖t • δ‖ := norm_add_le _ _
            _ = 1 + t * ‖δ‖ := by rw [norm_stdBasis, norm_smul, Real.norm_of_nonneg ht.1]
            _ ≤ 2 := by nlinarith [ht.1, ht.2, norm_nonneg δ]
        nlinarith
      have h1 : |Mcls i (r • (stdBasis 0 + t • δ)) - 1| ≤
          Real.pi ^ 2 / 2 * ‖r • (stdBasis 0 + t • δ)‖ ^ 2 := by
        unfold Mcls
        have heq : (1 / 8 : ℝ) * ∑ u ∈ Ucls i, Real.cos (2 * Real.pi * ⟪r • (stdBasis 0 + t • δ), u⟫_ℝ) - 1 =
            -((1 / 8 : ℝ) * ∑ u ∈ Ucls i, (1 - Real.cos (2 * Real.pi * ⟪r • (stdBasis 0 + t • δ), u⟫_ℝ))) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Ucls_card, nsmul_eq_mul, mul_one]; ring
        rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun u _ => by linarith [Real.cos_le_one (2 * Real.pi * ⟪r • (stdBasis 0 + t • δ), u⟫_ℝ)]))]
        calc (1 / 8 : ℝ) * ∑ u ∈ Ucls i, (1 - Real.cos (2 * Real.pi * ⟪r • (stdBasis 0 + t • δ), u⟫_ℝ))
            ≤ (1 / 8 : ℝ) * ∑ u ∈ Ucls i, ((2 * Real.pi * ⟪r • (stdBasis 0 + t • δ), u⟫_ℝ) ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => one_sub_cos_le_half_sq' _) (by positivity)
          _ = Real.pi ^ 2 / 2 * ‖r • (stdBasis 0 + t • δ)‖ ^ 2 := by
              have hrew : ∀ u ∈ Ucls i, (2 * Real.pi * ⟪r • (stdBasis 0 + t • δ), u⟫_ℝ) ^ 2 / 2 =
                  2 * Real.pi ^ 2 * ⟪r • (stdBasis 0 + t • δ), u⟫_ℝ ^ 2 := fun _ _ => by ring
              rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, sum_sq_inner_Ucls]; ring
      have hsq : ‖r • (stdBasis 0 + t • δ)‖ ^ 2 ≤ 4 * r ^ 2 := by
        nlinarith [norm_nonneg (r • (stdBasis 0 + t • δ))]
      have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ Real.pi ^ 2 / 2 by positivity)
      linarith
    -- Coarse bounds on `cU'`, `gU'`, `gU''`, `hU''`:
    have hc'_bd : ∀ i : Fin 3, |cU' i t| ≤ 2 * Real.pi * ‖δ‖ := fun i => by
      dsimp [cU']
      rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
      calc (1 / 8 : ℝ) * |∑ u ∈ Ucls i, β u * Real.sin (t * β u)|
          ≤ (1 / 8 : ℝ) * ∑ u ∈ Ucls i, |β u * Real.sin (t * β u)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / 8 : ℝ) * ∑ _u ∈ Ucls i, (2 * Real.pi * ‖δ‖) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => ?_) (by positivity)
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans
              (by rw [mul_one]; exact hβ_le u (Ucls_subset_shellU i hu))
        _ = 2 * Real.pi * ‖δ‖ := by rw [Finset.sum_const, Ucls_card, nsmul_eq_mul]; ring
    have hg'_bd : ∀ i : Fin 3, |gU' i t| ≤ 2 * Real.pi * r * ‖δ‖ := fun i => by
      dsimp [gU']
      rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
      calc (1 / 8 : ℝ) * |∑ u ∈ Ucls i, r * β u * Real.sin (r * α u + t * (r * β u))|
          ≤ (1 / 8 : ℝ) * ∑ u ∈ Ucls i, |r * β u * Real.sin (r * α u + t * (r * β u))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / 8 : ℝ) * ∑ _u ∈ Ucls i, (2 * Real.pi * r * ‖δ‖) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => ?_) (by positivity)
            rw [abs_mul, abs_mul, abs_of_nonneg hr0.le]
            calc r * |β u| * |Real.sin _| ≤ r * (2 * Real.pi * ‖δ‖) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hβ_le u (Ucls_subset_shellU i hu)) hr0.le)
                    (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
              _ = 2 * Real.pi * r * ‖δ‖ := by ring
        _ = 2 * Real.pi * r * ‖δ‖ := by rw [Finset.sum_const, Ucls_card, nsmul_eq_mul]; ring
    have hg''_bd : ∀ i : Fin 3, |gU'' i t| ≤ Real.pi ^ 2 * r ^ 2 * ‖δ‖ ^ 2 := fun i => by
      dsimp [gU'']
      rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
      calc (1 / 8 : ℝ) * |∑ u ∈ Ucls i, (r * β u) ^ 2 * Real.cos (r * α u + t * (r * β u))|
          ≤ (1 / 8 : ℝ) * ∑ u ∈ Ucls i, |(r * β u) ^ 2 * Real.cos (r * α u + t * (r * β u))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / 8 : ℝ) * ∑ u ∈ Ucls i, (r ^ 2 * β u ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by positivity)
            rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_pow]
            exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans
              (by rw [mul_one])
        _ = Real.pi ^ 2 * r ^ 2 * ‖δ‖ ^ 2 := by
            rw [← Finset.mul_sum, hβ_sum i]; ring
    have hh''_bd : |hU'' t| ≤ 3 / 4 * Real.pi ^ 2 * ‖δ‖ ^ 2 := by
      dsimp [hU'']
      rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
      calc (1 / 32 : ℝ) * |∑ u ∈ shellU, ((1 - r) * β u) ^ 2 * Real.cos _|
          ≤ (1 / 32 : ℝ) * ∑ u ∈ shellU, |((1 - r) * β u) ^ 2 * Real.cos _| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / 32 : ℝ) * ∑ u ∈ shellU, β u ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by positivity)
            rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_pow]
            have h1r : (1 - r) ^ 2 ≤ 1 := by nlinarith
            calc (1 - r) ^ 2 * β u ^ 2 * |Real.cos _|
                ≤ 1 * β u ^ 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_right h1r (sq_nonneg _))
                  (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
              _ = β u ^ 2 := by ring
        _ = 3 / 4 * Real.pi ^ 2 * ‖δ‖ ^ 2 := by
            rw [sum_shellU_eq_sum_Ucls, Fin.sum_univ_three, hβ_sum 0, hβ_sum 1, hβ_sum 2]; ring
    -- Combine: main term is `(1 - r) / 4 * (cU'' 0 * gU 0 - cU'' 1 * gU 1 - cU'' 2 * gU 2) ≈ (1 - r)/4 * π² ‖δ‖²`!
    have hmain : ∀ i : Fin 3,
        |cU'' i t * gU i t - (-(Real.pi ^ 2 * ‖δ‖ ^ 2))| ≤
          2 * Real.pi ^ 4 * ‖δ‖ ^ 4 + 4 * Real.pi ^ 4 * r ^ 2 * ‖δ‖ ^ 2 := by
      intro i
      have hsplit : cU'' i t * gU i t - (-(Real.pi ^ 2 * ‖δ‖ ^ 2)) =
          (cU'' i t - (-(Real.pi ^ 2 * ‖δ‖ ^ 2))) * gU i t +
          (-(Real.pi ^ 2 * ‖δ‖ ^ 2)) * (gU i t - 1) := by ring
      rw [hsplit]
      have h1 : |(cU'' i t - (-(Real.pi ^ 2 * ‖δ‖ ^ 2))) * gU i t| ≤ 2 * Real.pi ^ 4 * ‖δ‖ ^ 4 := by
        rw [abs_mul]
        calc _ ≤ (2 * Real.pi ^ 4 * ‖δ‖ ^ 4) * 1 :=
              mul_le_mul (hc''_close i) (Mcls_abs_le_one i _) (abs_nonneg _) (by positivity)
          _ = 2 * Real.pi ^ 4 * ‖δ‖ ^ 4 := mul_one _
      have h2 : |(-(Real.pi ^ 2 * ‖δ‖ ^ 2)) * (gU i t - 1)| ≤ 4 * Real.pi ^ 4 * r ^ 2 * ‖δ‖ ^ 2 := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left (hg_close i) (show 0 ≤ Real.pi ^ 2 * ‖δ‖ ^ 2 by positivity)
        have hrew : Real.pi ^ 2 * ‖δ‖ ^ 2 * (2 * Real.pi ^ 2 * r ^ 2) = 2 * Real.pi ^ 4 * r ^ 2 * ‖δ‖ ^ 2 := by ring
        have hnn : 0 ≤ Real.pi ^ 4 * r ^ 2 * ‖δ‖ ^ 2 := by positivity
        linarith
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hcross : ∀ i : Fin 3, |2 * cU' i t * gU' i t + cU i t * gU'' i t| ≤
        (8 * r + r ^ 2) * Real.pi ^ 2 * ‖δ‖ ^ 2 := by
      intro i
      have h1 : |2 * cU' i t * gU' i t| ≤ 8 * r * Real.pi ^ 2 * ‖δ‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul (hc'_bd i) (hg'_bd i) (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 2)
        rw [← mul_assoc] at h2
        exact h2.trans (le_of_eq (by ring))
      have h2 : |cU i t * gU'' i t| ≤ r ^ 2 * Real.pi ^ 2 * ‖δ‖ ^ 2 := by
        rw [abs_mul]
        have := mul_le_mul (Mcls_abs_le_one i (t • δ)) (hg''_bd i) (abs_nonneg _) zero_le_one
        exact this.trans (le_of_eq (by ring))
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
    have hpi2 : Real.pi ^ 2 < 12 := by
      have hlt : Real.pi < 3.4 := lt_trans Real.pi_lt_d2 (by norm_num)
      nlinarith [Real.pi_pos]
    have hsum_err : 3 * (2 * Real.pi ^ 4 * ‖δ‖ ^ 4 + 4 * Real.pi ^ 4 * r ^ 2 * ‖δ‖ ^ 2 +
        (8 * r + r ^ 2) * Real.pi ^ 2 * ‖δ‖ ^ 2) ≤ (3 / 4 : ℝ) * Real.pi ^ 2 * ‖δ‖ ^ 2 := by
      have hδ2 : ‖δ‖ ^ 2 ≤ 1 / 4096 := by nlinarith [norm_nonneg δ]
      have hr2 : r ^ 2 ≤ 1 / 4096 := by nlinarith
      have hfac : 3 * (2 * Real.pi ^ 2 * ‖δ‖ ^ 2 + 4 * Real.pi ^ 2 * r ^ 2 + 8 * r + r ^ 2) ≤ 3 / 4 := by
        nlinarith [sq_nonneg Real.pi]
      have hrew : 3 * (2 * Real.pi ^ 4 * ‖δ‖ ^ 4 + 4 * Real.pi ^ 4 * r ^ 2 * ‖δ‖ ^ 2 +
          (8 * r + r ^ 2) * Real.pi ^ 2 * ‖δ‖ ^ 2) =
          (3 * (2 * Real.pi ^ 2 * ‖δ‖ ^ 2 + 4 * Real.pi ^ 2 * r ^ 2 + 8 * r + r ^ 2)) *
            (Real.pi ^ 2 * ‖δ‖ ^ 2) := by ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_right hfac (show 0 ≤ Real.pi ^ 2 * ‖δ‖ ^ 2 by positivity)
      rw [mul_assoc (3 / 4 : ℝ)]
      exact hmul
    have hbig : (1 / 4 : ℝ) * Real.pi ^ 2 * ‖δ‖ ^ 2 ≤
        (cU'' 0 t * gU 0 t + 2 * cU' 0 t * gU' 0 t + cU 0 t * gU'' 0 t) -
        (cU'' 1 t * gU 1 t + 2 * cU' 1 t * gU' 1 t + cU 1 t * gU'' 1 t) -
        (cU'' 2 t * gU 2 t + 2 * cU' 2 t * gU' 2 t + cU 2 t * gU'' 2 t) := by
      have hm0 := (abs_le.mp (hmain 0)).1
      have hm1 := (abs_le.mp (hmain 1)).2
      have hm2 := (abs_le.mp (hmain 2)).2
      have hc0 := (abs_le.mp (hcross 0)).1
      have hc1 := (abs_le.mp (hcross 1)).2
      have hc2 := (abs_le.mp (hcross 2)).2
      linarith
    have hrh : -(3 / 4 * r * Real.pi ^ 2 * ‖δ‖ ^ 2) ≤ r * hU'' t := by
      have := (abs_le.mp hh''_bd).1
      nlinarith
    have h1r : (1 - r) / 4 * ((1 / 4 : ℝ) * Real.pi ^ 2 * ‖δ‖ ^ 2) ≥
        (3 / 4 * r) * Real.pi ^ 2 * ‖δ‖ ^ 2 := by
      have hcoeff : (3 / 4 : ℝ) * r ≤ (1 - r) / 16 := by linarith
      have hrew : (1 - r) / 4 * ((1 / 4 : ℝ) * Real.pi ^ 2 * ‖δ‖ ^ 2) =
          ((1 - r) / 16) * (Real.pi ^ 2 * ‖δ‖ ^ 2) := by ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ Real.pi ^ 2 * ‖δ‖ ^ 2 by positivity)
      rw [← mul_assoc] at hmul
      exact hmul
    dsimp [f'']
    have h1r_nn : 0 ≤ (1 - r) / 4 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hbig h1r_nn
    linarith
  -- Twice `monotoneOn_of_deriv_nonneg` gives `f 0 ≤ f 1`!
  have hf'_mono : MonotoneOn f' (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hf_d2 t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_d2 t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hf_d2 t).deriv]; exact hf''_nn t (interior_subset ht))
  have hf'_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f' t := fun t ht => by
    rw [← hf'0]; exact hf'_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
  have hf_mono : MonotoneOn f (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hf_d1 t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_d1 t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hf_d1 t).deriv]; exact hf'_nn t (interior_subset ht))
  have hle := hf_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hf0 : f 0 = symWorstL r := by
    dsimp [f]; rw [zero_smul, add_zero]; exact Bfun_stdBasis_zero r
  have hf1 : f 1 = Bfun r (stdBasis 0 + δ) := by dsimp [f]; rw [one_smul]
  linarith

set_option maxHeartbeats 600000 in
private lemma bounded_x_estimate_B (M0 : ℝ) (hM0 : 0 < M0) :
    ∃ rB : ℝ, 0 < rB ∧ rB ≤ 1 / 8 ∧
      ∀ r : ℝ, 0 < r → r ≤ rB → ∀ x : E4, ‖x‖ ≤ M0 → symWorstL r ≤ Bfun r x := by
  obtain ⟨c_loc, r_loc, hcloc_pos, hrloc_pos, hrloc_le, hloc⟩ := local_min_Bfun_near_e0
  obtain ⟨ε0, C0, hε0_pos, hC0_pos, hD0_small⟩ := D0_small_implies_distinct_cosets
  -- Choose `rB > 0` small enough for all 3 regimes
  let M1 : ℝ := M0 + 1
  let r1 : ℝ := min r_loc (min (1 / 16) (min (Real.sqrt (ε0 / Real.pi ^ 2))
    (min (1 / (4 * M0)) ((min c_loc (1 / 8)) / (C0 * Real.pi + 1)))))
  let r2 : ℝ := min r1 (min (1 / (32 * (M0 + 1) ^ 4 * Real.pi ^ 2 + 1))
    (1 / (16 * (C0 * Real.pi + 1) ^ 2 + 1)))
  have hr2_pos : 0 < r2 := by positivity
  refine ⟨r2, hr2_pos, le_trans (min_le_left _ _) (le_trans (min_le_right _ _) ((min_le_left _ _).trans (by norm_num))),
    fun r hr0 hrr2 x hxM => ?_⟩
  by_contra hlt
  push Not at hlt
  have hr1 : r ≤ r1 := hrr2.trans (min_le_left _ _)
  have hrloc : r ≤ r_loc := hr1.trans (min_le_left _ _)
  have hr16 : r ≤ 1 / 16 := hr1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr8 : r ≤ 1 / 8 := hr16.trans (by norm_num)
  have hL_bd := symWorstL_bounds hr0.le (hr8.trans (by norm_num))
  -- Since `Bfun r x < symWorstL r`, `D0 x (r • x) ≤ 2 * symWorstL r ≤ (π²/2) r² ≤ ε0`
  have hD0_le : D0 x (r • x) ≤ Real.pi ^ 2 / 2 * r ^ 2 := by
    have hH_nn : 0 ≤ r * shellH ((1 - r) • x) := mul_nonneg hr0.le (shellH_nonneg _)
    have h1r : 1 / 2 ≤ 1 - r := by linarith
    dsimp [Bfun] at hlt
    nlinarith [D0_nonneg x (r • x)]
  have hD0_le_ε0 : D0 x (r • x) ≤ ε0 := by
    have hr_sq : r ^ 2 ≤ ε0 / Real.pi ^ 2 := by
      have h := hr1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hsq := pow_le_pow_left₀ hr0.le h 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h1 : Real.pi ^ 2 * r ^ 2 ≤ ε0 := by
      have h := (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mp hr_sq
      linarith
    linarith
  obtain ⟨p, q, hp_mem, hq_mem, hpq_minus, hxp, hyq⟩ := hD0_small x (r • x) hD0_le_ε0
  -- Show `q = 0` because `‖r • x‖ ≤ M0 * r ≤ 1/4` and `‖q - r • x‖ ≤ C0 * π * r < 1/4`
  have hsqrt_le : Real.sqrt (D0 x (r • x)) ≤ Real.pi * r := by
    have h1 : D0 x (r • x) ≤ (Real.pi * r) ^ 2 := by nlinarith [sq_nonneg Real.pi, sq_nonneg r]
    calc Real.sqrt (D0 x (r • x)) ≤ Real.sqrt ((Real.pi * r) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.pi * r := Real.sqrt_sq (by positivity)
  have hxp_r : dist x p ≤ C0 * Real.pi * r := by
    calc dist x p ≤ C0 * Real.sqrt (D0 x (r • x)) := hxp
      _ ≤ C0 * (Real.pi * r) := mul_le_mul_of_nonneg_left hsqrt_le hC0_pos.le
      _ = C0 * Real.pi * r := by ring
  have hyq_r : dist (r • x) q ≤ C0 * Real.pi * r := by
    calc dist (r • x) q ≤ C0 * Real.sqrt (D0 x (r • x)) := hyq
      _ ≤ C0 * (Real.pi * r) := mul_le_mul_of_nonneg_left hsqrt_le hC0_pos.le
      _ = C0 * Real.pi * r := by ring
  have hq0 : q = 0 := by
    by_contra hqne
    have hq_ge1 : 1 ≤ ‖q‖ := norm_ge_one_of_mem_dualD4_ne_zero hq_mem hqne
    have hrx : ‖r • x‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      have h := hr1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
      have hmul : r * M0 ≤ 1 / 4 := by
        rw [le_div_iff₀ (by positivity)] at h; linarith
      nlinarith
    have hcr : C0 * Real.pi * r ≤ 1 / 8 := by
      have h := hr1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
      have h1 : r * (C0 * Real.pi + 1) ≤ min c_loc (1 / 8) := (le_div_iff₀ (by positivity)).mp h
      have h2 : min c_loc (1 / 8) ≤ 1 / 8 := min_le_right _ _
      nlinarith
    have htri : ‖q‖ ≤ ‖r • x‖ + dist (r • x) q := by
      rw [dist_eq_norm, norm_sub_rev]
      have := norm_add_le (q - r • x) (r • x); simpa [add_comm] using this
    linarith
  subst hq0
  rw [sub_zero] at hpq_minus
  have hp_ge1 : 1 ≤ ‖p‖ := norm_ge_one_of_mem_dualD4_ne_zero hp_mem (fun h0 => by
    subst h0; exact hpq_minus.2 ⟨fun _ => 0, fun _ => by simp, ⟨0, rfl⟩⟩)
  by_cases hp1 : ‖p‖ = 1
  · -- `p ∈ shellU`! Map `p ↦ stdBasis 0` by `shellU_transitive` and apply `local_min_Bfun_near_e0`!
    have hpU : p ∈ shellU := by
      have : p ∈ shortestShell := ⟨hp_mem, hp1⟩
      rwa [← shellU_eq_shortestShell] at this
    obtain ⟨g, hg_sym, hg_e0⟩ := shellU_transitive hpU
    have hB_eq : Bfun r x = Bfun r (stdBasis 0 + g.symm (x - p)) := by
      have hx_eq : x = g (stdBasis 0 + g.symm (x - p)) := by
        rw [map_add, hg_e0, LinearIsometryEquiv.apply_symm_apply]; abel
      conv_lhs => rw [hx_eq]
      unfold Bfun
      rw [← map_smul g, shellSymmetry_preserves_D0 hg_sym, ← map_smul g, shellH_comp_sym hg_sym]
    have hδ_le : ‖g.symm (x - p)‖ ≤ c_loc := by
      rw [g.symm.norm_map, ← dist_eq_norm]
      have h := hr1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
      have h1 : r * (C0 * Real.pi + 1) ≤ min c_loc (1 / 8) := (le_div_iff₀ (by positivity)).mp h
      have h2 : min c_loc (1 / 8) ≤ c_loc := min_le_left _ _
      nlinarith
    have hge := hloc r hr0 hrloc (g.symm (x - p)) hδ_le
    rw [← hB_eq] at hge
    linarith
  · -- `‖p‖ > 1` -> `‖p‖² ≥ 2` -> `D0 x (r • x) ≥ (π²/8) r² ‖x‖² - O(r⁴)` > `symWorstL r`!
    have hp_sq2 : 2 ≤ ‖p‖ ^ 2 := by
      obtain ⟨k, hk⟩ := norm_sq_mem_int_of_mem_dualD4 hp_mem
      have hgt1 : 1 < ‖p‖ := lt_of_le_of_ne hp_ge1 (Ne.symm hp1)
      have hsq_gt1 : 1 < ‖p‖ ^ 2 := by nlinarith
      rw [hk] at hsq_gt1
      have hk_gt : (1 : ℤ) < k := by exact_mod_cast hsq_gt1
      have hk_ge2 : (2 : ℤ) ≤ k := by omega
      rw [hk]; exact_mod_cast hk_ge2
    have hD0_clean : Real.pi ^ 2 / 8 * r ^ 2 * ‖x‖ ^ 2 - Real.pi ^ 4 / 2 * (M0 * r) ^ 4 ≤ D0 x (r • x) := by
      have hrem : ∀ i : Fin 3,
          |Mcls i (r • x) - (1 - Real.pi ^ 2 / 2 * r ^ 2 * ‖x‖ ^ 2)| ≤
            2 * Real.pi ^ 4 / 3 * (M0 * r) ^ 4 := by
        intro i
        have h := Mcls_rem_bound i (r • x)
        rw [norm_smul, Real.norm_of_nonneg hr0.le, mul_pow, mul_pow] at h
        have h4 : r ^ 4 * ‖x‖ ^ 4 ≤ (M0 * r) ^ 4 := by
          rw [mul_pow, mul_comm (M0 ^ 4)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hxM 4) (by positivity)
        have hrew : Real.pi ^ 2 / 2 * (r ^ 2 * ‖x‖ ^ 2) = Real.pi ^ 2 / 2 * r ^ 2 * ‖x‖ ^ 2 := by ring
        rw [hrew] at h
        linarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * Real.pi ^ 4 / 3 by positivity)]
      have hD0_rew : D0 x (r • x) =
          (1 - Real.pi ^ 2 / 2 * r ^ 2 * ‖x‖ ^ 2) * shellH x + Real.pi ^ 2 / 8 * r ^ 2 * ‖x‖ ^ 2 +
          (1 / 4 : ℝ) * (Mcls 0 x * (Mcls 0 (r • x) - (1 - Real.pi ^ 2 / 2 * r ^ 2 * ‖x‖ ^ 2)) +
            Mcls 1 x * (Mcls 1 (r • x) - (1 - Real.pi ^ 2 / 2 * r ^ 2 * ‖x‖ ^ 2)) +
            Mcls 2 x * (Mcls 2 (r • x) - (1 - Real.pi ^ 2 / 2 * r ^ 2 * ‖x‖ ^ 2))) := by
        unfold D0 pairT shellH
        rw [shellM_eq_avg_Mcls]; ring
      rw [hD0_rew]
      have hterm : ∀ i : Fin 3,
          -(2 * Real.pi ^ 4 / 3 * (M0 * r) ^ 4) ≤
            Mcls i x * (Mcls i (r • x) - (1 - Real.pi ^ 2 / 2 * r ^ 2 * ‖x‖ ^ 2)) := fun i => by
        have hab : |Mcls i x * (Mcls i (r • x) - (1 - Real.pi ^ 2 / 2 * r ^ 2 * ‖x‖ ^ 2))| ≤
            2 * Real.pi ^ 4 / 3 * (M0 * r) ^ 4 := by
          rw [abs_mul]
          calc _ ≤ 1 * (2 * Real.pi ^ 4 / 3 * (M0 * r) ^ 4) :=
                mul_le_mul (Mcls_abs_le_one i x) (hrem i) (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
        exact (abs_le.mp hab).1
      have hrx : r * ‖x‖ ≤ 1 / 4 := by
        have h := hr1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
        have h1 : r * M0 ≤ 1 / 4 := by rw [le_div_iff₀ (by positivity)] at h; linarith
        nlinarith [norm_nonneg x]
      have hpi2 : Real.pi ^ 2 < 12 := by
        have hlt : Real.pi < 3.4 := lt_trans Real.pi_lt_d2 (by norm_num)
        nlinarith [Real.pi_pos]
      have hcoef : 0 ≤ 1 - Real.pi ^ 2 / 2 * r ^ 2 * ‖x‖ ^ 2 := by
        have hsq : r ^ 2 * ‖x‖ ^ 2 ≤ 1 / 16 := by
          have : r ^ 2 * ‖x‖ ^ 2 = (r * ‖x‖) ^ 2 := by ring
          rw [this]; nlinarith [mul_nonneg hr0.le (norm_nonneg x)]
        nlinarith
      have hH_prod : 0 ≤ (1 - Real.pi ^ 2 / 2 * r ^ 2 * ‖x‖ ^ 2) * shellH x :=
        mul_nonneg hcoef (shellH_nonneg x)
      linarith [hterm 0, hterm 1, hterm 2]
    -- `‖x‖ ≥ √2 - 1/8` -> `‖x‖² ≥ 3/2`, and `symWorstL r ≤ (π²/8) r² + (π⁴/24) r⁴`!
    have hx_sq : 3 / 2 ≤ ‖x‖ ^ 2 := by
      have hcr : C0 * Real.pi * r ≤ 1 / 8 := by
        have h := hr1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))
        have h1 : r * (C0 * Real.pi + 1) ≤ min c_loc (1 / 8) := (le_div_iff₀ (by positivity)).mp h
        have h2 : min c_loc (1 / 8) ≤ 1 / 8 := min_le_right _ _
        nlinarith
      have hp_gt : (7 / 5 : ℝ) ≤ ‖p‖ := by
        have h1 : (7 / 5 : ℝ) ^ 2 ≤ ‖p‖ ^ 2 := by
          have h49 : (7 / 5 : ℝ) ^ 2 ≤ 2 := by norm_num
          exact h49.trans (by linarith)
        exact (sq_le_sq₀ (by norm_num) (norm_nonneg p)).mp h1
      have hx_ge : (5 / 4 : ℝ) ≤ ‖x‖ := by
        have htri : ‖p‖ - ‖x‖ ≤ dist x p := by
          rw [dist_eq_norm, norm_sub_rev]; exact norm_sub_norm_le p x
        linarith
      have hx_sq' : (5 / 4 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hx_ge 2
      have h25 : (3 / 2 : ℝ) ≤ (5 / 4 : ℝ) ^ 2 := by norm_num
      exact h25.trans hx_sq'
    have hL_6 : symWorstL r ≤ Real.pi ^ 2 / 8 * r ^ 2 + Real.pi ^ 4 / 6 * r ^ 4 := by
      rw [symWorstL_eq_shellH]
      have h1 : (1 + r) • stdBasis 0 = stdBasis 0 + r • stdBasis 0 := by rw [add_smul, one_smul]
      rw [h1, shellH_near_e0_exact]
      have hnorm : ‖r • stdBasis 0‖ = r := by
        rw [norm_smul, norm_stdBasis, mul_one, Real.norm_of_nonneg hr0.le]
      rw [hnorm]
      have h0_le : ∑ u ∈ Ucls 0, cosRem (2 * Real.pi * ⟪r • stdBasis 0, u⟫_ℝ) ≤
          16 * Real.pi ^ 4 / 3 * r ^ 4 := by
        calc ∑ u ∈ Ucls 0, cosRem (2 * Real.pi * ⟪r • stdBasis 0, u⟫_ℝ)
            ≤ ∑ u ∈ Ucls 0, ((2 * Real.pi * ⟪r • stdBasis 0, u⟫_ℝ) ^ 4 / 24) :=
              Finset.sum_le_sum fun u _ => cosRem_le_quartic _
          _ ≤ ∑ _u ∈ Ucls 0, ((2 * Real.pi * r) ^ 4 / 24) := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hcs : |⟪r • stdBasis 0, u⟫_ℝ| ≤ r := by
                calc |⟪r • stdBasis 0, u⟫_ℝ| ≤ ‖r • stdBasis 0‖ * ‖u‖ := abs_real_inner_le_norm _ _
                  _ = r := by rw [hnorm, norm_eq_one_of_mem_shellU (Ucls_subset_shellU 0 hu), mul_one]
              set t : ℝ := 2 * Real.pi * ⟪r • stdBasis 0, u⟫_ℝ
              have hab : |t| ≤ 2 * Real.pi * r := by
                dsimp [t]; rw [abs_mul, abs_of_pos (by positivity)]
                exact mul_le_mul_of_nonneg_left hcs (by positivity)
              have hpow := pow_le_pow_left₀ (abs_nonneg t) hab 4
              have h4eq : |t| ^ 4 = t ^ 4 := by
                have h1 : |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
                rw [h1, sq_abs]; ring
              rw [h4eq] at hpow
              exact div_le_div_of_nonneg_right hpow (by norm_num)
          _ = 16 * Real.pi ^ 4 / 3 * r ^ 4 := by rw [Finset.sum_const, Ucls_card, nsmul_eq_mul]; ring
      have h1_nn : 0 ≤ ∑ u ∈ Ucls 1, cosRem (2 * Real.pi * ⟪r • stdBasis 0, u⟫_ℝ) :=
        Finset.sum_nonneg fun _ _ => cosRem_nonneg _
      have h2_nn : 0 ≤ ∑ u ∈ Ucls 2, cosRem (2 * Real.pi * ⟪r • stdBasis 0, u⟫_ℝ) :=
        Finset.sum_nonneg fun _ _ => cosRem_nonneg _
      linarith
    have hsmall_rem : Real.pi ^ 4 / 2 * (M0 * r) ^ 4 + Real.pi ^ 4 / 6 * r ^ 4 ≤ Real.pi ^ 2 / 32 * r ^ 2 := by
      have hr_sm := hrr2.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h1 : r * (32 * (M0 + 1) ^ 4 * Real.pi ^ 2 + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hr_sm
      have hM4 : M0 ^ 4 + 1 ≤ (M0 + 1) ^ 4 := by
        have hpos : 0 ≤ 4 * M0 ^ 3 + 6 * M0 ^ 2 + 4 * M0 := by positivity
        linarith [show (M0 + 1) ^ 4 = M0 ^ 4 + 4 * M0 ^ 3 + 6 * M0 ^ 2 + 4 * M0 + 1 by ring]
      have hr2_le : r ^ 2 ≤ r := by nlinarith
      have h2a : (1 / 2 * M0 ^ 4 + 1 / 6) * Real.pi ^ 2 ≤ (M0 + 1) ^ 4 * Real.pi ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg Real.pi)
        have hnn : 0 ≤ M0 ^ 4 := by positivity
        linarith
      have h2b : (M0 + 1) ^ 4 * Real.pi ^ 2 * r ^ 2 ≤ (M0 + 1) ^ 4 * Real.pi ^ 2 * r :=
        mul_le_mul_of_nonneg_left hr2_le (by positivity)
      have h2 : (1 / 2 * M0 ^ 4 + 1 / 6) * Real.pi ^ 2 * r ^ 2 ≤ 1 / 32 := by
        have h2c := mul_le_mul_of_nonneg_right h2a (sq_nonneg r)
        linarith
      have hrew : Real.pi ^ 4 / 2 * (M0 * r) ^ 4 + Real.pi ^ 4 / 6 * r ^ 4 =
          ((1 / 2 * M0 ^ 4 + 1 / 6) * Real.pi ^ 2 * r ^ 2) * (Real.pi ^ 2 * r ^ 2) := by ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_right h2 (show 0 ≤ Real.pi ^ 2 * r ^ 2 by positivity)
      linarith
    have hB_lb : (1 - r) * D0 x (r • x) ≤ Bfun r x := by
      unfold Bfun; linarith [mul_nonneg hr0.le (shellH_nonneg ((1 - r) • x))]
    have hD0_ge : 3 / 16 * Real.pi ^ 2 * r ^ 2 - Real.pi ^ 4 / 2 * (M0 * r) ^ 4 ≤ D0 x (r • x) := by
      nlinarith [sq_nonneg Real.pi, sq_nonneg r]
    have h1r_D0 : (1 - r) * (3 / 16 * Real.pi ^ 2 * r ^ 2 - Real.pi ^ 4 / 2 * (M0 * r) ^ 4) ≥
        5 / 32 * Real.pi ^ 2 * r ^ 2 - Real.pi ^ 4 / 2 * (M0 * r) ^ 4 := by
      have h1 : 15 / 16 ≤ 1 - r := by linarith
      nlinarith [sq_nonneg Real.pi, sq_nonneg r, show 0 ≤ Real.pi ^ 4 / 2 * (M0 * r) ^ 4 by positivity]
    have h1r_mono : (1 - r) * (3 / 16 * Real.pi ^ 2 * r ^ 2 - Real.pi ^ 4 / 2 * (M0 * r) ^ 4) ≤
        (1 - r) * D0 x (r • x) := mul_le_mul_of_nonneg_left hD0_ge (by linarith)
    linarith

/-! ## 5. Quaternion 1D Circle Rotation `Rrot δ θ`, Averaged `D0Bar`, and Admissible Measure -/

private def Iq (x : E4) : E4 := WithLp.toLp 2 ![-x 1, x 0, -x 3, x 2]
private def Jq (x : E4) : E4 := WithLp.toLp 2 ![-x 2, x 3, x 0, -x 1]

private lemma inner_Iq_self (x : E4) : ⟪Iq x, x⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp [Iq]; ring

private lemma inner_Jq_self (x : E4) : ⟪Jq x, x⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp [Jq]; ring

private lemma inner_Iq_Jq (x : E4) : ⟪Iq x, Jq x⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp [Iq, Jq]; ring

private lemma norm_Iq (x : E4) : ‖Iq x‖ = ‖x‖ := by
  have hsq : ‖Iq x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_E4, norm_sq_E4, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [Iq]; ring
  nlinarith [norm_nonneg (Iq x), norm_nonneg x]

private lemma norm_Jq (x : E4) : ‖Jq x‖ = ‖x‖ := by
  have hsq : ‖Jq x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_E4, norm_sq_E4, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [Jq]; ring
  nlinarith [norm_nonneg (Jq x), norm_nonneg x]

private lemma inner_Iq_adj (x y : E4) : ⟪Iq x, y⟫_ℝ = -⟪x, Iq y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_four]
  simp [Iq]; ring

private lemma inner_Jq_adj (x y : E4) : ⟪Jq x, y⟫_ℝ = -⟪x, Jq y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_four]
  simp [Jq]; ring

private def Jrot (θ : ℝ) (x : E4) : E4 :=
  Real.cos θ • Iq x + Real.sin θ • Jq x

private def Rrot (δ θ : ℝ) (x : E4) : E4 :=
  Real.sqrt (1 - δ) • x + Real.sqrt δ • Jrot θ x

private def RrotT (δ θ : ℝ) (v : E4) : E4 :=
  Real.sqrt (1 - δ) • v - Real.sqrt δ • Jrot θ v

private lemma inner_Jrot_self (θ : ℝ) (x : E4) : ⟪Jrot θ x, x⟫_ℝ = 0 := by
  unfold Jrot
  rw [inner_add_left, inner_smul_left, inner_smul_left, inner_Iq_self, inner_Jq_self]
  simp

private lemma norm_Jrot (θ : ℝ) (x : E4) : ‖Jrot θ x‖ = ‖x‖ := by
  have hsq : ‖Jrot θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    unfold Jrot
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_Iq, norm_Jq,
      inner_smul_left, inner_smul_right, inner_Iq_Jq]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, mul_zero]
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith
  nlinarith [norm_nonneg (Jrot θ x), norm_nonneg x]

private lemma norm_Rrot {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (θ : ℝ) (x : E4) :
    ‖Rrot δ θ x‖ = ‖x‖ := by
  have hsq : ‖Rrot δ θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    unfold Rrot
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_Jrot,
      inner_smul_left, inner_smul_right]
    rw [real_inner_comm (Jrot θ x) x, inner_Jrot_self]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, mul_zero, add_zero,
      Real.sq_sqrt (sub_nonneg.mpr hδ1), Real.sq_sqrt hδ0]
    ring
  nlinarith [norm_nonneg (Rrot δ θ x), norm_nonneg x]

private lemma norm_RrotT {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (θ : ℝ) (v : E4) :
    ‖RrotT δ θ v‖ = ‖v‖ := by
  have hsq : ‖RrotT δ θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    unfold RrotT
    rw [norm_sub_sq_real, norm_smul, norm_smul, norm_Jrot,
      inner_smul_left, inner_smul_right]
    rw [real_inner_comm (Jrot θ v) v, inner_Jrot_self]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, mul_zero, sub_zero,
      Real.sq_sqrt (sub_nonneg.mpr hδ1), Real.sq_sqrt hδ0]
    ring
  nlinarith [norm_nonneg (RrotT δ θ v), norm_nonneg v]

private lemma inner_Rrot_eq_RrotT (δ θ : ℝ) (x v : E4) :
    ⟪Rrot δ θ x, v⟫_ℝ = ⟪x, RrotT δ θ v⟫_ℝ := by
  unfold Rrot RrotT Jrot
  simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_add_right, inner_Iq_adj, inner_Jq_adj, conj_trivial]
  ring

private lemma norm_sq_Rrot_sub {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (θ : ℝ) (y : E4) :
    ‖Rrot δ θ y - y‖ ^ 2 = 2 * (1 - Real.sqrt (1 - δ)) * ‖y‖ ^ 2 := by
  have hrew : Rrot δ θ y - y = (Real.sqrt (1 - δ) - 1) • y + Real.sqrt δ • Jrot θ y := by
    unfold Rrot; rw [sub_smul, one_smul]; abel
  rw [hrew, norm_add_sq_real, norm_smul, norm_smul, norm_Jrot,
    inner_smul_left, inner_smul_right]
  rw [real_inner_comm (Jrot θ y) y, inner_Jrot_self]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, mul_zero, add_zero, Real.sq_sqrt hδ0]
  have hsq : Real.sqrt (1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (sub_nonneg.mpr hδ1)
  nlinarith

private lemma norm_sq_Rrot_sub_bounds {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (θ : ℝ) (y : E4) :
    δ * ‖y‖ ^ 2 ≤ ‖Rrot δ θ y - y‖ ^ 2 ∧ ‖Rrot δ θ y - y‖ ^ 2 ≤ 2 * δ * ‖y‖ ^ 2 := by
  rw [norm_sq_Rrot_sub hδ0 hδ1]
  have hs0 : 0 ≤ Real.sqrt (1 - δ) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 - δ) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hsq : Real.sqrt (1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (sub_nonneg.mpr hδ1)
  have hlo : δ ≤ 2 * (1 - Real.sqrt (1 - δ)) := by nlinarith
  have hhi : 2 * (1 - Real.sqrt (1 - δ)) ≤ 2 * δ := by nlinarith
  exact ⟨mul_le_mul_of_nonneg_right hlo (sq_nonneg _), mul_le_mul_of_nonneg_right hhi (sq_nonneg _)⟩

private lemma norm_Rrot_sub_shift {δ : ℝ} (hδ0 : 0 ≤ δ) (θ α : ℝ) (y : E4) :
    ‖Rrot δ θ y - Rrot δ (θ + α) y‖ = 2 * Real.sqrt δ * |Real.sin (α / 2)| * ‖y‖ := by
  have hsq : ‖Rrot δ θ y - Rrot δ (θ + α) y‖ ^ 2 =
      (2 * Real.sqrt δ * |Real.sin (α / 2)| * ‖y‖) ^ 2 := by
    have hrew : Rrot δ θ y - Rrot δ (θ + α) y =
        (Real.sqrt δ * (Real.cos θ - Real.cos (θ + α))) • Iq y +
        (Real.sqrt δ * (Real.sin θ - Real.sin (θ + α))) • Jq y := by
      unfold Rrot Jrot; module
    rw [hrew, norm_add_sq_real, norm_smul, norm_smul, norm_Iq, norm_Jq,
      inner_smul_left, inner_smul_right, inner_Iq_Jq]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, mul_zero, add_zero, Real.sq_sqrt hδ0]
    have htrig : (Real.cos θ - Real.cos (θ + α)) ^ 2 + (Real.sin θ - Real.sin (θ + α)) ^ 2 =
        4 * Real.sin (α / 2) ^ 2 := by
      rw [Real.cos_add, Real.sin_add]
      have h1 := Real.sin_sq_add_cos_sq θ
      have h2 := Real.sin_sq_add_cos_sq α
      have h3 := Real.cos_two_mul' (α / 2)
      have h4 := Real.sin_sq_add_cos_sq (α / 2)
      have h5 : 2 * (α / 2) = α := by ring
      rw [h5] at h3
      nlinarith
    calc δ * (Real.cos θ - Real.cos (θ + α)) ^ 2 * ‖y‖ ^ 2 +
          δ * (Real.sin θ - Real.sin (θ + α)) ^ 2 * ‖y‖ ^ 2
        = δ * ((Real.cos θ - Real.cos (θ + α)) ^ 2 + (Real.sin θ - Real.sin (θ + α)) ^ 2) * ‖y‖ ^ 2 := by ring
      _ = δ * (4 * Real.sin (α / 2) ^ 2) * ‖y‖ ^ 2 := by rw [htrig]
      _ = (2 : ℝ) ^ 2 * δ * Real.sin (α / 2) ^ 2 * ‖y‖ ^ 2 := by ring
  nlinarith [norm_nonneg (Rrot δ θ y - Rrot δ (θ + α) y),
    show 0 ≤ 2 * Real.sqrt δ * |Real.sin (α / 2)| * ‖y‖ by positivity]

private lemma integral_cos_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
  rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self]

private lemma integral_sin_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 0 := by
  rw [integral_sin, Real.cos_two_pi, Real.cos_zero, sub_self]

private lemma avg_inner_Rrot_sub (δ : ℝ) (y v : E4) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪Rrot δ θ y - y, v⟫_ℝ =
      (Real.sqrt (1 - δ) - 1) * ⟪y, v⟫_ℝ := by
  have hrew : ∀ θ : ℝ, ⟪Rrot δ θ y - y, v⟫_ℝ =
      (Real.sqrt (1 - δ) - 1) * ⟪y, v⟫_ℝ +
      Real.sqrt δ * ⟪Iq y, v⟫_ℝ * Real.cos θ +
      Real.sqrt δ * ⟪Jq y, v⟫_ℝ * Real.sin θ := fun θ => by
    unfold Rrot Jrot
    simp only [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial]; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_add
      (intervalIntegrable_const.add
        (Real.continuous_cos.intervalIntegrable _ _ |>.const_mul _))
      (Real.continuous_sin.intervalIntegrable _ _ |>.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable _ _ |>.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_two_pi, integral_sin_two_pi]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp

private def D0Bar (δ : ℝ) (x y : E4) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), D0 x (Rrot δ θ y)

private def Bcirc (r K δ : ℝ) (x : E4) : ℝ :=
  Bfun r x + K * r ^ 2 * (D0Bar δ x (r • x) - D0 x (r • x))

/-! ## 6. Explicit Admissible Lower Bound: `L_lb ≤ Bcirc r K δ x → L_lb ≤ worstCost r` -/

private lemma integrable_finset_sum_measure_aux {α : Type*} {s : Finset α}
    {m : α → Measure E4} {f : E4 → ℝ} (hf : ∀ a ∈ s, Integrable f (m a)) :
    Integrable f (∑ a ∈ s, m a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self _ _)).add_measure
      (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

private lemma integral_finset_sum_measure_aux {α : Type*} {s : Finset α}
    {m : α → Measure E4} {f : E4 → ℝ} (hf : ∀ a ∈ s, Integrable f (m a)) :
    ∫ x, f x ∂(∑ a ∈ s, m a) = ∑ a ∈ s, ∫ x, f x ∂(m a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hs' := integrable_finset_sum_measure_aux (s := s') (m := m) (f := f)
      fun b hb => hf b (Finset.mem_cons_of_mem hb)
    rw [integral_add_measure (hf a (Finset.mem_cons_self _ _)) hs',
      ih fun b hb => hf b (Finset.mem_cons_of_mem hb)]

private lemma finset_sum_measure_apply {α : Type*} (s : Finset α) (m : α → Measure E4) (A : Set E4) :
    (∑ a ∈ s, m a) A = ∑ a ∈ s, m a A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih => rw [Finset.sum_cons, Finset.sum_cons, Measure.add_apply, ih]

private lemma intervalIntegrable_finset_sum_aux {α : Type*} {s : Finset α}
    {f : α → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.cons_induction with
  | empty => simpa using intervalIntegrable_const
  | cons x s' hx ih =>
    simp_rw [Finset.sum_cons]
    exact (hf x (Finset.mem_cons_self _ _)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma intervalIntegral_finset_sum_aux {α : Type*} {s : Finset α}
    {f : α → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s' hx ih =>
    simp_rw [Finset.sum_cons]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_cons_self _ _))
      (intervalIntegrable_finset_sum_aux fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

private lemma worstCost_ge_of_Bcirc_lower {r K δ L_lb : ℝ}
    (hr0 : 0 < r) (hK0 : 0 ≤ K) (hwt : 0 ≤ 1 - r - K * r ^ 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlb : ∀ x : E4, L_lb ≤ Bcirc r K δ x) :
    L_lb ≤ worstCost r := by
  -- Construct explicit probability measure `κ` on `shellNeighborhood r` with `(1 + 3 κ̂(x)) / 4 = Bcirc r K δ x`
  let circleProb : Measure ℝ :=
    ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hcircle_prob : IsProbabilityMeasure circleProb := by
    refine ⟨?_⟩
    simp only [circleProb, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      Real.volume_Ioc, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  let μ_pairs : Measure E4 :=
    (3 : ℝ≥0∞)⁻¹ • ∑ i : Fin 3, (64 : ℝ≥0∞)⁻¹ • ∑ u ∈ Ucls i, ∑ v ∈ Ucls i,
      Measure.dirac (u + r • v)
  let μ_rot : Measure E4 :=
    (3 : ℝ≥0∞)⁻¹ • ∑ i : Fin 3, (64 : ℝ≥0∞)⁻¹ • ∑ u ∈ Ucls i, ∑ v ∈ Ucls i,
      circleProb.map (fun θ => u + r • RrotT δ θ v)
  let μ_shrunk : Measure E4 :=
    (24 : ℝ≥0∞)⁻¹ • ∑ u ∈ shellU, Measure.dirac ((1 - r) • u)
  let κ : Measure E4 :=
    ENNReal.ofReal (1 - r - K * r ^ 2) • μ_pairs +
    ENNReal.ofReal (K * r ^ 2) • μ_rot +
    ENNReal.ofReal r • μ_shrunk
  have hrot_meas : ∀ u v : E4, Measurable (fun θ : ℝ => u + r • RrotT δ θ v) := fun u v =>
    (by unfold RrotT Jrot; fun_prop : Continuous fun θ : ℝ => u + r • RrotT δ θ v).measurable
  have hprob_pairs : IsProbabilityMeasure μ_pairs := by
    refine ⟨?_⟩
    simp only [μ_pairs, Measure.smul_apply, finset_sum_measure_apply,
      Measure.dirac_apply_of_mem, Set.mem_univ, smul_eq_mul, Finset.sum_const, Ucls_card,
      nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
    have h64 : (64 : ℝ≥0∞)⁻¹ * (8 * 8) = 1 := by
      rw [show (8 : ℝ≥0∞) * 8 = 64 by norm_num]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    simp [h64, ENNReal.inv_mul_cancel]
  have hprob_rot : IsProbabilityMeasure μ_rot := by
    refine ⟨?_⟩
    simp only [μ_rot, Measure.smul_apply, finset_sum_measure_apply, smul_eq_mul]
    have hmap1 : ∀ u v : E4, (circleProb.map (fun θ => u + r • RrotT δ θ v)) Set.univ = 1 := fun u v => by
      rw [Measure.map_apply (hrot_meas u v) MeasurableSet.univ, Set.preimage_univ, measure_univ]
    simp only [hmap1, Finset.sum_const, Ucls_card, nsmul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_fin]
    have h64 : (64 : ℝ≥0∞)⁻¹ * (8 * 8) = 1 := by
      rw [show (8 : ℝ≥0∞) * 8 = 64 by norm_num]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    simp [h64, ENNReal.inv_mul_cancel]
  have hprob_shrunk : IsProbabilityMeasure μ_shrunk := by
    refine ⟨?_⟩
    simp only [μ_shrunk, Measure.smul_apply, finset_sum_measure_apply,
      Measure.dirac_apply_of_mem, Set.mem_univ, smul_eq_mul, Finset.sum_const, shellU_card,
      nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hprob_κ : IsProbabilityMeasure κ := by
    refine ⟨?_⟩
    simp only [κ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    have hnn1 : 0 ≤ 1 - r - K * r ^ 2 + K * r ^ 2 := add_nonneg hwt (by positivity)
    rw [← ENNReal.ofReal_add hwt (by positivity), ← ENNReal.ofReal_add hnn1 hr0.le]
    have : 1 - r - K * r ^ 2 + K * r ^ 2 + r = 1 := by ring
    rw [this, ENNReal.ofReal_one]
  -- Support of `κ` is in `shellNeighborhood r`
  have hnbhd_meas : MeasurableSet (shellNeighborhood r) := by
    have heq : shellNeighborhood r = ⋃ u ∈ shellU, Metric.closedBall u r := by
      ext ξ; simp [shellNeighborhood, Metric.mem_closedBall]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun _ _ => Metric.isClosed_closedBall.measurableSet
  have hκ_supp : κ (shellNeighborhood r)ᶜ = 0 := by
    have hdir_zero : ∀ w : E4, w ∈ shellNeighborhood r →
        Measure.dirac w (shellNeighborhood r)ᶜ = 0 := fun w hw => by
      rw [Measure.dirac_apply' _ hnbhd_meas.compl]; simp [hw]
    have hpairs0 : μ_pairs (shellNeighborhood r)ᶜ = 0 := by
      simp only [μ_pairs, Measure.smul_apply, finset_sum_measure_apply, smul_eq_mul]
      have hterm : ∀ i : Fin 3, ∀ u ∈ Ucls i, ∀ v ∈ Ucls i,
          Measure.dirac (u + r • v) (shellNeighborhood r)ᶜ = 0 := fun i u hu v hv => by
        apply hdir_zero
        refine ⟨u, Ucls_subset_shellU i hu, ?_⟩
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le,
          norm_eq_one_of_mem_shellU (Ucls_subset_shellU i hv), mul_one]
      have hsum0 : ∑ i : Fin 3, (64 : ℝ≥0∞)⁻¹ * ∑ u ∈ Ucls i, ∑ v ∈ Ucls i,
          Measure.dirac (u + r • v) (shellNeighborhood r)ᶜ = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => hterm i u hu v hv, mul_zero]
      rw [hsum0, mul_zero]
    have hrot0 : μ_rot (shellNeighborhood r)ᶜ = 0 := by
      simp only [μ_rot, Measure.smul_apply, finset_sum_measure_apply, smul_eq_mul]
      have hterm : ∀ i : Fin 3, ∀ u ∈ Ucls i, ∀ v ∈ Ucls i,
          (circleProb.map (fun θ => u + r • RrotT δ θ v)) (shellNeighborhood r)ᶜ = 0 := by
        intro i u hu v hv
        rw [Measure.map_apply (hrot_meas u v) hnbhd_meas.compl]
        have hempty : (fun θ => u + r • RrotT δ θ v) ⁻¹' (shellNeighborhood r)ᶜ = ∅ := by
          ext θ; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
          refine ⟨u, Ucls_subset_shellU i hu, ?_⟩
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le,
            norm_RrotT hδ0 hδ1, norm_eq_one_of_mem_shellU (Ucls_subset_shellU i hv), mul_one]
        rw [hempty, measure_empty]
      have hsum0 : ∑ i : Fin 3, (64 : ℝ≥0∞)⁻¹ * ∑ u ∈ Ucls i, ∑ v ∈ Ucls i,
          (circleProb.map (fun θ => u + r • RrotT δ θ v)) (shellNeighborhood r)ᶜ = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => hterm i u hu v hv, mul_zero]
      rw [hsum0, mul_zero]
    have hshrunk0 : μ_shrunk (shellNeighborhood r)ᶜ = 0 := by
      simp only [μ_shrunk, Measure.smul_apply, finset_sum_measure_apply, smul_eq_mul]
      have hterm : ∀ u ∈ shellU, Measure.dirac ((1 - r) • u) (shellNeighborhood r)ᶜ = 0 := fun u hu => by
        apply hdir_zero
        refine ⟨u, hu, ?_⟩
        rw [dist_eq_norm, show (1 - r) • u - u = (-r) • u by module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr0, norm_eq_one_of_mem_shellU hu, mul_one]
      rw [Finset.sum_eq_zero hterm, mul_zero]
    simp [κ, hpairs0, hrot0, hshrunk0]
  -- Evaluate `fourierCos κ x`
  have hfc_κ : ∀ x : E4, (1 + 3 * fourierCos κ x) / 4 = Bcirc r K δ x := by
    intro x
    let cfun (ξ : E4) : ℝ := Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)
    have hcfun_cont : Continuous cfun := by
      unfold cfun; fun_prop
    have hcfun_bd : ∀ ξ, ‖cfun ξ‖ ≤ 1 := fun ξ => by
      simpa [cfun, Real.norm_eq_abs] using Real.abs_cos_le_one _
    have hfc_pairs : fourierCos μ_pairs x = pairT x (r • x) := by
      unfold fourierCos μ_pairs pairT
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      rw [integral_finset_sum_measure_aux fun i _ => Integrable.smul_measure
        (integrable_finset_sum_measure_aux fun u _ => integrable_finset_sum_measure_aux fun v _ =>
          integrable_dirac (by simp)) (by simp)]
      have hterm : ∀ i : Fin 3,
          ∫ ξ, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ∂
            ((64 : ℝ≥0∞)⁻¹ • ∑ u ∈ Ucls i, ∑ v ∈ Ucls i, Measure.dirac (u + r • v)) =
          Mcls i x * Mcls i (r • x) := by
        intro i
        rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
        rw [integral_finset_sum_measure_aux fun u _ => integrable_finset_sum_measure_aux fun v _ =>
          integrable_dirac (by simp)]
        have hinner : ∀ u ∈ Ucls i,
            ∫ ξ, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ∂
              (∑ v ∈ Ucls i, Measure.dirac (u + r • v)) =
            ∑ v ∈ Ucls i, Real.cos (2 * Real.pi * ⟪x, u + r • v⟫_ℝ) := fun u _ => by
          rw [integral_finset_sum_measure_aux fun v _ => integrable_dirac (by simp)]
          refine Finset.sum_congr rfl fun v _ =>
            integral_dirac' _ _ hcfun_cont.stronglyMeasurable
        rw [Finset.sum_congr rfl hinner]
        have hcos_exp : ∑ u ∈ Ucls i, ∑ v ∈ Ucls i, Real.cos (2 * Real.pi * ⟪x, u + r • v⟫_ℝ) =
            (∑ u ∈ Ucls i, Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ)) *
            (∑ v ∈ Ucls i, Real.cos (2 * Real.pi * ⟪r • x, v⟫_ℝ)) := by
          have hex : ∀ u ∈ Ucls i, ∀ v ∈ Ucls i,
              Real.cos (2 * Real.pi * ⟪x, u + r • v⟫_ℝ) =
              Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ) * Real.cos (2 * Real.pi * ⟪r • x, v⟫_ℝ) -
              Real.sin (2 * Real.pi * ⟪x, u⟫_ℝ) * Real.sin (2 * Real.pi * ⟪r • x, v⟫_ℝ) := by
            intro u _ v _
            rw [inner_add_right, inner_smul_right, inner_smul_left, mul_add]
            simpa [mul_assoc, mul_left_comm] using Real.cos_add (2 * Real.pi * ⟪x, u⟫_ℝ)
              (2 * Real.pi * (r * ⟪x, v⟫_ℝ))
          simp_rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hex u hu v hv,
            Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_sin_Ucls_eq_zero,
            mul_zero, sub_zero]
        rw [hcos_exp]
        unfold Mcls; ring
      simp_rw [hterm, Fin.sum_univ_three]; ring
    have hfc_rot : fourierCos μ_rot x =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), pairT x (Rrot δ θ (r • x)) := by
      unfold fourierCos μ_rot
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
      have hint_map : ∀ u v : E4, Integrable cfun (circleProb.map (fun θ => u + r • RrotT δ θ v)) :=
        fun u v => by
          have : IsProbabilityMeasure (circleProb.map (fun θ => u + r • RrotT δ θ v)) :=
            ⟨by rw [Measure.map_apply (hrot_meas u v) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
          exact Integrable.of_bound hcfun_cont.aestronglyMeasurable 1 (ae_of_all _ hcfun_bd)
      rw [integral_finset_sum_measure_aux fun i _ => Integrable.smul_measure
        (integrable_finset_sum_measure_aux fun u _ => integrable_finset_sum_measure_aux fun v _ =>
          hint_map u v) (by simp)]
      have hterm : ∀ i : Fin 3,
          ∫ ξ, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ∂
            ((64 : ℝ≥0∞)⁻¹ • ∑ u ∈ Ucls i, ∑ v ∈ Ucls i,
              circleProb.map (fun θ => u + r • RrotT δ θ v)) =
          (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Mcls i x * Mcls i (Rrot δ θ (r • x)) := by
        intro i
        rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
        rw [integral_finset_sum_measure_aux fun u _ => integrable_finset_sum_measure_aux fun v _ =>
          hint_map u v]
        have hinner : ∀ u ∈ Ucls i,
            ∫ ξ, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ∂
              (∑ v ∈ Ucls i, circleProb.map (fun θ => u + r • RrotT δ θ v)) =
            ∑ v ∈ Ucls i, (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Real.cos (2 * Real.pi * ⟪x, u + r • RrotT δ θ v⟫_ℝ) := by
          intro u _
          rw [integral_finset_sum_measure_aux fun v _ => hint_map u v]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [integral_map (hrot_meas u v).aemeasurable hcfun_cont.aestronglyMeasurable]
          simp only [circleProb, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * Real.pi)⁻¹),
            smul_eq_mul]
          congr 1
          rw [intervalIntegral.integral_of_le (by positivity)]
        rw [Finset.sum_congr rfl hinner]
        have hpull : (64 : ℝ)⁻¹ * ∑ u ∈ Ucls i, ∑ v ∈ Ucls i,
            (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Real.cos (2 * Real.pi * ⟪x, u + r • RrotT δ θ v⟫_ℝ) =
            (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (64 : ℝ)⁻¹ * ∑ u ∈ Ucls i, ∑ v ∈ Ucls i,
                Real.cos (2 * Real.pi * ⟪x, u + r • RrotT δ θ v⟫_ℝ) := by
          have hint_uv : ∀ u v : E4, IntervalIntegrable
              (fun θ => Real.cos (2 * Real.pi * ⟪x, u + r • RrotT δ θ v⟫_ℝ)) volume 0 (2 * Real.pi) :=
            fun u v => (hcfun_cont.comp (by
              unfold RrotT Jrot; fun_prop)).intervalIntegrable _ _
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral_finset_sum_aux fun u _ =>
              intervalIntegrable_finset_sum_aux fun v _ => hint_uv u v]
          simp_rw [intervalIntegral_finset_sum_aux fun v _ => hint_uv _ v]
          have h1 : ∀ u ∈ Ucls i, ∑ v ∈ Ucls i,
              (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                Real.cos (2 * Real.pi * ⟪x, u + r • RrotT δ θ v⟫_ℝ) =
              (2 * Real.pi)⁻¹ * ∑ v ∈ Ucls i, ∫ θ in (0 : ℝ)..(2 * Real.pi),
                Real.cos (2 * Real.pi * ⟪x, u + r • RrotT δ θ v⟫_ℝ) := fun u _ => (Finset.mul_sum _ _ _).symm
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]; ring
        rw [hpull]
        congr 1
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have hcos_exp : ∑ u ∈ Ucls i, ∑ v ∈ Ucls i,
            Real.cos (2 * Real.pi * ⟪x, u + r • RrotT δ θ v⟫_ℝ) =
            (∑ u ∈ Ucls i, Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ)) *
            (∑ v ∈ Ucls i, Real.cos (2 * Real.pi * ⟪Rrot δ θ (r • x), v⟫_ℝ)) := by
          have hex : ∀ u ∈ Ucls i, ∀ v ∈ Ucls i,
              Real.cos (2 * Real.pi * ⟪x, u + r • RrotT δ θ v⟫_ℝ) =
              Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ) * Real.cos (2 * Real.pi * ⟪Rrot δ θ (r • x), v⟫_ℝ) -
              Real.sin (2 * Real.pi * ⟪x, u⟫_ℝ) * Real.sin (2 * Real.pi * ⟪Rrot δ θ (r • x), v⟫_ℝ) := by
            intro u _ v _
            have h1 : ⟪x, u + r • RrotT δ θ v⟫_ℝ = ⟪x, u⟫_ℝ + ⟪Rrot δ θ (r • x), v⟫_ℝ := by
              have hR : ⟪Rrot δ θ (r • x), v⟫_ℝ = r * ⟪x, RrotT δ θ v⟫_ℝ := by
                rw [inner_Rrot_eq_RrotT, real_inner_smul_left]
              rw [inner_add_right, inner_smul_right, hR]
            rw [h1, mul_add, Real.cos_add]
          simp_rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hex u hu v hv,
            Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_sin_Ucls_eq_zero,
            mul_zero, sub_zero]
        rw [hcos_exp]; unfold Mcls; ring
      dsimp only [cfun]
      simp_rw [hterm, Fin.sum_univ_three]
      have hint_m : ∀ i : Fin 3, IntervalIntegrable
          (fun θ => Mcls i x * Mcls i (Rrot δ θ (r • x))) volume 0 (2 * Real.pi) := fun i => by
        refine (continuous_const.mul ?_).intervalIntegrable _ _
        unfold Mcls Rrot Jrot; fun_prop
      have hsum_int :
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Mcls 0 x * Mcls 0 (Rrot δ θ (r • x))) +
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Mcls 1 x * Mcls 1 (Rrot δ θ (r • x))) +
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Mcls 2 x * Mcls 2 (Rrot δ θ (r • x))) =
          (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (Mcls 0 x * Mcls 0 (Rrot δ θ (r • x)) + Mcls 1 x * Mcls 1 (Rrot δ θ (r • x)) +
              Mcls 2 x * Mcls 2 (Rrot δ θ (r • x))) := by
        rw [intervalIntegral.integral_add ((hint_m 0).add (hint_m 1)) (hint_m 2),
          intervalIntegral.integral_add (hint_m 0) (hint_m 1)]; ring
      unfold pairT
      rw [hsum_int, intervalIntegral.integral_const_mul]
      ring
    have hfc_shrunk : fourierCos μ_shrunk x = shellM ((1 - r) • x) := by
      unfold fourierCos μ_shrunk shellM
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
        integral_finset_sum_measure_aux fun u _ => integrable_dirac (by simp), one_div]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [integral_dirac' _ _ hcfun_cont.stronglyMeasurable]
      dsimp only [cfun]
      rw [real_inner_smul_right, real_inner_smul_left]
    have hfc_all : fourierCos κ x =
        (1 - r - K * r ^ 2) * fourierCos μ_pairs x +
        (K * r ^ 2) * fourierCos μ_rot x +
        r * fourierCos μ_shrunk x := by
      unfold fourierCos κ
      have hi1 : Integrable cfun μ_pairs := Integrable.of_bound hcfun_cont.aestronglyMeasurable 1 (ae_of_all _ hcfun_bd)
      have hi2 : Integrable cfun μ_rot := Integrable.of_bound hcfun_cont.aestronglyMeasurable 1 (ae_of_all _ hcfun_bd)
      have hi3 : Integrable cfun μ_shrunk := Integrable.of_bound hcfun_cont.aestronglyMeasurable 1 (ae_of_all _ hcfun_bd)
      have hsm : ∀ (c : ℝ) (μ : Measure E4), 0 ≤ c →
          ∫ ξ, cfun ξ ∂(ENNReal.ofReal c • μ) = c * ∫ ξ, cfun ξ ∂μ := fun c μ hc => by
        rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
      change ∫ ξ, cfun ξ ∂(ENNReal.ofReal (1 - r - K * r ^ 2) • μ_pairs +
        ENNReal.ofReal (K * r ^ 2) • μ_rot + ENNReal.ofReal r • μ_shrunk) = _
      rw [integral_add_measure ((hi1.smul_measure ENNReal.ofReal_ne_top).add_measure
            (hi2.smul_measure ENNReal.ofReal_ne_top)) (hi3.smul_measure ENNReal.ofReal_ne_top),
          integral_add_measure (hi1.smul_measure ENNReal.ofReal_ne_top)
            (hi2.smul_measure ENNReal.ofReal_ne_top),
          hsm _ μ_pairs hwt, hsm _ μ_rot (by positivity), hsm _ μ_shrunk hr0.le]
    rw [hfc_all, hfc_pairs, hfc_rot, hfc_shrunk]
    have hD0Bar : D0Bar δ x (r • x) =
        (1 + 3 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), pairT x (Rrot δ θ (r • x)))) / 4 := by
      unfold D0Bar D0
      have hint_T : IntervalIntegrable (fun θ => pairT x (Rrot δ θ (r • x))) volume 0 (2 * Real.pi) := by
        refine Continuous.intervalIntegrable ?_ _ _
        unfold pairT Mcls Rrot Jrot; fun_prop
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const
        (hint_T.const_mul 3), intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp only [sub_zero, smul_eq_mul]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp
    unfold Bcirc Bfun D0 shellH
    rw [hD0Bar]; ring
  -- Now `worstCost r = sInf {v | ∃ h, Admissible h ∧ v = sSup (h '' shellNeighborhood r)}`:
  -- Show `L_lb ≤ sSup (h '' shellNeighborhood r)` for every admissible `h`!
  unfold worstCost
  refine le_csInf ⟨sSup (shellH '' shellNeighborhood r), shellH, shellH_admissible, rfl⟩ ?_
  rintro v ⟨h, hh_adm, rfl⟩
  obtain ⟨hnn, lam, ⟨hprob_lam, _⟩, hlam_eq⟩ := hh_adm
  -- Fubini: `∫ ξ, h ξ ∂κ = ∫ x, Bcirc r K δ x ∂lam`
  have hfub : ∫ ξ, h ξ ∂κ = ∫ x, Bcirc r K δ x ∂lam := by
    simp_rw [hlam_eq, weightOf, fourierCos]
    have hjoint : Integrable (Function.uncurry fun ξ x : E4 => Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ)) (κ.prod lam) :=
      Integrable.of_bound (by unfold Function.uncurry; fun_prop) 1 (ae_of_all _ fun p => by
        simpa [Real.norm_eq_abs, Function.uncurry] using Real.abs_cos_le_one _)
    have hswap := integral_integral_swap hjoint
    have hcomm : ∀ x ξ : E4, Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) = Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) :=
      fun x ξ => by rw [real_inner_comm]
    have h1 : ∫ ξ, (1 + 3 * ∫ x, Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) ∂lam) / 4 ∂κ =
        (1 + 3 * ∫ ξ, (∫ x, Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) ∂lam) ∂κ) / 4 := by
      have hint_fc : Integrable (fun ξ => ∫ x, Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) ∂lam) κ :=
        Integrable.of_bound (fourierCos_continuous (μ := lam)).aestronglyMeasurable 1
          (ae_of_all _ fun ξ => by simpa [Real.norm_eq_abs, fourierCos] using fourierCos_abs_le_one (μ := lam) ξ)
      rw [integral_div, integral_add (integrable_const _) (hint_fc.const_mul 3),
        integral_const, integral_const_mul, probReal_univ, smul_eq_mul, mul_one]
    have h2 : ∫ x, Bcirc r K δ x ∂lam =
        (1 + 3 * ∫ x, (∫ ξ, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ∂κ) ∂lam) / 4 := by
      simp_rw [← hfc_κ, fourierCos]
      have hint_fc : Integrable (fun x => ∫ ξ, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ∂κ) lam :=
        Integrable.of_bound (fourierCos_continuous (μ := κ)).aestronglyMeasurable 1
          (ae_of_all _ fun x => by simpa [Real.norm_eq_abs, fourierCos] using fourierCos_abs_le_one (μ := κ) x)
      rw [integral_div, integral_add (integrable_const _) (hint_fc.const_mul 3),
        integral_const, integral_const_mul, probReal_univ, smul_eq_mul, mul_one]
    rw [h1, h2, hswap]
    congr 2; congr 1
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun ξ => hcomm x ξ))
  have hL_le_int : L_lb ≤ ∫ ξ, h ξ ∂κ := by
    rw [hfub]
    have hint_B : Integrable (Bcirc r K δ) lam := by
      have hrew : Bcirc r K δ = fun x => (1 + 3 * fourierCos κ x) / 4 :=
        funext fun x => (hfc_κ x).symm
      rw [hrew]
      refine Integrable.of_bound ((continuous_const.add (continuous_const.mul
        (fourierCos_continuous (μ := κ)))).div_const 4).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hfc := abs_le.mp (fourierCos_abs_le_one (μ := κ) x)
      constructor <;> linarith
    calc L_lb = ∫ _x, L_lb ∂lam := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ x, Bcirc r K δ x ∂lam := integral_mono (integrable_const _) hint_B hlb
  have hint_le_sup : ∫ ξ, h ξ ∂κ ≤ sSup (h '' shellNeighborhood r) := by
    have hbdd : BddAbove (h '' shellNeighborhood r) := ⟨1, by rintro _ ⟨ξ, _, rfl⟩; exact admissible_le_one ⟨hnn, lam, ⟨hprob_lam, ‹_›⟩, hlam_eq⟩ ξ⟩
    have hint_h : Integrable h κ :=
      Integrable.of_bound (admissible_continuous ⟨hnn, lam, ⟨hprob_lam, ‹_›⟩, hlam_eq⟩).aestronglyMeasurable 1
        (ae_of_all _ fun ξ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hnn ξ)]
          exact admissible_le_one ⟨hnn, lam, ⟨hprob_lam, ‹_›⟩, hlam_eq⟩ ξ)
    have hae : ∀ᵐ ξ ∂κ, h ξ ≤ sSup (h '' shellNeighborhood r) := by
      have hmem : ∀ᵐ ξ ∂κ, ξ ∈ shellNeighborhood r := by
        rw [ae_iff]; exact hκ_supp
      exact hmem.mono fun ξ hξ => le_csSup hbdd ⟨ξ, hξ, rfl⟩
    calc ∫ ξ, h ξ ∂κ ≤ ∫ _ξ, sSup (h '' shellNeighborhood r) ∂κ :=
          integral_mono_ae hint_h (integrable_const _) hae
      _ = sSup (h '' shellNeighborhood r) := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact hL_le_int.trans hint_le_sup

/-! ## 7. Bounded-`x` Correction, Rotation Gain `(D)`, and Odd-Shift Reduction `(E)` -/

private lemma D0Bar_sub_D0_bounded {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (x y : E4) :
    |D0Bar δ x y - D0 x y| ≤ 25 * Real.pi ^ 4 * δ * ‖y‖ ^ 4 := by
  -- Use `Mcls i (Rrot δ θ y) - Mcls i y = (1/8) ∑ u ∈ Ucls i, (cosRem b - cosRem a)`!
  have hM_avg : ∀ i : Fin 3,
      |(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Mcls i (Rrot δ θ y) - Mcls i y)| ≤
        32 * Real.pi ^ 4 * δ * ‖y‖ ^ 4 := by
    intro i
    have hrew : ∀ θ : ℝ, Mcls i (Rrot δ θ y) - Mcls i y =
        (1 / 8 : ℝ) * ∑ u ∈ Ucls i,
          (cosRem (2 * Real.pi * ⟪Rrot δ θ y, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪y, u⟫_ℝ)) := fun θ => by
      rw [Mcls_eq_quad_add_rem, Mcls_eq_quad_add_rem, norm_Rrot hδ0 hδ1, Finset.sum_sub_distrib]
      ring
    simp_rw [hrew]
    have hint_u : ∀ u : E4, IntervalIntegrable
        (fun θ => cosRem (2 * Real.pi * ⟪Rrot δ θ y, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪y, u⟫_ℝ))
        volume 0 (2 * Real.pi) := fun u => by
      refine Continuous.intervalIntegrable ?_ _ _
      unfold cosRem Rrot Jrot; fun_prop
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_finset_sum_aux fun u _ => hint_u u,
      ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ (1 / 8), mul_assoc, Finset.mul_sum]
    refine (abs_mul _ _).le.trans ?_
    rw [abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    have hterm : ∀ u ∈ Ucls i,
        |(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (cosRem (2 * Real.pi * ⟪Rrot δ θ y, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪y, u⟫_ℝ))| ≤
          32 * Real.pi ^ 4 * δ * ‖y‖ ^ 4 := by
      intro u hu
      set a : ℝ := 2 * Real.pi * ⟪y, u⟫_ℝ
      let b (θ : ℝ) : ℝ := 2 * Real.pi * ⟪Rrot δ θ y, u⟫_ℝ
      have ha_le : |a| ≤ 2 * Real.pi * ‖y‖ := by
        dsimp [a]; rw [abs_mul, abs_of_pos (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |⟪y, u⟫_ℝ| ≤ ‖y‖ * ‖u‖ := abs_real_inner_le_norm y u
          _ = ‖y‖ := by rw [norm_eq_one_of_mem_shellU (Ucls_subset_shellU i hu), mul_one]
      have hb_le : ∀ θ, |b θ| ≤ 2 * Real.pi * ‖y‖ := fun θ => by
        dsimp [b]; rw [abs_mul, abs_of_pos (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |⟪Rrot δ θ y, u⟫_ℝ| ≤ ‖Rrot δ θ y‖ * ‖u‖ := abs_real_inner_le_norm _ u
          _ = ‖y‖ := by rw [norm_Rrot hδ0 hδ1, norm_eq_one_of_mem_shellU (Ucls_subset_shellU i hu), mul_one]
      have hsplit : ∀ θ, cosRem (2 * Real.pi * ⟪Rrot δ θ y, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪y, u⟫_ℝ) =
          (-Real.sin a + a) * (b θ - a) + (cosRem (b θ) - cosRem a - (-Real.sin a + a) * (b θ - a)) :=
        fun _ => by dsimp [a, b]; ring
      have hint1 : IntervalIntegrable (fun θ => (-Real.sin a + a) * (b θ - a)) volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (by unfold b Rrot Jrot; fun_prop) _ _
      have hint2 : IntervalIntegrable
          (fun θ => cosRem (b θ) - cosRem a - (-Real.sin a + a) * (b θ - a)) volume 0 (2 * Real.pi) :=
        (hint_u u).sub hint1
      rw [intervalIntegral.integral_congr fun θ _ => hsplit θ,
        intervalIntegral.integral_add hint1 hint2, mul_add]
      -- Linear part:
      have hlin_val : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (-Real.sin a + a) * (b θ - a) =
          (-Real.sin a + a) * (2 * Real.pi * ((Real.sqrt (1 - δ) - 1) * ⟪y, u⟫_ℝ)) := by
        have hba : ∀ θ, (-Real.sin a + a) * (b θ - a) =
            ((-Real.sin a + a) * (2 * Real.pi)) * ⟪Rrot δ θ y - y, u⟫_ℝ := fun θ => by
          dsimp [b, a]; rw [inner_sub_left]; ring
        simp_rw [hba]
        rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹,
          mul_assoc, avg_inner_Rrot_sub]
        ring
      have hlin_bd : |(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (-Real.sin a + a) * (b θ - a)| ≤
          (8 / 3 : ℝ) * Real.pi ^ 4 * δ * ‖y‖ ^ 4 := by
        rw [hlin_val, abs_mul, abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity), abs_mul]
        have h1 : |-Real.sin a + a| ≤ (2 * Real.pi * ‖y‖) ^ 3 / 6 := by
          have := (abs_cosRem_deriv_le a).trans (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) ha_le 3) (by norm_num))
          exact this
        have h2 : |Real.sqrt (1 - δ) - 1| ≤ δ := by
          have hs0 : 0 ≤ Real.sqrt (1 - δ) := Real.sqrt_nonneg _
          have hs1 : Real.sqrt (1 - δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
          have hsq : Real.sqrt (1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (sub_nonneg.mpr hδ1)
          rw [abs_of_nonpos (by linarith)]; nlinarith
        have h3 : |⟪y, u⟫_ℝ| ≤ ‖y‖ := by
          calc |⟪y, u⟫_ℝ| ≤ ‖y‖ * ‖u‖ := abs_real_inner_le_norm y u
            _ = ‖y‖ := by rw [norm_eq_one_of_mem_shellU (Ucls_subset_shellU i hu), mul_one]
        have h23 : 2 * Real.pi * (|Real.sqrt (1 - δ) - 1| * |⟪y, u⟫_ℝ|) ≤ 2 * Real.pi * (δ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (abs_nonneg _) hδ0) (by positivity)
        calc |-Real.sin a + a| * (2 * Real.pi * (|Real.sqrt (1 - δ) - 1| * |⟪y, u⟫_ℝ|))
            ≤ ((2 * Real.pi * ‖y‖) ^ 3 / 6) * (2 * Real.pi * (δ * ‖y‖)) :=
              mul_le_mul h1 h23 (by positivity) (by positivity)
          _ = (8 / 3 : ℝ) * Real.pi ^ 4 * δ * ‖y‖ ^ 4 := by ring
      -- Quadratic remainder part:
      have hquad_bd : |(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (cosRem (b θ) - cosRem a - (-Real.sin a + a) * (b θ - a))| ≤
          8 * Real.pi ^ 4 * δ * ‖y‖ ^ 4 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            |cosRem (b θ) - cosRem a - (-Real.sin a + a) * (b θ - a)| ≤
              8 * Real.pi ^ 4 * δ * ‖y‖ ^ 4 := fun θ _ => by
          have h1 := cosRem_taylor_bound a (b θ)
          have hM : max |a| |b θ| ≤ 2 * Real.pi * ‖y‖ := max_le ha_le (hb_le θ)
          have hM2 : (max |a| |b θ|) ^ 2 ≤ (2 * Real.pi * ‖y‖) ^ 2 :=
            pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hM 2
          have hba_sq : (b θ - a) ^ 2 ≤ 8 * Real.pi ^ 2 * δ * ‖y‖ ^ 2 := by
            have hba_eq : b θ - a = 2 * Real.pi * ⟪Rrot δ θ y - y, u⟫_ℝ := by
              dsimp [b, a]; rw [inner_sub_left]; ring
            rw [hba_eq, mul_pow]
            have hcs : ⟪Rrot δ θ y - y, u⟫_ℝ ^ 2 ≤ ‖Rrot δ θ y - y‖ ^ 2 := by
              have h := abs_real_inner_le_norm (Rrot δ θ y - y) u
              rw [norm_eq_one_of_mem_shellU (Ucls_subset_shellU i hu), mul_one] at h
              nlinarith [sq_abs ⟪Rrot δ θ y - y, u⟫_ℝ, abs_nonneg ⟪Rrot δ θ y - y, u⟫_ℝ, norm_nonneg (Rrot δ θ y - y)]
            have h2d := (norm_sq_Rrot_sub_bounds hδ0 hδ1 θ y).2
            nlinarith [sq_nonneg Real.pi]
          calc |cosRem (b θ) - cosRem a - (-Real.sin a + a) * (b θ - a)|
              ≤ (max |a| |b θ|) ^ 2 / 4 * (b θ - a) ^ 2 := h1
            _ ≤ ((2 * Real.pi * ‖y‖) ^ 2 / 4) * (8 * Real.pi ^ 2 * δ * ‖y‖ ^ 2) :=
                mul_le_mul (div_le_div_of_nonneg_right hM2 (by norm_num)) hba_sq (sq_nonneg _) (by positivity)
            _ = 8 * Real.pi ^ 4 * δ * ‖y‖ ^ 4 := by ring
        calc (2 * Real.pi)⁻¹ * |∫ θ in (0 : ℝ)..(2 * Real.pi),
                (cosRem (b θ) - cosRem a - (-Real.sin a + a) * (b θ - a))|
            ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                |cosRem (b θ) - cosRem a - (-Real.sin a + a) * (b θ - a)| :=
              mul_le_mul_of_nonneg_left
                (intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by positivity))
                (by positivity)
          _ ≤ (2 * Real.pi)⁻¹ * ∫ _θ in (0 : ℝ)..(2 * Real.pi), (8 * Real.pi ^ 4 * δ * ‖y‖ ^ 4) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact intervalIntegral.integral_mono_on (by positivity) hint2.abs
                intervalIntegrable_const hpt
          _ = 8 * Real.pi ^ 4 * δ * ‖y‖ ^ 4 := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
              have hpi : 2 * Real.pi ≠ 0 := by positivity
              field_simp
      have htot := (abs_add_le _ _).trans (add_le_add hlin_bd hquad_bd)
      have hnn : 0 ≤ Real.pi ^ 4 * δ * ‖y‖ ^ 4 := by positivity
      linarith
    calc (1 / 8 : ℝ) * ∑ u ∈ Ucls i,
            |(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (cosRem (2 * Real.pi * ⟪Rrot δ θ y, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪y, u⟫_ℝ))|
        ≤ (1 / 8 : ℝ) * ∑ _u ∈ Ucls i, (32 * Real.pi ^ 4 * δ * ‖y‖ ^ 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = 32 * Real.pi ^ 4 * δ * ‖y‖ ^ 4 := by
          rw [Finset.sum_const, Ucls_card, nsmul_eq_mul]; ring
  -- Combine the 3 classes in `D0Bar δ x y - D0 x y`
  have hdiff : D0Bar δ x y - D0 x y =
      (1 / 4 : ℝ) * (Mcls 0 x * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Mcls 0 (Rrot δ θ y) - Mcls 0 y)) +
        Mcls 1 x * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Mcls 1 (Rrot δ θ y) - Mcls 1 y)) +
        Mcls 2 x * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Mcls 2 (Rrot δ θ y) - Mcls 2 y))) := by
    unfold D0Bar D0 pairT
    have hint_m : ∀ i : Fin 3, IntervalIntegrable (fun θ => Mcls i (Rrot δ θ y) - Mcls i y) volume 0 (2 * Real.pi) :=
      fun i => Continuous.intervalIntegrable (by unfold Mcls Rrot Jrot; fun_prop) _ _
    have hrew : D0 x y = (2 * Real.pi)⁻¹ * ∫ _θ in (0 : ℝ)..(2 * Real.pi), D0 x y := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp
    have hsub : ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 + 3 * ((1 / 3 : ℝ) * (Mcls 0 x * Mcls 0 (Rrot δ θ y) + Mcls 1 x * Mcls 1 (Rrot δ θ y) +
          Mcls 2 x * Mcls 2 (Rrot δ θ y)))) / 4) -
        (1 + 3 * ((1 / 3 : ℝ) * (Mcls 0 x * Mcls 0 y + Mcls 1 x * Mcls 1 y + Mcls 2 x * Mcls 2 y))) / 4 =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 / 4 : ℝ) * (Mcls 0 x * (Mcls 0 (Rrot δ θ y) - Mcls 0 y) +
            Mcls 1 x * (Mcls 1 (Rrot δ θ y) - Mcls 1 y) +
            Mcls 2 x * (Mcls 2 (Rrot δ θ y) - Mcls 2 y)) := by
      have hconst : (1 + 3 * ((1 / 3 : ℝ) * (Mcls 0 x * Mcls 0 y + Mcls 1 x * Mcls 1 y + Mcls 2 x * Mcls 2 y))) / 4 =
          (2 * Real.pi)⁻¹ * ∫ _θ in (0 : ℝ)..(2 * Real.pi),
            (1 + 3 * ((1 / 3 : ℝ) * (Mcls 0 x * Mcls 0 y + Mcls 1 x * Mcls 1 y + Mcls 2 x * Mcls 2 y))) / 4 := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        field_simp
      conv_lhs => rhs; rw [hconst]
      rw [← mul_sub, ← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by unfold Mcls Rrot Jrot; fun_prop) _ _)
        intervalIntegrable_const]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => by ring
    rw [hsub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        (((hint_m 0).const_mul _).add ((hint_m 1).const_mul _))
        ((hint_m 2).const_mul _),
      intervalIntegral.integral_add ((hint_m 0).const_mul _) ((hint_m 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity)]
  have h3 : ∀ i : Fin 3,
      |Mcls i x * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Mcls i (Rrot δ θ y) - Mcls i y))| ≤
        32 * Real.pi ^ 4 * δ * ‖y‖ ^ 4 := fun i => by
    rw [abs_mul]
    calc _ ≤ 1 * (32 * Real.pi ^ 4 * δ * ‖y‖ ^ 4) :=
          mul_le_mul (Mcls_abs_le_one i x) (hM_avg i) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hsum := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (h3 0) (h3 1))) (h3 2))
  have hnn : 0 ≤ Real.pi ^ 4 * δ * ‖y‖ ^ 4 := by positivity
  linarith

/-! ### Rotation Gain `(D)` for Large `a` and Small `a` -/

private lemma dualD4_pair_infDist_lb {z1 z2 : E4} {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 2)
    (heq : dist z1 z2 = d) :
    d ^ 2 / 4 ≤ (Metric.infDist z1 dualD4 ^ 2 + Metric.infDist z2 dualD4 ^ 2) / 2 := by
  obtain ⟨p1, hp1, hd1, _⟩ := exists_nearest_dualD4 z1
  obtain ⟨p2, hp2, hd2, _⟩ := exists_nearest_dualD4 z2
  have hsum_ge : d ≤ dist z1 p1 + dist z2 p2 := by
    by_cases hpeq : p1 = p2
    · subst hpeq
      have htri := dist_triangle z1 p1 z2
      rw [dist_comm p1 z2] at htri; linarith
    · have hp12 : 1 ≤ dist p1 p2 := by
        rw [dist_eq_norm]
        exact norm_ge_one_of_mem_dualD4_ne_zero (dualD4_sub hp1 hp2) (sub_ne_zero.mpr hpeq)
      have htri : dist p1 p2 ≤ dist p1 z1 + dist z1 z2 + dist z2 p2 := by
        have h1 := dist_triangle p1 z1 p2
        have h2 := dist_triangle z1 z2 p2
        linarith
      rw [dist_comm p1 z1] at htri
      linarith
  rw [hd1, hd2] at hsum_ge
  nlinarith [sq_nonneg (Metric.infDist z1 dualD4 - Metric.infDist z2 dualD4)]

private lemma D0Bar_large_a_lower {cP : ℝ} (hcP_pos : 0 < cP)
    (hcP : ∀ x z : E4, cP * (Metric.infDist z dualD4) ^ 2 ≤ D0 x z)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (x y : E4) (hy : y ≠ 0) :
    cP * (min (Real.sqrt δ * ‖y‖) (1 / 2)) ^ 2 / 4 ≤ D0Bar δ x y := by
  set a : ℝ := Real.sqrt δ * ‖y‖
  have ha_pos : 0 < a := mul_pos (Real.sqrt_pos.mpr hδ0) (norm_pos_iff.mpr hy)
  set d : ℝ := min a (1 / 2)
  have hd_pos : 0 < d := lt_min ha_pos (by norm_num)
  have hd_le_half : d ≤ 1 / 2 := min_le_right _ _
  have hd_le_a : d ≤ a := min_le_left _ _
  let s : ℝ := d / (2 * a)
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  let α : ℝ := 2 * Real.arcsin s
  have hsin_half : Real.sin (α / 2) = s := by
    have : α / 2 = Real.arcsin s := by dsimp [α]; ring
    rw [this, Real.sin_arcsin (by linarith) hs1]
  have hdist_eq : ∀ θ : ℝ, dist (Rrot δ θ y) (Rrot δ (θ + α) y) = d := fun θ => by
    rw [dist_eq_norm, norm_Rrot_sub_shift hδ0.le, hsin_half, abs_of_nonneg hs0]
    dsimp [s, a]
    have ha_ne : Real.sqrt δ * ‖y‖ ≠ 0 := ha_pos.ne'
    field_simp
  -- By `2π`-periodicity of `θ ↦ D0 x (Rrot δ θ y)`, `D0Bar δ x y = avg_θ D0 x (Rrot δ (θ + α) y)`!
  have hper : Function.Periodic (fun θ => D0 x (Rrot δ θ y)) (2 * Real.pi) := fun θ => by
    dsimp only
    have hR : Rrot δ (θ + 2 * Real.pi) y = Rrot δ θ y := by
      unfold Rrot Jrot; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [hR]
  have hint_D0 : IntervalIntegrable (fun θ => D0 x (Rrot δ θ y)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by unfold D0 pairT Mcls Rrot Jrot; fun_prop) _ _
  have hint_shift : ∫ θ in (0 : ℝ)..(2 * Real.pi), D0 x (Rrot δ (θ + α) y) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), D0 x (Rrot δ θ y) := by
    rw [intervalIntegral.integral_comp_add_right (fun θ => D0 x (Rrot δ θ y)) α, zero_add,
      add_comm (2 * Real.pi) α]
    simpa using hper.intervalIntegral_add_eq α 0
  have havg : D0Bar δ x y =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (D0 x (Rrot δ θ y) + D0 x (Rrot δ (θ + α) y)) / 2 := by
    unfold D0Bar
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add hint_D0
        (Continuous.intervalIntegrable (by unfold D0 pairT Mcls Rrot Jrot; fun_prop) _ _),
      hint_shift]
    ring
  rw [havg]
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      cP * d ^ 2 / 4 ≤ (D0 x (Rrot δ θ y) + D0 x (Rrot δ (θ + α) y)) / 2 := fun θ _ => by
    have h1 := hcP x (Rrot δ θ y)
    have h2 := hcP x (Rrot δ (θ + α) y)
    have h3 := dualD4_pair_infDist_lb hd_pos.le hd_le_half (hdist_eq θ)
    nlinarith
  calc cP * d ^ 2 / 4
      = (2 * Real.pi)⁻¹ * ∫ _θ in (0 : ℝ)..(2 * Real.pi), (cP * d ^ 2 / 4) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        field_simp
    _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (D0 x (Rrot δ θ y) + D0 x (Rrot δ (θ + α) y)) / 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact intervalIntegral.integral_mono_on (by positivity)
          intervalIntegrable_const
          (Continuous.intervalIntegrable (by unfold D0 pairT Mcls Rrot Jrot; fun_prop) _ _) hpt

private lemma shellH_rot_diff_near_e0 {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (w y : E4)
    (g : E4 ≃ₗᵢ[ℝ] E4) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (shellH (stdBasis 0 + w + g (Rrot δ θ y - y)) - shellH (stdBasis 0 + w)) ≥
      Real.pi ^ 2 / 8 * δ * ‖y‖ ^ 2 -
      Real.pi ^ 2 / 4 * ‖w‖ * δ * ‖y‖ -
      (2 * Real.pi ^ 4 * ‖w‖ ^ 3 * δ * ‖y‖ +
       6 * Real.pi ^ 4 * (‖w‖ + Real.sqrt (2 * δ) * ‖y‖) ^ 2 * δ * ‖y‖ ^ 2) := by
  let h (θ : ℝ) : E4 := g (Rrot δ θ y - y)
  have hh_sq : ∀ θ, δ * ‖y‖ ^ 2 ≤ ‖h θ‖ ^ 2 ∧ ‖h θ‖ ^ 2 ≤ 2 * δ * ‖y‖ ^ 2 := fun θ => by
    dsimp [h]; rw [g.norm_map]; exact norm_sq_Rrot_sub_bounds hδ0 hδ1 θ y
  have hh_norm : ∀ θ, ‖h θ‖ ≤ Real.sqrt (2 * δ) * ‖y‖ := fun θ => by
    have h2 := (hh_sq θ).2
    have hrhs : (Real.sqrt (2 * δ) * ‖y‖) ^ 2 = 2 * δ * ‖y‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [norm_nonneg (h θ), show 0 ≤ Real.sqrt (2 * δ) * ‖y‖ by positivity]
  have havg_inner : ∀ v : E4,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪h θ, v⟫_ℝ =
      (Real.sqrt (1 - δ) - 1) * ⟪g y, v⟫_ℝ := fun v => by
    have h1 : ∀ θ, ⟪h θ, v⟫_ℝ = ⟪Rrot δ θ y - y, g.symm v⟫_ℝ := fun θ => by
      dsimp [h]
      conv_rhs => rw [← g.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    simp_rw [h1, avg_inner_Rrot_sub]
    conv_lhs => rw [← g.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  have hs_le : |Real.sqrt (1 - δ) - 1| ≤ δ := by
    have hs0 : 0 ≤ Real.sqrt (1 - δ) := Real.sqrt_nonneg _
    have hs1 : Real.sqrt (1 - δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have hsq : Real.sqrt (1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (sub_nonneg.mpr hδ1)
    rw [abs_of_nonpos (by linarith)]; nlinarith
  -- Expand `shellH (e0 + w + h θ) - shellH (e0 + w)` using `shellH_near_e0_exact`!
  have hexp : ∀ θ, shellH (stdBasis 0 + w + h θ) - shellH (stdBasis 0 + w) =
      Real.pi ^ 2 / 8 * (2 * ⟪w, h θ⟫_ℝ + ‖h θ‖ ^ 2) +
      (1 / 32 : ℝ) * (∑ u ∈ Ucls 0, (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ)) -
        ∑ u ∈ Ucls 1, (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ)) -
        ∑ u ∈ Ucls 2, (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ))) := by
    intro θ
    rw [add_assoc (stdBasis 0) w (h θ), shellH_near_e0_exact (w + h θ), shellH_near_e0_exact w,
      norm_add_sq_real]
    simp only [Finset.sum_sub_distrib]; ring
  -- Bound each `u ∈ shellU` remainder difference average!
  have hrem_u : ∀ u ∈ shellU,
      |(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ))| ≤
        (8 / 3 : ℝ) * Real.pi ^ 4 * ‖w‖ ^ 3 * δ * ‖y‖ +
        8 * Real.pi ^ 4 * (‖w‖ + Real.sqrt (2 * δ) * ‖y‖) ^ 2 * δ * ‖y‖ ^ 2 := by
    intro u hu
    set a : ℝ := 2 * Real.pi * ⟪w, u⟫_ℝ
    let b (θ : ℝ) : ℝ := 2 * Real.pi * ⟪w + h θ, u⟫_ℝ
    have ha_le : |a| ≤ 2 * Real.pi * ‖w‖ := by
      dsimp [a]; rw [abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |⟪w, u⟫_ℝ| ≤ ‖w‖ * ‖u‖ := abs_real_inner_le_norm w u
        _ = ‖w‖ := by rw [norm_eq_one_of_mem_shellU hu, mul_one]
    have hb_le : ∀ θ, |b θ| ≤ 2 * Real.pi * (‖w‖ + Real.sqrt (2 * δ) * ‖y‖) := fun θ => by
      dsimp [b]; rw [abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |⟪w + h θ, u⟫_ℝ| ≤ ‖w + h θ‖ * ‖u‖ := abs_real_inner_le_norm _ u
        _ = ‖w + h θ‖ := by rw [norm_eq_one_of_mem_shellU hu, mul_one]
        _ ≤ ‖w‖ + ‖h θ‖ := norm_add_le _ _
        _ ≤ ‖w‖ + Real.sqrt (2 * δ) * ‖y‖ := by linarith [hh_norm θ]
    have hsplit : ∀ θ, cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ) =
        (-Real.sin a + a) * (b θ - a) + (cosRem (b θ) - cosRem a - (-Real.sin a + a) * (b θ - a)) :=
      fun _ => by dsimp [a, b]; ring
    have hint1 : IntervalIntegrable (fun θ => (-Real.sin a + a) * (b θ - a)) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by unfold b h Rrot Jrot; fun_prop) _ _
    have hint2 : IntervalIntegrable (fun θ => cosRem (b θ) - cosRem a - (-Real.sin a + a) * (b θ - a))
        volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by unfold cosRem b h Rrot Jrot; fun_prop) _ _
    rw [intervalIntegral.integral_congr fun θ _ => hsplit θ,
      intervalIntegral.integral_add hint1 hint2, mul_add]
    have hlin_bd : |(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (-Real.sin a + a) * (b θ - a)| ≤
        (8 / 3 : ℝ) * Real.pi ^ 4 * ‖w‖ ^ 3 * δ * ‖y‖ := by
      have hba : ∀ θ, (-Real.sin a + a) * (b θ - a) =
          ((-Real.sin a + a) * (2 * Real.pi)) * ⟪h θ, u⟫_ℝ := fun θ => by
        dsimp [b, a]; rw [inner_add_left]; ring
      simp_rw [hba]
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹,
        mul_assoc, havg_inner u, abs_mul, abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity), abs_mul]
      have h1 : |-Real.sin a + a| ≤ (2 * Real.pi * ‖w‖) ^ 3 / 6 :=
        (abs_cosRem_deriv_le a).trans (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) ha_le 3) (by norm_num))
      have h3 : |⟪g y, u⟫_ℝ| ≤ ‖y‖ := by
        calc |⟪g y, u⟫_ℝ| ≤ ‖g y‖ * ‖u‖ := abs_real_inner_le_norm _ u
          _ = ‖y‖ := by rw [g.norm_map, norm_eq_one_of_mem_shellU hu, mul_one]
      have h23 : 2 * Real.pi * (|Real.sqrt (1 - δ) - 1| * |⟪g y, u⟫_ℝ|) ≤ 2 * Real.pi * (δ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hs_le h3 (abs_nonneg _) hδ0) (by positivity)
      calc |-Real.sin a + a| * (2 * Real.pi) * (|Real.sqrt (1 - δ) - 1| * |⟪g y, u⟫_ℝ|)
          = |-Real.sin a + a| * (2 * Real.pi * (|Real.sqrt (1 - δ) - 1| * |⟪g y, u⟫_ℝ|)) := by ring
        _ ≤ ((2 * Real.pi * ‖w‖) ^ 3 / 6) * (2 * Real.pi * (δ * ‖y‖)) :=
            mul_le_mul h1 h23 (by positivity) (by positivity)
        _ = (8 / 3 : ℝ) * Real.pi ^ 4 * ‖w‖ ^ 3 * δ * ‖y‖ := by ring
    have hquad_bd : |(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (cosRem (b θ) - cosRem a - (-Real.sin a + a) * (b θ - a))| ≤
        8 * Real.pi ^ 4 * (‖w‖ + Real.sqrt (2 * δ) * ‖y‖) ^ 2 * δ * ‖y‖ ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          |cosRem (b θ) - cosRem a - (-Real.sin a + a) * (b θ - a)| ≤
            8 * Real.pi ^ 4 * (‖w‖ + Real.sqrt (2 * δ) * ‖y‖) ^ 2 * δ * ‖y‖ ^ 2 := fun θ _ => by
        have h1 := cosRem_taylor_bound a (b θ)
        have hM : max |a| |b θ| ≤ 2 * Real.pi * (‖w‖ + Real.sqrt (2 * δ) * ‖y‖) :=
          max_le (ha_le.trans (by nlinarith [Real.pi_pos, show 0 ≤ Real.sqrt (2 * δ) * ‖y‖ by positivity])) (hb_le θ)
        have hM2 : (max |a| |b θ|) ^ 2 ≤ (2 * Real.pi * (‖w‖ + Real.sqrt (2 * δ) * ‖y‖)) ^ 2 :=
          pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hM 2
        have hba_sq : (b θ - a) ^ 2 ≤ 8 * Real.pi ^ 2 * δ * ‖y‖ ^ 2 := by
          have hba_eq : b θ - a = 2 * Real.pi * ⟪h θ, u⟫_ℝ := by
            dsimp [b, a]; rw [inner_add_left]; ring
          rw [hba_eq, mul_pow]
          have hcs : ⟪h θ, u⟫_ℝ ^ 2 ≤ ‖h θ‖ ^ 2 := by
            have hc := abs_real_inner_le_norm (h θ) u
            rw [norm_eq_one_of_mem_shellU hu, mul_one] at hc
            nlinarith [sq_abs ⟪h θ, u⟫_ℝ, abs_nonneg ⟪h θ, u⟫_ℝ, norm_nonneg (h θ)]
          nlinarith [(hh_sq θ).2, sq_nonneg Real.pi]
        calc |cosRem (b θ) - cosRem a - (-Real.sin a + a) * (b θ - a)|
            ≤ (max |a| |b θ|) ^ 2 / 4 * (b θ - a) ^ 2 := h1
          _ ≤ ((2 * Real.pi * (‖w‖ + Real.sqrt (2 * δ) * ‖y‖)) ^ 2 / 4) * (8 * Real.pi ^ 2 * δ * ‖y‖ ^ 2) :=
              mul_le_mul (div_le_div_of_nonneg_right hM2 (by norm_num)) hba_sq (sq_nonneg _) (by positivity)
          _ = 8 * Real.pi ^ 4 * (‖w‖ + Real.sqrt (2 * δ) * ‖y‖) ^ 2 * δ * ‖y‖ ^ 2 := by ring
      calc (2 * Real.pi)⁻¹ * |∫ θ in (0 : ℝ)..(2 * Real.pi), _|
          ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              |cosRem (b θ) - cosRem a - (-Real.sin a + a) * (b θ - a)| :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by positivity)) (by positivity)
        _ ≤ (2 * Real.pi)⁻¹ * ∫ _θ in (0 : ℝ)..(2 * Real.pi),
              (8 * Real.pi ^ 4 * (‖w‖ + Real.sqrt (2 * δ) * ‖y‖) ^ 2 * δ * ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by positivity)
              hint2.abs intervalIntegrable_const hpt) (by positivity)
        _ = 8 * Real.pi ^ 4 * (‖w‖ + Real.sqrt (2 * δ) * ‖y‖) ^ 2 * δ * ‖y‖ ^ 2 := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            have hpi : 2 * Real.pi ≠ 0 := by positivity
            field_simp
    exact (abs_add_le _ _).trans (add_le_add hlin_bd hquad_bd)
  -- Integrate `hexp` over `θ ∈ [0, 2π]`
  have hint_q : IntervalIntegrable (fun θ => Real.pi ^ 2 / 8 * (2 * ⟪w, h θ⟫_ℝ + ‖h θ‖ ^ 2)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by unfold h Rrot Jrot; fun_prop) _ _
  have hint_r : ∀ i : Fin 3, IntervalIntegrable (fun θ => ∑ u ∈ Ucls i,
      (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ))) volume 0 (2 * Real.pi) :=
    fun i => intervalIntegrable_finset_sum_aux fun u _ =>
      Continuous.intervalIntegrable (by unfold cosRem h Rrot Jrot; fun_prop) _ _
  rw [intervalIntegral.integral_congr fun θ _ => hexp θ,
    intervalIntegral.integral_add hint_q
      (((hint_r 0).sub (hint_r 1)).sub (hint_r 2) |>.const_mul _), mul_add]
  -- Lower bound the quadratic part:
  have hquad_part : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.pi ^ 2 / 8 * (2 * ⟪w, h θ⟫_ℝ + ‖h θ‖ ^ 2) ≥
      Real.pi ^ 2 / 8 * δ * ‖y‖ ^ 2 - Real.pi ^ 2 / 4 * ‖w‖ * δ * ‖y‖ := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by unfold h Rrot Jrot; fun_prop) _ _)
        (Continuous.intervalIntegrable (by unfold h Rrot Jrot; fun_prop) _ _),
      intervalIntegral.integral_const_mul]
    have hlin : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪w, h θ⟫_ℝ =
        (Real.sqrt (1 - δ) - 1) * ⟪g y, w⟫_ℝ := by
      rw [intervalIntegral.integral_congr fun θ _ => real_inner_comm (h θ) w]
      exact havg_inner w
    have hlin_lb : -(δ * ‖w‖ * ‖y‖) ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪w, h θ⟫_ℝ := by
      rw [hlin]
      have hab : |(Real.sqrt (1 - δ) - 1) * ⟪g y, w⟫_ℝ| ≤ δ * ‖w‖ * ‖y‖ := by
        rw [abs_mul]
        have hcs : |⟪g y, w⟫_ℝ| ≤ ‖y‖ * ‖w‖ := by
          calc |⟪g y, w⟫_ℝ| ≤ ‖g y‖ * ‖w‖ := abs_real_inner_le_norm _ _
            _ = ‖y‖ * ‖w‖ := by rw [g.norm_map]
        calc _ ≤ δ * (‖y‖ * ‖w‖) := mul_le_mul hs_le hcs (abs_nonneg _) hδ0
          _ = δ * ‖w‖ * ‖y‖ := by ring
      exact (abs_le.mp hab).1
    have hsq_lb : δ * ‖y‖ ^ 2 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h θ‖ ^ 2 := by
      calc δ * ‖y‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ _θ in (0 : ℝ)..(2 * Real.pi), (δ * ‖y‖ ^ 2) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            have hpi : 2 * Real.pi ≠ 0 := by positivity
            field_simp
        _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h θ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by positivity)
              intervalIntegrable_const
              (Continuous.intervalIntegrable (by unfold h Rrot Jrot; fun_prop) _ _)
              fun θ _ => (hh_sq θ).1) (by positivity)
    have hrew : (2 * Real.pi)⁻¹ * (Real.pi ^ 2 / 8 *
        (2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪w, h θ⟫_ℝ) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h θ‖ ^ 2)) =
        Real.pi ^ 2 / 8 * (2 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪w, h θ⟫_ℝ) +
          (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h θ‖ ^ 2) := by ring
    rw [hrew]; nlinarith [sq_nonneg Real.pi]
  -- Bound the remainder part (sum of 24 terms × `1/32` = `3/4` × bound):
  have hrem_cls : ∀ i : Fin 3,
      |(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ u ∈ Ucls i,
          (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ))| ≤
        8 * ((8 / 3 : ℝ) * Real.pi ^ 4 * ‖w‖ ^ 3 * δ * ‖y‖ +
          8 * Real.pi ^ 4 * (‖w‖ + Real.sqrt (2 * δ) * ‖y‖) ^ 2 * δ * ‖y‖ ^ 2) := fun i => by
    rw [intervalIntegral_finset_sum_aux fun u _ =>
        Continuous.intervalIntegrable (by unfold cosRem h Rrot Jrot; fun_prop) _ _,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ u ∈ Ucls i, |(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), _|
        ≤ ∑ _u ∈ Ucls i, _ := Finset.sum_le_sum fun u hu => hrem_u u (Ucls_subset_shellU i hu)
      _ = _ := by rw [Finset.sum_const, Ucls_card, nsmul_eq_mul]; rfl
  have hrem_part :
      |(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 / 32 : ℝ) * (∑ u ∈ Ucls 0, (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ)) -
          ∑ u ∈ Ucls 1, (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ)) -
          ∑ u ∈ Ucls 2, (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ)))| ≤
      2 * Real.pi ^ 4 * ‖w‖ ^ 3 * δ * ‖y‖ +
      6 * Real.pi ^ 4 * (‖w‖ + Real.sqrt (2 * δ) * ‖y‖) ^ 2 * δ * ‖y‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((hint_r 0).sub (hint_r 1)) (hint_r 2),
      intervalIntegral.integral_sub (hint_r 0) (hint_r 1)]
    have hrew : (2 * Real.pi)⁻¹ * ((1 / 32 : ℝ) *
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ u ∈ Ucls 0, (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ))) -
         (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ u ∈ Ucls 1, (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ))) -
         (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ u ∈ Ucls 2, (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ))))) =
        (1 / 32 : ℝ) * (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ u ∈ Ucls 0, (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ))) -
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ u ∈ Ucls 1, (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ))) -
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ u ∈ Ucls 2, (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ)))) := by ring
    rw [hrew, abs_mul, abs_of_pos (by positivity)]
    have htri : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c => by
      linarith [abs_sub (a - b) c, abs_sub a b]
    have htr := htri
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ u ∈ Ucls 0, (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ)))
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ u ∈ Ucls 1, (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ)))
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ u ∈ Ucls 2, (cosRem (2 * Real.pi * ⟪w + h θ, u⟫_ℝ) - cosRem (2 * Real.pi * ⟪w, u⟫_ℝ)))
    linarith [htr, hrem_cls 0, hrem_cls 1, hrem_cls 2]
  linarith [(abs_le.mp hrem_part).1]

private lemma shellH_rot_diff_coarse {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (z0 y : E4) :
    |(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (shellH (z0 + (Rrot δ θ y - y)) - shellH z0)| ≤
      (3 * Real.pi / 2) * δ * ‖y‖ + 3 * Real.pi ^ 2 * δ * ‖y‖ ^ 2 := by
  -- For any `a, b`, `|cos b - cos a - (-sin a) * (b - a)| ≤ (b - a)² / 2`!
  have hcos_tay : ∀ a b : ℝ, |Real.cos b - Real.cos a + Real.sin a * (b - a)| ≤ (b - a) ^ 2 / 2 := by
    intro a b
    have h1 : Real.cos b - Real.cos a + Real.sin a * (b - a) =
        Real.cos a * (Real.cos (b - a) - 1) - Real.sin a * (Real.sin (b - a) - (b - a)) := by
      have hb : b = a + (b - a) := by ring
      conv_lhs => rw [hb, Real.cos_add]
      ring
    -- Simpler: use `|(cos b - cos a) - (-sin a)(b - a)| ≤ (b - a)² / 2` via 1D monotonicity on `t ↦ (t - a)² / 2 ± ...`
    have hd : ∀ t : ℝ, HasDerivAt (fun s => Real.cos s - Real.cos a + Real.sin a * (s - a))
        (-Real.sin t + Real.sin a) t := fun t => by
      have h := ((Real.hasDerivAt_cos t).sub_const (Real.cos a)).add
        (((hasDerivAt_id t).sub_const a).const_mul (Real.sin a))
      exact h.congr_deriv (by ring)
    have hlip : ∀ t : ℝ, |-Real.sin t + Real.sin a| ≤ |t - a| := fun t => by
      rw [show -Real.sin t + Real.sin a = -(Real.sin t - Real.sin a) by ring, abs_neg]
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul t a
    let F (t : ℝ) : ℝ := Real.cos t - Real.cos a + Real.sin a * (t - a)
    have hd_sub : ∀ t : ℝ, HasDerivAt (fun s => (s - a) ^ 2 / 2 - F s) ((t - a) - (-Real.sin t + Real.sin a)) t :=
      fun t => by
        have hsq : HasDerivAt (fun s => (s - a) ^ 2 / 2) (t - a) t := by
          have h := (((hasDerivAt_id' t).sub_const a).pow 2 |>.div_const 2)
          exact h.congr_deriv (by ring)
        exact hsq.sub (hd t)
    have hd_add : ∀ t : ℝ, HasDerivAt (fun s => (s - a) ^ 2 / 2 + F s) ((t - a) + (-Real.sin t + Real.sin a)) t :=
      fun t => by
        have hsq : HasDerivAt (fun s => (s - a) ^ 2 / 2) (t - a) t := by
          have h := (((hasDerivAt_id' t).sub_const a).pow 2 |>.div_const 2)
          exact h.congr_deriv (by ring)
        exact hsq.add (hd t)
    rcases le_total a b with hab | hba
    · have hup : F b ≤ (b - a) ^ 2 / 2 := by
        have hm : MonotoneOn (fun t => (t - a) ^ 2 / 2 - F t) (Set.Ici a) :=
          monotoneOn_of_deriv_nonneg (convex_Ici a) (by unfold F; fun_prop)
            (fun t _ => (hd_sub t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [(hd_sub t).deriv]
              have hl := hlip t
              rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt (by simpa using ht)))] at hl
              linarith [(abs_le.mp hl).2])
        have := hm (le_rfl : a ∈ Set.Ici a) hab hab; simp [F] at this; linarith
      have hlo : -((b - a) ^ 2 / 2) ≤ F b := by
        have hm : MonotoneOn (fun t => (t - a) ^ 2 / 2 + F t) (Set.Ici a) :=
          monotoneOn_of_deriv_nonneg (convex_Ici a) (by unfold F; fun_prop)
            (fun t _ => (hd_add t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [(hd_add t).deriv]
              have hl := hlip t
              rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt (by simpa using ht)))] at hl
              linarith [(abs_le.mp hl).1])
        have := hm (le_rfl : a ∈ Set.Ici a) hab hab; simp [F] at this; linarith
      exact abs_le.mpr ⟨hlo, hup⟩
    · have hup : F b ≤ (b - a) ^ 2 / 2 := by
        have hm : AntitoneOn (fun t => (t - a) ^ 2 / 2 - F t) (Set.Iic a) :=
          antitoneOn_of_deriv_nonpos (convex_Iic a) (by unfold F; fun_prop)
            (fun t _ => (hd_sub t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [(hd_sub t).deriv]
              have hl := hlip t
              rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (by simpa using ht)))] at hl
              linarith [(abs_le.mp hl).1])
        have := hm hba (le_rfl : a ∈ Set.Iic a) hba; simp [F] at this; linarith
      have hlo : -((b - a) ^ 2 / 2) ≤ F b := by
        have hm : AntitoneOn (fun t => (t - a) ^ 2 / 2 + F t) (Set.Iic a) :=
          antitoneOn_of_deriv_nonpos (convex_Iic a) (by unfold F; fun_prop)
            (fun t _ => (hd_add t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [(hd_add t).deriv]
              have hl := hlip t
              rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (by simpa using ht)))] at hl
              linarith [(abs_le.mp hl).2])
        have := hm hba (le_rfl : a ∈ Set.Iic a) hba; simp [F] at this; linarith
      exact abs_le.mpr ⟨hlo, hup⟩
  -- Apply `hcos_tay` to each `u ∈ shellU` in `shellH (z0 + h) - shellH z0 = (1/32) ∑ u ∈ shellU, (cos b - cos a)`!
  have hrew : ∀ θ, shellH (z0 + (Rrot δ θ y - y)) - shellH z0 =
      (1 / 32 : ℝ) * ∑ u ∈ shellU,
        (Real.cos (2 * Real.pi * ⟪z0 + (Rrot δ θ y - y), u⟫_ℝ) -
         Real.cos (2 * Real.pi * ⟪z0, u⟫_ℝ)) := fun θ => by
    unfold shellH shellM; rw [Finset.sum_sub_distrib]; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_finset_sum_aux fun u _ =>
      Continuous.intervalIntegrable (by unfold Rrot Jrot; fun_prop) _ _,
    ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ (1 / 32), mul_assoc, Finset.mul_sum,
    abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  have hs_le : |Real.sqrt (1 - δ) - 1| ≤ δ := by
    have hs0 : 0 ≤ Real.sqrt (1 - δ) := Real.sqrt_nonneg _
    have hs1 : Real.sqrt (1 - δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have hsq : Real.sqrt (1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (sub_nonneg.mpr hδ1)
    rw [abs_of_nonpos (by linarith)]; nlinarith
  have hterm : ∀ u ∈ shellU,
      |(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Real.cos (2 * Real.pi * ⟪z0 + (Rrot δ θ y - y), u⟫_ℝ) -
           Real.cos (2 * Real.pi * ⟪z0, u⟫_ℝ))| ≤
        2 * Real.pi * δ * ‖y‖ + 4 * Real.pi ^ 2 * δ * ‖y‖ ^ 2 := by
    intro u hu
    set a : ℝ := 2 * Real.pi * ⟪z0, u⟫_ℝ
    let b (θ : ℝ) : ℝ := 2 * Real.pi * ⟪z0 + (Rrot δ θ y - y), u⟫_ℝ
    have hsplit : ∀ θ, Real.cos (2 * Real.pi * ⟪z0 + (Rrot δ θ y - y), u⟫_ℝ) -
        Real.cos (2 * Real.pi * ⟪z0, u⟫_ℝ) =
        (-Real.sin a * (b θ - a)) + (Real.cos (b θ) - Real.cos a + Real.sin a * (b θ - a)) :=
      fun _ => by dsimp [a, b]; ring
    rw [intervalIntegral.integral_congr fun θ _ => hsplit θ,
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by unfold b Rrot Jrot; fun_prop) _ _)
        (Continuous.intervalIntegrable (by unfold b Rrot Jrot; fun_prop) _ _), mul_add]
    have hlin : |(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (-Real.sin a * (b θ - a))| ≤
        2 * Real.pi * δ * ‖y‖ := by
      have hba : ∀ θ, -Real.sin a * (b θ - a) = (-Real.sin a * (2 * Real.pi)) * ⟪Rrot δ θ y - y, u⟫_ℝ :=
        fun θ => by dsimp [b, a]; rw [inner_add_left]; ring
      simp_rw [hba]
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹,
        mul_assoc, avg_inner_Rrot_sub, abs_mul, abs_mul, abs_neg,
        abs_of_pos (show 0 < 2 * Real.pi by positivity), abs_mul]
      have hcs : |⟪y, u⟫_ℝ| ≤ ‖y‖ := by
        calc |⟪y, u⟫_ℝ| ≤ ‖y‖ * ‖u‖ := abs_real_inner_le_norm y u
          _ = ‖y‖ := by rw [norm_eq_one_of_mem_shellU hu, mul_one]
      have h1 : |Real.sin a| * (2 * Real.pi) ≤ 2 * Real.pi := by
        nlinarith [Real.abs_sin_le_one a, Real.pi_pos]
      have h2 : |Real.sqrt (1 - δ) - 1| * |⟪y, u⟫_ℝ| ≤ δ * ‖y‖ :=
        mul_le_mul hs_le hcs (abs_nonneg _) hδ0
      calc |Real.sin a| * (2 * Real.pi) * (|Real.sqrt (1 - δ) - 1| * |⟪y, u⟫_ℝ|)
          ≤ (2 * Real.pi) * (δ * ‖y‖) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 * Real.pi * δ * ‖y‖ := by ring
    have hquad : |(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos (b θ) - Real.cos a + Real.sin a * (b θ - a))| ≤ 4 * Real.pi ^ 2 * δ * ‖y‖ ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          |Real.cos (b θ) - Real.cos a + Real.sin a * (b θ - a)| ≤ 4 * Real.pi ^ 2 * δ * ‖y‖ ^ 2 := fun θ _ => by
        have h1 := hcos_tay a (b θ)
        have hba : b θ - a = 2 * Real.pi * ⟪Rrot δ θ y - y, u⟫_ℝ := by
          dsimp [b, a]; rw [inner_add_left]; ring
        have hsq : (b θ - a) ^ 2 ≤ 8 * Real.pi ^ 2 * δ * ‖y‖ ^ 2 := by
          rw [hba, mul_pow]
          have hcs : ⟪Rrot δ θ y - y, u⟫_ℝ ^ 2 ≤ ‖Rrot δ θ y - y‖ ^ 2 := by
            have hc := abs_real_inner_le_norm (Rrot δ θ y - y) u
            rw [norm_eq_one_of_mem_shellU hu, mul_one] at hc
            nlinarith [sq_abs ⟪Rrot δ θ y - y, u⟫_ℝ, abs_nonneg ⟪Rrot δ θ y - y, u⟫_ℝ, norm_nonneg (Rrot δ θ y - y)]
          nlinarith [(norm_sq_Rrot_sub_bounds hδ0 hδ1 θ y).2, sq_nonneg Real.pi]
        linarith
      calc (2 * Real.pi)⁻¹ * |∫ θ in (0 : ℝ)..(2 * Real.pi), _|
          ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              |Real.cos (b θ) - Real.cos a + Real.sin a * (b θ - a)| :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by positivity)) (by positivity)
        _ ≤ (2 * Real.pi)⁻¹ * ∫ _θ in (0 : ℝ)..(2 * Real.pi), (4 * Real.pi ^ 2 * δ * ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by positivity)
              (Continuous.intervalIntegrable (by unfold b Rrot Jrot; fun_prop) _ _)
              intervalIntegrable_const hpt) (by positivity)
        _ = 4 * Real.pi ^ 2 * δ * ‖y‖ ^ 2 := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            have hpi : 2 * Real.pi ≠ 0 := by positivity
            field_simp
    exact (abs_add_le _ _).trans (add_le_add hlin hquad)
  calc (1 / 32 : ℝ) * ∑ u ∈ shellU, |(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), _|
      ≤ (1 / 32 : ℝ) * ∑ _u ∈ shellU, (2 * Real.pi * δ * ‖y‖ + 4 * Real.pi ^ 2 * δ * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (3 * Real.pi / 2) * δ * ‖y‖ + 3 * Real.pi ^ 2 * δ * ‖y‖ ^ 2 := by
        rw [Finset.sum_const, shellU_card, nsmul_eq_mul]; ring

set_option maxHeartbeats 600000 in
private lemma rotation_gain_D (C_near : ℝ) (hCn : 0 < C_near) :
    ∃ c1 rD : ℝ, 0 < c1 ∧ 0 < rD ∧
      ∀ r δ : ℝ, 0 < r → r ≤ rD → 0 ≤ δ → δ ≤ 1 →
        ∀ x y p q : E4, p ∈ dualD4 → q ∈ dualD4 → p - q ∈ dualMinusD4 → q ≠ 0 →
          dist x p ≤ C_near * r → dist y q ≤ C_near * r →
          D0 x y ≤ Real.pi ^ 2 / 2 * r ^ 2 →
          c1 * min 1 (δ * ‖q‖ ^ 2) ≤ D0Bar δ x y - D0 x y := by
  obtain ⟨cP, hcP_pos, hcP⟩ := D0_ge_infDist_sq
  -- Small-`a` threshold `a0` where `6 π⁴ (√2 a0)² ≤ π² / 64`, i.e., `a0 := 1 / (64 * π)`
  let a0 : ℝ := min (1 / 4) (1 / (64 * Real.pi))
  have ha0_pos : 0 < a0 := by positivity
  let c1 : ℝ := min (Real.pi ^ 2 / 256) (cP * a0 ^ 2 / 8)
  have hc1_pos : 0 < c1 := by positivity
  let rD : ℝ := min (1 / (8 * C_near + 8)) (min (1 / (1000 * Real.pi ^ 2 * (C_near + 1) ^ 3 + 1))
    (Real.sqrt (cP * a0 ^ 2 / (8 * Real.pi ^ 2))))
  have hrD_pos : 0 < rD := by positivity
  refine ⟨c1, rD, hc1_pos, hrD_pos, fun r δ hr0 hrrD hδ0 hδ1 x y p q hp hq hpq hqne hxp hyq hD0_le => ?_⟩
  by_cases hδ_zero : δ = 0
  · subst hδ_zero
    have hR0 : ∀ θ, Rrot 0 θ y = y := fun θ => by simp [Rrot]
    have hbar : D0Bar 0 x y = D0 x y := by
      unfold D0Bar
      simp_rw [hR0]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp
    rw [hbar, sub_self, zero_mul, min_eq_right zero_le_one, mul_zero]
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
  have hq_ge1 : 1 ≤ ‖q‖ := norm_ge_one_of_mem_dualD4_ne_zero hq hqne
  have hCnr : C_near * r ≤ 1 / 8 := by
    have h1 := hrrD.trans (min_le_left _ _)
    have h2 : r * (8 * C_near + 8) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  have hy_ge : 1 / 2 * ‖q‖ ≤ ‖y‖ := by
    have h1 : ‖q‖ - ‖y‖ ≤ dist y q := by
      rw [dist_eq_norm, norm_sub_rev]; exact norm_sub_norm_le q y
    linarith
  have hy_le : ‖y‖ ≤ 2 * ‖q‖ := by
    have h1 : ‖y‖ - ‖q‖ ≤ dist y q := by
      rw [dist_eq_norm]; exact norm_sub_norm_le y q
    linarith
  have hy_ne : y ≠ 0 := fun h0 => by rw [h0, norm_zero] at hy_ge; linarith
  by_cases ha_small : Real.sqrt δ * ‖y‖ ≤ a0
  · -- Small-`a` regime: use `D0 x z = ∑ j, shellH (x + p_j) * shellH (z + p_j)`!
    obtain ⟨j0, hj0⟩ := mem_dualD4_coset hp
    have hpj0 : p + cosetP j0 ∈ D4 := by
      have h2 := two_smul_mem_D4 (cosetP_mem_dualD4 j0)
      have heq : p + cosetP j0 = (p - cosetP j0) + (2 : ℝ) • cosetP j0 := by module
      rw [heq]
      obtain ⟨z1, hz1, he1⟩ := hj0; obtain ⟨z2, hz2, he2⟩ := h2
      refine ⟨fun i => z1 i + z2 i, fun i => by simp [hz1, hz2], ?_⟩
      rw [Finset.sum_add_distrib]
      rcases he1 with ⟨a, ha⟩; rcases he2 with ⟨b, hb⟩; exact ⟨a + b, by omega⟩
    have hqj0 : q + cosetP j0 ∈ dualMinusD4 := by
      refine ⟨dualD4_add hq (cosetP_mem_dualD4 j0), fun hD => hpq.2 ?_⟩
      have heq : p - q = (p + cosetP j0) - (q + cosetP j0) := by abel
      rw [heq]; exact D4_sub_D4 hpj0 hD
    -- Expand `D0Bar δ x y - D0 x y = ∑ j : Fin 4, shellH (x + cosetP j) * avg_θ [shellH (R y + cosetP j) - shellH (y + cosetP j)]`
    have hD0_split : D0Bar δ x y - D0 x y =
        ∑ j : Fin 4, shellH (x + cosetP j) *
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (shellH (Rrot δ θ y + cosetP j) - shellH (y + cosetP j))) := by
      unfold D0Bar
      have hconst : D0 x y = (2 * Real.pi)⁻¹ * ∫ _θ in (0 : ℝ)..(2 * Real.pi), D0 x y := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        field_simp
      conv_lhs => rhs; rw [hconst]
      rw [← mul_sub, ← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by unfold D0 pairT Mcls Rrot Jrot; fun_prop) _ _)
        intervalIntegrable_const]
      have hrew : ∀ θ, D0 x (Rrot δ θ y) - D0 x y =
          ∑ j : Fin 4, shellH (x + cosetP j) * (shellH (Rrot δ θ y + cosetP j) - shellH (y + cosetP j)) := fun θ => by
        rw [D0_eq_sum_shellH, D0_eq_sum_shellH, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hrew]
      rw [intervalIntegral_finset_sum_aux fun j _ =>
          Continuous.intervalIntegrable (by unfold shellH shellM Rrot Jrot; fun_prop) _ _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]; ring
    -- `j = j0` term: `shellH (x + cosetP j0) ≥ 1/2`, and `shellH (R y + cosetP j0) - shellH (y + cosetP j0)` has main term `≥ (π²/16) δ ‖y‖²`!
    have hHx_j0 : 1 / 2 ≤ shellH (x + cosetP j0) := by
      have heq : x + cosetP j0 = (p + cosetP j0) + (x - p) := by abel
      rw [heq]; exact shellH_near_D4_lower hpj0 (by rw [← dist_eq_norm]; exact hxp.trans hCnr)
    -- Map `q + cosetP j0 ∈ dualMinusD4` to `stdBasis 0` mod `D4` via a shell symmetry!
    obtain ⟨kq, hkq⟩ := mem_dualD4_coset hqj0.1
    have hkq0 : kq ≠ 0 := fun h0 => by
      subst h0; simp only [cosetP, sub_zero] at hkq; exact hqj0.2 hkq
    have hkqU : cosetP kq ∈ shellU := by
      fin_cases kq
      · exact absurd rfl hkq0
      · change cosetP 1 ∈ shellU
        have : cosetP 1 = signedAxisVec 0 true := by simp [cosetP, signedAxisVec, boolSign]
        rw [this, shellU_eq_union]; exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(0, true), Finset.mem_univ _, rfl⟩)
      · change cosetP 2 ∈ shellU
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨fun _ => true, Finset.mem_univ _, rfl⟩)
      · change cosetP 3 ∈ shellU
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨![true, true, true, false], Finset.mem_univ _, rfl⟩)
    obtain ⟨g, hg_sym, hg_e0⟩ := shellU_transitive hkqU
    have hj0_rew : ∀ θ, shellH (Rrot δ θ y + cosetP j0) - shellH (y + cosetP j0) =
        shellH (stdBasis 0 + g.symm (y - q) + g.symm (Rrot δ θ y - y)) -
        shellH (stdBasis 0 + g.symm (y - q)) := fun θ => by
      have h1 : ∀ z : E4, shellH (z + cosetP j0) = shellH (stdBasis 0 + g.symm (z - q)) := fun z => by
        have hsh : z + cosetP j0 = (cosetP kq + (z - q)) + ((q + cosetP j0) - cosetP kq) := by abel
        rw [hsh, shellH_periodic hkq, ← shellH_comp_sym hg_sym (stdBasis 0 + g.symm (z - q))]
        simp [hg_e0]
      rw [h1 (Rrot δ θ y), h1 y]
      have h2 : g.symm (Rrot δ θ y - q) = g.symm (y - q) + g.symm (Rrot δ θ y - y) := by
        rw [← map_add]; congr 1; abel
      rw [h2, add_assoc]
    have hj0_lb : Real.pi ^ 2 / 16 * δ * ‖y‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (shellH (Rrot δ θ y + cosetP j0) - shellH (y + cosetP j0)) := by
      simp_rw [hj0_rew]
      have hraw := shellH_rot_diff_near_e0 hδ0 hδ1 (g.symm (y - q)) y g.symm
      have hwnorm : ‖g.symm (y - q)‖ ≤ C_near * r := by
        rw [g.symm.norm_map, ← dist_eq_norm]; exact hyq
      have hy_ge_half : 1 / 2 ≤ ‖y‖ := by linarith
      have hpi2 : Real.pi ^ 2 < 12 := by
        have hlt : Real.pi < 3.4 := lt_trans Real.pi_lt_d2 (by norm_num)
        nlinarith [Real.pi_pos]
      have hr_small : r * (1000 * Real.pi ^ 2 * (C_near + 1) ^ 3 + 1) ≤ 1 :=
        (le_div_iff₀ (by positivity)).mp (hrrD.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hterm1 : Real.pi ^ 2 / 4 * ‖g.symm (y - q)‖ * δ * ‖y‖ ≤ Real.pi ^ 2 / 64 * δ * ‖y‖ ^ 2 := by
        have h1 : ‖g.symm (y - q)‖ ≤ 1 / 32 * ‖y‖ := by
          have hCnr64 : C_near * r ≤ 1 / 64 := by
            have hcube : C_near ≤ (C_near + 1) ^ 3 := by
              have hnn : 0 ≤ C_near ^ 3 + 3 * C_near ^ 2 + 2 * C_near + 1 := by positivity
              linarith [show (C_near + 1) ^ 3 = C_near ^ 3 + 3 * C_near ^ 2 + 3 * C_near + 1 by ring]
            have hpi_ge : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
            have h1000 : 1000 * C_near ≤ 1000 * Real.pi ^ 2 * (C_near + 1) ^ 3 := by
              have ha := mul_le_mul hpi_ge hcube hCn.le (by positivity)
              linarith
            have hmul := mul_le_mul_of_nonneg_left h1000 hr0.le
            linarith
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.pi ^ 2 / 4 * δ * ‖y‖ by positivity)
        have hL : Real.pi ^ 2 / 4 * δ * ‖y‖ * ‖g.symm (y - q)‖ =
            Real.pi ^ 2 / 4 * ‖g.symm (y - q)‖ * δ * ‖y‖ := by ring
        have hR : Real.pi ^ 2 / 4 * δ * ‖y‖ * (1 / 32 * ‖y‖) =
            (1 / 2) * (Real.pi ^ 2 / 64 * δ * ‖y‖ ^ 2) := by ring
        rw [hL, hR] at hmul
        linarith [show 0 ≤ Real.pi ^ 2 / 64 * δ * ‖y‖ ^ 2 by positivity]
      have hterm2 : 2 * Real.pi ^ 4 * ‖g.symm (y - q)‖ ^ 3 * δ * ‖y‖ ≤ Real.pi ^ 2 / 64 * δ * ‖y‖ ^ 2 := by
        have hw3 : ‖g.symm (y - q)‖ ^ 3 ≤ (C_near * r) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) hwnorm 3
        have h1 : 2 * Real.pi ^ 2 * (C_near * r) ^ 3 ≤ 1 / 128 := by
          have hr1 : r ≤ 1 := by
            have hpos : 0 ≤ r * (1000 * Real.pi ^ 2 * (C_near + 1) ^ 3) := by positivity
            linarith
          have hr3 : r ^ 3 ≤ r := by
            have h2 : r ^ 2 ≤ 1 := by nlinarith
            nlinarith
          have hC3 : C_near ^ 3 ≤ (C_near + 1) ^ 3 := pow_le_pow_left₀ hCn.le (by linarith) 3
          have hmul : (C_near * r) ^ 3 ≤ (C_near + 1) ^ 3 * r := by
            rw [mul_pow]; exact mul_le_mul hC3 hr3 (pow_nonneg hr0.le 3) (by positivity)
          have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * Real.pi ^ 2 by positivity)
          linarith
        have h2 : 2 * Real.pi ^ 4 * ‖g.symm (y - q)‖ ^ 3 ≤ Real.pi ^ 2 / 128 := by
          have ha : 2 * Real.pi ^ 2 * ‖g.symm (y - q)‖ ^ 3 ≤ 1 / 128 :=
            (mul_le_mul_of_nonneg_left hw3 (show 0 ≤ 2 * Real.pi ^ 2 by positivity)).trans h1
          have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg Real.pi)
          linarith
        have h3 : 2 * Real.pi ^ 4 * ‖g.symm (y - q)‖ ^ 3 * (1 / 2) ≤ Real.pi ^ 2 / 128 * ‖y‖ :=
          mul_le_mul h2 hy_ge_half (by norm_num) (by positivity)
        have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hδ0 (norm_nonneg y))
        have h5 : 2 * Real.pi ^ 4 * ‖g.symm (y - q)‖ ^ 3 * (1 / 2) * (δ * ‖y‖) =
            (1 / 2) * (2 * Real.pi ^ 4 * ‖g.symm (y - q)‖ ^ 3 * δ * ‖y‖) := by ring
        have h6 : Real.pi ^ 2 / 128 * ‖y‖ * (δ * ‖y‖) = (1 / 2) * (Real.pi ^ 2 / 64 * δ * ‖y‖ ^ 2) := by ring
        rw [h5, h6] at h4
        linarith
      have hterm3 : 6 * Real.pi ^ 4 * (‖g.symm (y - q)‖ + Real.sqrt (2 * δ) * ‖y‖) ^ 2 * δ * ‖y‖ ^ 2 ≤
          Real.pi ^ 2 / 32 * δ * ‖y‖ ^ 2 := by
        have hsum_le : ‖g.symm (y - q)‖ + Real.sqrt (2 * δ) * ‖y‖ ≤ 1 / (16 * Real.pi) := by
          have h1 : ‖g.symm (y - q)‖ ≤ 1 / (32 * Real.pi) := by
            have hC3 : C_near ≤ (C_near + 1) ^ 3 := by
              have hnn : 0 ≤ C_near ^ 3 + 3 * C_near ^ 2 + 2 * C_near + 1 := by positivity
              linarith [show (C_near + 1) ^ 3 = C_near ^ 3 + 3 * C_near ^ 2 + 3 * C_near + 1 by ring]
            have hpi_gt : 3 < Real.pi := Real.pi_gt_three
            have hmul : 32 * Real.pi * (C_near * r) ≤ 1 := by
              have ha : 32 * Real.pi * C_near ≤ 1000 * Real.pi ^ 2 * (C_near + 1) ^ 3 := by
                have hb : 32 * Real.pi ≤ 1000 * Real.pi ^ 2 := by nlinarith [Real.pi_pos]
                exact mul_le_mul hb hC3 hCn.le (by positivity)
              have hc := mul_le_mul_of_nonneg_left ha hr0.le
              have hL : r * (32 * Real.pi * C_near) = 32 * Real.pi * (C_near * r) := by ring
              have hR : r * (1000 * Real.pi ^ 2 * (C_near + 1) ^ 3) ≤ r * (1000 * Real.pi ^ 2 * (C_near + 1) ^ 3 + 1) := by
                linarith
              linarith
            exact hwnorm.trans ((le_div_iff₀ (by positivity)).mpr (by linarith))
          have h2 : Real.sqrt (2 * δ) * ‖y‖ ≤ 1 / (32 * Real.pi) := by
            rw [Real.sqrt_mul (by norm_num), mul_assoc]
            have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
            have ha : Real.sqrt δ * ‖y‖ ≤ 1 / (64 * Real.pi) := ha_small.trans (min_le_right _ _)
            calc Real.sqrt 2 * (Real.sqrt δ * ‖y‖) ≤ 2 * (1 / (64 * Real.pi)) :=
                  mul_le_mul hsq2 ha (by positivity) (by norm_num)
              _ = 1 / (32 * Real.pi) := by ring
          have hadd : 1 / (32 * Real.pi) + 1 / (32 * Real.pi) = 1 / (16 * Real.pi) := by ring
          linarith
        have hsq : (‖g.symm (y - q)‖ + Real.sqrt (2 * δ) * ‖y‖) ^ 2 ≤ (1 / (16 * Real.pi)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum_le 2
        have hcoef : 6 * Real.pi ^ 2 * (‖g.symm (y - q)‖ + Real.sqrt (2 * δ) * ‖y‖) ^ 2 ≤ 1 / 32 := by
          have h1 : 6 * Real.pi ^ 2 * (1 / (16 * Real.pi)) ^ 2 = 6 / 256 := by
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp; ring
          have h2 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 6 * Real.pi ^ 2 by positivity)
          linarith
        have hrew : 6 * Real.pi ^ 4 * (‖g.symm (y - q)‖ + Real.sqrt (2 * δ) * ‖y‖) ^ 2 * δ * ‖y‖ ^ 2 =
            (6 * Real.pi ^ 2 * (‖g.symm (y - q)‖ + Real.sqrt (2 * δ) * ‖y‖) ^ 2) * (Real.pi ^ 2 * δ * ‖y‖ ^ 2) := by ring
        rw [hrew]
        have hmul := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ Real.pi ^ 2 * δ * ‖y‖ ^ 2 by positivity)
        have h1 : (1 / 32 : ℝ) * (Real.pi ^ 2 * δ * ‖y‖ ^ 2) = Real.pi ^ 2 / 32 * δ * ‖y‖ ^ 2 := by ring
        linarith
      linarith
    -- For `j ≠ j0`, `shellH (x + cosetP j) ≤ 1 - shellH (x + cosetP j0) ≤ O(r²)`!
    -- Specifically, `shellH (x + cosetP j0) ≥ 1 - (3π²/8) ‖x - p‖²`, so `∑_{j ≠ j0} shellH (x + cosetP j) ≤ (3π²/8) (C_near * r)²`!
    have hHx_rem : ∑ j ∈ Finset.univ.erase j0, shellH (x + cosetP j) ≤
        (3 * Real.pi ^ 2 / 8) * (C_near * r) ^ 2 := by
      have h1 : shellH (x + cosetP j0) + ∑ j ∈ Finset.univ.erase j0, shellH (x + cosetP j) = 1 := by
        rw [Finset.add_sum_erase (s := Finset.univ) (f := fun j => shellH (x + cosetP j)) (Finset.mem_univ j0),
          sum_shellH_cosetP]
      have hlb_j0 : 1 - (3 * Real.pi ^ 2 / 8) * ‖x - p‖ ^ 2 ≤ shellH (x + cosetP j0) := by
        have heq : x + cosetP j0 = (x - p) + (p + cosetP j0) := by abel
        rw [heq, shellH_periodic hpj0, shellH, shellM_eq_avg_Mcls]
        have hM : ∀ i : Fin 3, 1 - Real.pi ^ 2 / 2 * ‖x - p‖ ^ 2 ≤ Mcls i (x - p) := fun i => by
          rw [Mcls_eq_quad_add_rem]
          have hsum_nn : 0 ≤ ∑ u ∈ Ucls i, cosRem (2 * Real.pi * ⟪x - p, u⟫_ℝ) :=
            Finset.sum_nonneg fun u _ => cosRem_nonneg _
          linarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 8 by positivity) hsum_nn]
        have h0 := hM 0; have h1' := hM 1; have h2 := hM 2
        have havg : (1 + 3 * ((1 / 3 : ℝ) * (Mcls 0 (x - p) + Mcls 1 (x - p) + Mcls 2 (x - p)))) / 4 =
            1 / 4 + (Mcls 0 (x - p) + Mcls 1 (x - p) + Mcls 2 (x - p)) / 4 := by ring
        linarith
      have hxp2 : ‖x - p‖ ^ 2 ≤ (C_near * r) ^ 2 := by
        rw [← dist_eq_norm]; exact pow_le_pow_left₀ dist_nonneg hxp 2
      have hmul := mul_le_mul_of_nonneg_left hxp2 (show 0 ≤ 3 * Real.pi ^ 2 / 8 by positivity)
      linarith
    have hother_bd : ∀ j ∈ Finset.univ.erase j0,
        -((6 * Real.pi ^ 2) * δ * ‖y‖ ^ 2) ≤
          (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (shellH (Rrot δ θ y + cosetP j) - shellH (y + cosetP j)) := fun j _ => by
      have hrew : ∀ θ, Rrot δ θ y + cosetP j = (y + cosetP j) + (Rrot δ θ y - y) := fun θ => by abel
      simp_rw [hrew]
      have hc := shellH_rot_diff_coarse hδ0 hδ1 (y + cosetP j) y
      have hy_ge_half : 1 / 2 ≤ ‖y‖ := by linarith
      have hpi_gt : 3 < Real.pi := Real.pi_gt_three
      have h1 : (3 * Real.pi / 2) * δ * ‖y‖ ≤ 3 * Real.pi ^ 2 * δ * ‖y‖ ^ 2 := by
        have h1a : 3 * Real.pi / 2 ≤ 3 * Real.pi ^ 2 * ‖y‖ := by nlinarith [Real.pi_pos, hy_ge_half, hpi_gt]
        have h1b := mul_le_mul_of_nonneg_right h1a (mul_nonneg hδ0 (norm_nonneg y))
        have hL : 3 * Real.pi / 2 * (δ * ‖y‖) = 3 * Real.pi / 2 * δ * ‖y‖ := by ring
        have hR : 3 * Real.pi ^ 2 * ‖y‖ * (δ * ‖y‖) = 3 * Real.pi ^ 2 * δ * ‖y‖ ^ 2 := by ring
        linarith
      linarith [(abs_le.mp hc).1]
    have hother_sum :
        -((3 * Real.pi ^ 2 / 8) * (C_near * r) ^ 2 * (6 * Real.pi ^ 2 * δ * ‖y‖ ^ 2)) ≤
        ∑ j ∈ Finset.univ.erase j0, shellH (x + cosetP j) *
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (shellH (Rrot δ θ y + cosetP j) - shellH (y + cosetP j))) := by
      calc -((3 * Real.pi ^ 2 / 8) * (C_near * r) ^ 2 * (6 * Real.pi ^ 2 * δ * ‖y‖ ^ 2))
          ≤ -(∑ j ∈ Finset.univ.erase j0, shellH (x + cosetP j)) * (6 * Real.pi ^ 2 * δ * ‖y‖ ^ 2) := by
            have := mul_le_mul_of_nonneg_right hHx_rem (show 0 ≤ 6 * Real.pi ^ 2 * δ * ‖y‖ ^ 2 by positivity)
            linarith
        _ = ∑ j ∈ Finset.univ.erase j0, shellH (x + cosetP j) * (-(6 * Real.pi ^ 2 * δ * ‖y‖ ^ 2)) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hother_bd j hj) (shellH_nonneg _)
    -- Combine `j0` and `j ≠ j0`!
    rw [hD0_split, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    have hmain_j0 : Real.pi ^ 2 / 32 * δ * ‖y‖ ^ 2 ≤
        shellH (x + cosetP j0) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (shellH (Rrot δ θ y + cosetP j0) - shellH (y + cosetP j0))) := by
      have := mul_le_mul hHx_j0 hj0_lb (by positivity) (shellH_nonneg _)
      linarith
    have herr_small : (3 * Real.pi ^ 2 / 8) * (C_near * r) ^ 2 * (6 * Real.pi ^ 2 * δ * ‖y‖ ^ 2) ≤
        Real.pi ^ 2 / 64 * δ * ‖y‖ ^ 2 := by
      have hr_small : r * (1000 * Real.pi ^ 2 * (C_near + 1) ^ 3 + 1) ≤ 1 :=
        (le_div_iff₀ (by positivity)).mp (hrrD.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h1 : (9 / 4 : ℝ) * Real.pi ^ 2 * (C_near * r) ^ 2 ≤ 1 / 64 := by
        have hC2 : C_near ^ 2 ≤ (C_near + 1) ^ 3 := by
          have hnn : 0 ≤ C_near ^ 3 + 2 * C_near ^ 2 + 3 * C_near + 1 := by positivity
          linarith [show (C_near + 1) ^ 3 = C_near ^ 3 + 3 * C_near ^ 2 + 3 * C_near + 1 by ring]
        have hr1 : r ≤ 1 := by
          have hpos : 0 ≤ r * (1000 * Real.pi ^ 2 * (C_near + 1) ^ 3) := by positivity
          linarith
        have hr2 : r ^ 2 ≤ r := by nlinarith
        have hprod : (C_near * r) ^ 2 ≤ (C_near + 1) ^ 3 * r := by
          rw [mul_pow]; exact mul_le_mul hC2 hr2 (sq_nonneg r) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (9 / 4 : ℝ) * Real.pi ^ 2 by positivity)
        linarith
      have hrew : (3 * Real.pi ^ 2 / 8) * (C_near * r) ^ 2 * (6 * Real.pi ^ 2 * δ * ‖y‖ ^ 2) =
          ((9 / 4 : ℝ) * Real.pi ^ 2 * (C_near * r) ^ 2) * (Real.pi ^ 2 * δ * ‖y‖ ^ 2) := by ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Real.pi ^ 2 * δ * ‖y‖ ^ 2 by positivity)
      linarith
    have hy2_ge : (1 / 4 : ℝ) * ‖q‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg q, norm_nonneg y]
    have hmin_le : min 1 (δ * ‖q‖ ^ 2) ≤ δ * ‖q‖ ^ 2 := min_le_right _ _
    have hc1_le : c1 ≤ Real.pi ^ 2 / 256 := min_le_left _ _
    calc c1 * min 1 (δ * ‖q‖ ^ 2)
        ≤ (Real.pi ^ 2 / 256) * (δ * ‖q‖ ^ 2) :=
          mul_le_mul hc1_le hmin_le (le_min zero_le_one (by positivity)) (by positivity)
      _ ≤ (Real.pi ^ 2 / 64) * δ * ‖y‖ ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hy2_ge (show 0 ≤ Real.pi ^ 2 / 64 * δ by positivity)
          linarith [show Real.pi ^ 2 / 64 * δ * ((1 / 4 : ℝ) * ‖q‖ ^ 2) = Real.pi ^ 2 / 256 * (δ * ‖q‖ ^ 2) by ring]
      _ ≤ _ := by linarith
  · -- Large-`a` regime (`a = √δ ‖y‖ > a0`): use `D0Bar_large_a_lower`!
    push Not at ha_small
    have hbar := D0Bar_large_a_lower hcP_pos hcP hδ_pos hδ1 x y hy_ne
    have hmin_ge : a0 ≤ min (Real.sqrt δ * ‖y‖) (1 / 2) :=
      le_min ha_small.le ((min_le_left _ _).trans (by norm_num))
    have hbar_ge : cP * a0 ^ 2 / 4 ≤ D0Bar δ x y := by
      have hsq : a0 ^ 2 ≤ (min (Real.sqrt δ * ‖y‖) (1 / 2)) ^ 2 :=
        pow_le_pow_left₀ ha0_pos.le hmin_ge 2
      have := mul_le_mul_of_nonneg_left hsq hcP_pos.le
      linarith
    have hD0_small : D0 x y ≤ cP * a0 ^ 2 / 8 := by
      have hr_sq : r ^ 2 ≤ cP * a0 ^ 2 / (8 * Real.pi ^ 2) := by
        have h := hrrD.trans ((min_le_right _ _).trans (min_le_right _ _))
        have hsq := pow_le_pow_left₀ hr0.le h 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have h1 : Real.pi ^ 2 * r ^ 2 ≤ cP * a0 ^ 2 / 8 := by
        have h2 := (le_div_iff₀ (show 0 < 8 * Real.pi ^ 2 by positivity)).mp hr_sq
        have h3 : r ^ 2 * (8 * Real.pi ^ 2) = 8 * (Real.pi ^ 2 * r ^ 2) := by ring
        linarith
      have hnn : 0 ≤ cP * a0 ^ 2 / 8 := by positivity
      linarith
    have hc1_le : c1 ≤ cP * a0 ^ 2 / 8 := min_le_right _ _
    have hmin1 : min 1 (δ * ‖q‖ ^ 2) ≤ 1 := min_le_left _ _
    calc c1 * min 1 (δ * ‖q‖ ^ 2) ≤ (cP * a0 ^ 2 / 8) * 1 :=
          mul_le_mul hc1_le hmin1 (le_min zero_le_one (by positivity)) (by positivity)
      _ = cP * a0 ^ 2 / 8 := mul_one _
      _ ≤ D0Bar δ x y - D0 x y := by linarith

/-! ### Odd-Shift Reduction `(E)` and `distOdd` Realization -/

private lemma distOdd_eq_floor (t : ℝ) :
    distOdd t = |t - (2 * (⌊t / 2⌋ : ℝ) + 1)| ∧ 0 ≤ distOdd t ∧ distOdd t ≤ 1 := by
  set n : ℤ := ⌊t / 2⌋
  have hfl1 : (n : ℝ) ≤ t / 2 := Int.floor_le (t / 2)
  have hfl2 : t / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one (t / 2)
  have habs_le1 : |t - (2 * (n : ℝ) + 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmin : ∀ m : ℤ, |t - (2 * (n : ℝ) + 1)| ≤ |t - (2 * (m : ℝ) + 1)| := by
    intro m
    by_cases hmn : m = n
    · subst hmn; exact le_rfl
    · rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hm1 : (m : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast (show m ≤ n - 1 by omega)
        have hge1 : 1 ≤ t - (2 * (m : ℝ) + 1) := by linarith
        conv_rhs => rw [abs_of_nonneg (by linarith)]
        exact habs_le1.trans hge1
      · have hm1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show n + 1 ≤ m by omega)
        have hge1 : 1 ≤ (2 * (m : ℝ) + 1) - t := by linarith
        conv_rhs => rw [abs_of_nonpos (by linarith)]
        have hge1' : 1 ≤ -(t - (2 * (m : ℝ) + 1)) := by linarith
        exact habs_le1.trans hge1'
  have heq : distOdd t = |t - (2 * (n : ℝ) + 1)| := by
    unfold distOdd
    exact le_antisymm (ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩ n)
      (le_ciInf hmin)
  exact ⟨heq, heq ▸ abs_nonneg _, heq ▸ habs_le1⟩

private lemma odd_shift_reduction_E (C_near : ℝ) (hCn : 0 < C_near) :
    ∃ C4 rE : ℝ, 0 < C4 ∧ 0 < rE ∧
      ∀ r : ℝ, 0 < r → r ≤ rE →
        ∀ x p q : E4, p ∈ dualD4 → q ∈ dualD4 → p - q ∈ dualMinusD4 → q ≠ 0 →
          dist x p ≤ C_near * r → dist (r • x) q ≤ C_near * r →
          symWorstL r - C4 * r ^ 2 * min 1 (distOdd (1 / r) * ‖q‖) ≤ Bfun r x := by
  obtain ⟨rB, hrB_pos, hrB_le8, hB⟩ := bounded_x_estimate_B (C_near + 1) (by positivity)
  let C4 : ℝ := max (Real.pi ^ 2 / 4) (3 * Real.pi ^ 2 * (C_near + 2) + 3 * Real.pi ^ 2 * (2 * C_near + 2))
  refine ⟨C4, min rB (1 / 8), by positivity, lt_min hrB_pos (by norm_num),
    fun r hr0 hrrE x p q hp hq hpq hqne hxp hyq => ?_⟩
  set δ : ℝ := distOdd (1 / r)
  have hL_bd := symWorstL_bounds hr0.le ((hrrE.trans (min_le_right _ _)).trans (by norm_num))
  by_cases hbig : 1 ≤ δ * ‖q‖
  · rw [min_eq_left hbig, mul_one]
    have hB_nn : 0 ≤ Bfun r x := by
      unfold Bfun
      exact add_nonneg (mul_nonneg (by linarith [hrrE.trans (min_le_right _ _)]) (D0_nonneg _ _))
        (mul_nonneg hr0.le (shellH_nonneg _))
    have hC4 : Real.pi ^ 2 / 4 ≤ C4 := le_max_left _ _
    nlinarith [sq_nonneg r]
  · push Not at hbig
    rw [min_eq_right hbig.le]
    obtain ⟨hδ_eq, hδ0, _⟩ := distOdd_eq_floor (1 / r)
    set n : ℤ := ⌊(1 / r) / 2⌋
    set k : ℤ := 2 * n + 1
    have hδ_k : |1 / r - (k : ℝ)| = δ := by dsimp [k]; push_cast; exact hδ_eq.symm
    let X : E4 := x - (k : ℝ) • q
    let dvec : E4 := (r * (k : ℝ) - 1) • q
    have hd_norm : ‖dvec‖ = r * δ * ‖q‖ := by
      dsimp [dvec]
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |r * (k : ℝ) - 1| = r * |1 / r - (k : ℝ)| := by
        have heq : r * (k : ℝ) - 1 = -(r * (1 / r - (k : ℝ))) := by
          have hrne : r ≠ 0 := hr0.ne'
          field_simp [hrne]; ring
        rw [heq, abs_neg, abs_mul, abs_of_pos hr0]
      rw [h1, hδ_k]
    have hd_le_r : ‖dvec‖ ≤ r := by
      rw [hd_norm, mul_assoc]
      exact mul_le_of_le_one_right hr0.le hbig.le
    -- `‖X‖ ≤ C_near + 1` since `r • X = (r • x - q) - dvec`!
    have hrX_eq : r • X = (r • x - q) - dvec := by
      dsimp [X, dvec]; rw [smul_sub, smul_smul, sub_smul, one_smul]; abel
    have hX_norm : ‖X‖ ≤ C_near + 1 := by
      have h1 : r * ‖X‖ ≤ (C_near + 1) * r := by
        calc r * ‖X‖ = ‖r • X‖ := by rw [norm_smul, Real.norm_of_nonneg hr0.le]
          _ = ‖(r • x - q) - dvec‖ := by rw [hrX_eq]
          _ ≤ ‖r • x - q‖ + ‖dvec‖ := norm_sub_le _ _
          _ ≤ C_near * r + r := add_le_add (by rw [← dist_eq_norm (r • x) q]; exact hyq) hd_le_r
          _ = (C_near + 1) * r := by ring
      exact le_of_mul_le_mul_left (by linarith) hr0
    have hBX_ge : symWorstL r ≤ Bfun r X := hB r hr0 (hrrE.trans (min_le_left _ _)) X hX_norm
    -- Periodicity: `D0 x (r • x) = D0 X (r • X + dvec)` and `shellH ((1 - r) • x) = shellH ((1 - r) • X - dvec)`!
    have h2nq : ((2 * n : ℤ) : ℝ) • q ∈ D4 := even_int_smul_mem_D4 hq n
    have hD0_eq : D0 x (r • x) = D0 X (r • X + dvec) := by
      obtain ⟨jq, hjq⟩ := mem_dualD4_coset hq
      have hx_sh : x = (X + cosetP jq) + ((q - cosetP jq) + ((2 * n : ℤ) : ℝ) • q) := by
        dsimp [X, k]; push_cast; module
      have hrx_sh : r • x = ((r • X + dvec) + cosetP jq) + (q - cosetP jq) := by
        rw [hrX_eq]; abel
      have hsumD : (q - cosetP jq) + ((2 * n : ℤ) : ℝ) • q ∈ D4 := by
        obtain ⟨z1, hz1, he1⟩ := hjq; obtain ⟨z2, hz2, he2⟩ := h2nq
        refine ⟨fun i => z1 i + z2 i, fun i => ?_, ?_⟩
        · change (q - cosetP jq) i + (((2 * n : ℤ) : ℝ) • q) i = _
          rw [hz1 i, hz2 i]; push_cast; rfl
        · rw [Finset.sum_add_distrib]
          rcases he1 with ⟨a, ha⟩; rcases he2 with ⟨b, hb⟩; exact ⟨a + b, by omega⟩
      calc D0 x (r • x)
          = D0 ((X + cosetP jq) + ((q - cosetP jq) + ((2 * n : ℤ) : ℝ) • q)) (r • x) := by rw [← hx_sh]
        _ = D0 (X + cosetP jq) (r • x) := D0_periodic_left hsumD _ _
        _ = D0 (X + cosetP jq) (((r • X + dvec) + cosetP jq) + (q - cosetP jq)) := by rw [← hrx_sh]
        _ = D0 (X + cosetP jq) ((r • X + dvec) + cosetP jq) := D0_periodic_right hjq _ _
        _ = D0 X (r • X + dvec) := D0_add_cosetP jq _ _
    have hH_eq : shellH ((1 - r) • x) = shellH ((1 - r) • X - dvec) := by
      have hsh : (1 - r) • x = ((1 - r) • X - dvec) + ((2 * n : ℤ) : ℝ) • q := by
        dsimp [X, dvec, k]; push_cast; module
      rw [hsh, shellH_periodic h2nq]
    -- Bound `|D0 X (r • X + dvec) - D0 X (r • X)| ≤ 3 π² (C_near + 2) r ‖dvec‖`
    have hD0_diff : |D0 X (r • X + dvec) - D0 X (r • X)| ≤
        3 * Real.pi ^ 2 * (C_near + 2) * r * ‖dvec‖ := by
      -- For each `i`, `|Mcls i (z + d) - Mcls i z| ≤ 4 π² (‖z‖ + ‖d‖) ‖d‖`!
      have hM_diff : ∀ i : Fin 3, |Mcls i (r • X + dvec) - Mcls i (r • X)| ≤
          4 * Real.pi ^ 2 * (C_near + 2) * r * ‖dvec‖ := by
        intro i
        unfold Mcls
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
        have hterm : ∀ u ∈ Ucls i,
            |Real.cos (2 * Real.pi * ⟪r • X + dvec, u⟫_ℝ) - Real.cos (2 * Real.pi * ⟪r • X, u⟫_ℝ)| ≤
              4 * Real.pi ^ 2 * (C_near + 2) * r * ‖dvec‖ := by
          intro u hu
          set a : ℝ := 2 * Real.pi * ⟪r • X, u⟫_ℝ
          set b : ℝ := 2 * Real.pi * ⟪r • X + dvec, u⟫_ℝ
          -- By 1D MVT: `|cos b - cos a| ≤ max(|a|, |b|) * |b - a|` (since `|sin c| ≤ |c|`)!
          have hmv : |Real.cos b - Real.cos a| ≤ max |a| |b| * |b - a| := by
            by_cases hab : b = a
            · rw [hab, sub_self, abs_zero]; positivity
            · rcases lt_or_gt_of_ne hab with hlt | hgt
              · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t => -Real.sin t) hlt
                  Real.continuous_cos.continuousOn (fun t _ => Real.hasDerivAt_cos t)
                have hdiv : |Real.cos b - Real.cos a| = |Real.sin c| * |b - a| := by
                  have h1 : Real.cos b - Real.cos a = -Real.sin c * (b - a) := by
                    have hne : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
                    have h2 := (div_eq_iff hne).mp hce.symm
                    linarith
                  rw [h1, abs_mul, abs_neg]
                have hc_le : |c| ≤ max |a| |b| := by
                  rw [abs_le]
                  have haM := abs_le.mp (le_max_left |a| |b|)
                  have hbM := abs_le.mp (le_max_right |a| |b|)
                  exact ⟨le_trans hbM.1 hc.1.le, le_trans hc.2.le haM.2⟩
                rw [hdiv]
                exact mul_le_mul_of_nonneg_right (Real.abs_sin_le_abs.trans hc_le) (abs_nonneg _)
              · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t => -Real.sin t) hgt
                  Real.continuous_cos.continuousOn (fun t _ => Real.hasDerivAt_cos t)
                have hdiv : |Real.cos b - Real.cos a| = |Real.sin c| * |b - a| := by
                  have h1 : Real.cos b - Real.cos a = -Real.sin c * (b - a) := by
                    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab
                    exact (div_eq_iff hne).mp hce.symm
                  rw [h1, abs_mul, abs_neg]
                have hc_le : |c| ≤ max |a| |b| := by
                  rw [abs_le]
                  have haM := abs_le.mp (le_max_left |a| |b|)
                  have hbM := abs_le.mp (le_max_right |a| |b|)
                  exact ⟨le_trans haM.1 hc.1.le, le_trans hc.2.le hbM.2⟩
                rw [hdiv]
                exact mul_le_mul_of_nonneg_right (Real.abs_sin_le_abs.trans hc_le) (abs_nonneg _)
          have hnorm_u : ‖u‖ = 1 := norm_eq_one_of_mem_shellU (Ucls_subset_shellU i hu)
          have ha_le : |a| ≤ 2 * Real.pi * ((C_near + 2) * r) := by
            dsimp [a]; rw [abs_mul, abs_of_pos (by positivity)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc |⟪r • X, u⟫_ℝ| ≤ ‖r • X‖ * ‖u‖ := abs_real_inner_le_norm _ _
              _ = r * ‖X‖ := by rw [hnorm_u, mul_one, norm_smul, Real.norm_of_nonneg hr0.le]
              _ ≤ (C_near + 2) * r := by nlinarith
          have hb_le : |b| ≤ 2 * Real.pi * ((C_near + 2) * r) := by
            dsimp [b]; rw [abs_mul, abs_of_pos (by positivity)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc |⟪r • X + dvec, u⟫_ℝ| ≤ ‖r • X + dvec‖ * ‖u‖ := abs_real_inner_le_norm _ _
              _ = ‖r • X + dvec‖ := by rw [hnorm_u, mul_one]
              _ ≤ ‖r • X‖ + ‖dvec‖ := norm_add_le _ _
              _ = r * ‖X‖ + ‖dvec‖ := by rw [norm_smul, Real.norm_of_nonneg hr0.le]
              _ ≤ (C_near + 2) * r := by nlinarith
          have hba_le : |b - a| ≤ 2 * Real.pi * ‖dvec‖ := by
            have h1 : b - a = 2 * Real.pi * ⟪dvec, u⟫_ℝ := by
              dsimp [a, b]; rw [inner_add_left]; ring
            rw [h1, abs_mul, abs_of_pos (by positivity)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc |⟪dvec, u⟫_ℝ| ≤ ‖dvec‖ * ‖u‖ := abs_real_inner_le_norm _ _
              _ = ‖dvec‖ := by rw [hnorm_u, mul_one]
          calc |Real.cos b - Real.cos a| ≤ max |a| |b| * |b - a| := hmv
            _ ≤ (2 * Real.pi * ((C_near + 2) * r)) * (2 * Real.pi * ‖dvec‖) :=
                mul_le_mul (max_le ha_le hb_le) hba_le (abs_nonneg _) (by positivity)
            _ = 4 * Real.pi ^ 2 * (C_near + 2) * r * ‖dvec‖ := by ring
        calc (1 / 8 : ℝ) * ∑ u ∈ Ucls i, _ ≤ (1 / 8 : ℝ) * ∑ _u ∈ Ucls i, _ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
          _ = 4 * Real.pi ^ 2 * (C_near + 2) * r * ‖dvec‖ := by
              rw [Finset.sum_const, Ucls_card, nsmul_eq_mul]; ring
      unfold D0 pairT
      have hrew : (1 + 3 * ((1 / 3 : ℝ) * (Mcls 0 X * Mcls 0 (r • X + dvec) + Mcls 1 X * Mcls 1 (r • X + dvec) +
            Mcls 2 X * Mcls 2 (r • X + dvec)))) / 4 -
          (1 + 3 * ((1 / 3 : ℝ) * (Mcls 0 X * Mcls 0 (r • X) + Mcls 1 X * Mcls 1 (r • X) +
            Mcls 2 X * Mcls 2 (r • X)))) / 4 =
          (1 / 4 : ℝ) * (Mcls 0 X * (Mcls 0 (r • X + dvec) - Mcls 0 (r • X)) +
            Mcls 1 X * (Mcls 1 (r • X + dvec) - Mcls 1 (r • X)) +
            Mcls 2 X * (Mcls 2 (r • X + dvec) - Mcls 2 (r • X))) := by ring
      rw [hrew, abs_mul, abs_of_pos (by positivity)]
      have h3 : ∀ i : Fin 3, |Mcls i X * (Mcls i (r • X + dvec) - Mcls i (r • X))| ≤
          4 * Real.pi ^ 2 * (C_near + 2) * r * ‖dvec‖ := fun i => by
        rw [abs_mul]
        calc _ ≤ 1 * (4 * Real.pi ^ 2 * (C_near + 2) * r * ‖dvec‖) :=
              mul_le_mul (Mcls_abs_le_one i X) (hM_diff i) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have hsum := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (h3 0) (h3 1))) (h3 2))
      linarith
    -- Bound `|shellH ((1 - r) • X - dvec) - shellH ((1 - r) • X)| ≤ 3 π² (2 C_near + 2) r ‖dvec‖` (even easier: `|shellH z1 - shellH z2| ≤ (3π/2) ‖z1 - z2‖`, wait: we multiply by `r`, so `r * (3π/2) ‖dvec‖ = (3π/2) r² δ ‖q‖` ALREADY HAS `r²`!!)!
    -- OH!! LOOK AT THAT: `r * |shellH ((1-r) • X - dvec) - shellH ((1-r) • X)| ≤ r * (3π/2) ‖dvec‖ = (3π/2) r² δ ‖q‖`!
    -- WE DON'T EVEN NEED GRADIENT VANISHING FOR THE `r * shellH` TERM!!
    have hH_lip : |shellH ((1 - r) • X - dvec) - shellH ((1 - r) • X)| ≤ (3 * Real.pi / 2) * ‖dvec‖ := by
      unfold shellH shellM
      have hrew : (1 + 3 * ((1 / 24 : ℝ) * ∑ u ∈ shellU, Real.cos (2 * Real.pi * ⟪(1 - r) • X - dvec, u⟫_ℝ))) / 4 -
          (1 + 3 * ((1 / 24 : ℝ) * ∑ u ∈ shellU, Real.cos (2 * Real.pi * ⟪(1 - r) • X, u⟫_ℝ))) / 4 =
          (1 / 32 : ℝ) * ∑ u ∈ shellU,
            (Real.cos (2 * Real.pi * ⟪(1 - r) • X - dvec, u⟫_ℝ) -
             Real.cos (2 * Real.pi * ⟪(1 - r) • X, u⟫_ℝ)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hrew, abs_mul, abs_of_pos (by positivity)]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      have hterm : ∀ u ∈ shellU,
          |Real.cos (2 * Real.pi * ⟪(1 - r) • X - dvec, u⟫_ℝ) -
           Real.cos (2 * Real.pi * ⟪(1 - r) • X, u⟫_ℝ)| ≤ 2 * Real.pi * ‖dvec‖ := fun u hu => by
        have hlip := Real.lipschitzWith_cos.dist_le_mul
          (2 * Real.pi * ⟪(1 - r) • X - dvec, u⟫_ℝ) (2 * Real.pi * ⟪(1 - r) • X, u⟫_ℝ)
        simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hlip
        refine hlip.trans ?_
        have hsub : 2 * Real.pi * ⟪(1 - r) • X - dvec, u⟫_ℝ - 2 * Real.pi * ⟪(1 - r) • X, u⟫_ℝ =
            -(2 * Real.pi * ⟪dvec, u⟫_ℝ) := by rw [inner_sub_left]; ring
        rw [hsub, abs_neg, abs_mul, abs_of_pos (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |⟪dvec, u⟫_ℝ| ≤ ‖dvec‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ = ‖dvec‖ := by rw [norm_eq_one_of_mem_shellU hu, mul_one]
      calc (1 / 32 : ℝ) * ∑ u ∈ shellU, _ ≤ (1 / 32 : ℝ) * ∑ _u ∈ shellU, (2 * Real.pi * ‖dvec‖) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = (3 * Real.pi / 2) * ‖dvec‖ := by rw [Finset.sum_const, shellU_card, nsmul_eq_mul]; ring
    have hB_diff : |Bfun r x - Bfun r X| ≤ C4 * r ^ 2 * (δ * ‖q‖) := by
      unfold Bfun
      rw [hD0_eq, hH_eq]
      have hrew : (1 - r) * D0 X (r • X + dvec) + r * shellH ((1 - r) • X - dvec) -
          ((1 - r) * D0 X (r • X) + r * shellH ((1 - r) • X)) =
          (1 - r) * (D0 X (r • X + dvec) - D0 X (r • X)) +
          r * (shellH ((1 - r) • X - dvec) - shellH ((1 - r) • X)) := by ring
      rw [hrew]
      have h1r0 : 0 ≤ 1 - r := by linarith [hrrE.trans (min_le_right _ _)]
      have h1 : |(1 - r) * (D0 X (r • X + dvec) - D0 X (r • X))| ≤
          3 * Real.pi ^ 2 * (C_near + 2) * r * ‖dvec‖ := by
        rw [abs_mul, abs_of_nonneg h1r0]
        calc (1 - r) * |D0 X (r • X + dvec) - D0 X (r • X)|
            ≤ 1 * (3 * Real.pi ^ 2 * (C_near + 2) * r * ‖dvec‖) :=
              mul_le_mul (by linarith) hD0_diff (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have h2 : |r * (shellH ((1 - r) • X - dvec) - shellH ((1 - r) • X))| ≤
          (3 * Real.pi / 2) * r * ‖dvec‖ := by
        rw [abs_mul, abs_of_pos hr0]
        have := mul_le_mul_of_nonneg_left hH_lip hr0.le
        linarith
      have h3 : 3 * Real.pi / 2 ≤ 3 * Real.pi ^ 2 * (2 * C_near + 2) := by
        have hpi : 3 < Real.pi := Real.pi_gt_three
        nlinarith [Real.pi_pos]
      have hC4 : 3 * Real.pi ^ 2 * (C_near + 2) + 3 * Real.pi ^ 2 * (2 * C_near + 2) ≤ C4 := le_max_right _ _
      calc |(1 - r) * (D0 X (r • X + dvec) - D0 X (r • X)) +
              r * (shellH ((1 - r) • X - dvec) - shellH ((1 - r) • X))|
          ≤ |(1 - r) * (D0 X (r • X + dvec) - D0 X (r • X))| +
            |r * (shellH ((1 - r) • X - dvec) - shellH ((1 - r) • X))| := abs_add_le _ _
        _ ≤ (3 * Real.pi ^ 2 * (C_near + 2) + 3 * Real.pi / 2) * (r * ‖dvec‖) := by linarith
        _ ≤ C4 * (r * ‖dvec‖) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = C4 * r ^ 2 * (δ * ‖q‖) := by rw [hd_norm]; ring
    linarith [(abs_le.mp hB_diff).1]

/-! ## 8. Assembly of `section6_upper_bound` -/

/-- Sections 6.2–6.4: Upper bound `L(r) - W(r) ≤ C r⁶ dist(1/r, 2ℤ + 1)` for small `r > 0`. -/
theorem section6_upper_bound :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        symWorstL r - worstCost r ≤ C * r ^ 6 * distOdd (1 / r) := by
  obtain ⟨ε0, C0, hε0_pos, hC0_pos, hD0_small⟩ := D0_small_implies_distinct_cosets
  set C_near : ℝ := C0 * Real.pi
  have hCn_pos : 0 < C_near := by positivity
  obtain ⟨c1, rD, hc1_pos, hrD_pos, hD⟩ := rotation_gain_D C_near hCn_pos
  obtain ⟨C4, rE, hC4_pos, hrE_pos, hE⟩ := odd_shift_reduction_E C_near hCn_pos
  obtain ⟨rB, hrB_pos, hrB_le8, hB⟩ := bounded_x_estimate_B C_near hCn_pos
  -- Choose fixed `K := C4 / c1 + 1`!
  let K : ℝ := C4 / c1 + 1
  have hK_pos : 0 < K := by positivity
  have hKc1 : C4 ≤ K * c1 := by
    dsimp [K]; rw [add_mul, div_mul_cancel₀ _ hc1_pos.ne']; linarith
  -- Choose `r0 > 0` small enough for all bounds and `1 - r - K * r² ≥ 1/2`
  let r0 : ℝ := min (min rD rE) (min rB (min (1 / (4 * K + 8)) (Real.sqrt (ε0 / Real.pi ^ 2))))
  have hr0_pos : 0 < r0 := by positivity
  let C_final : ℝ := 25 * K * Real.pi ^ 4 * C_near ^ 4
  have hCfinal_pos : 0 < C_final := by positivity
  refine ⟨C_final, r0, hCfinal_pos, hr0_pos, fun r hr0 hrr0 => ?_⟩
  set δ : ℝ := distOdd (1 / r)
  obtain ⟨_, hδ0, hδ1⟩ := distOdd_eq_floor (1 / r)
  have hrrD : r ≤ rD := hrr0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrrE : r ≤ rE := hrr0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrrB : r ≤ rB := hrr0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_wt : r ≤ 1 / (4 * K + 8) :=
    hrr0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hwt_half : 1 / 2 ≤ 1 - r - K * r ^ 2 := by
    have h1 : r * (4 * K + 8) ≤ 1 := (le_div_iff₀ (by positivity)).mp hr_wt
    have hr1 : r ≤ 1 / 8 := by
      have hpos : 0 ≤ 4 * r * K := by positivity
      linarith
    have hKr2 : K * r ^ 2 ≤ K * r := by
      have hr2 : r ^ 2 ≤ r := by nlinarith [hr0, hr1]
      exact mul_le_mul_of_nonneg_left hr2 hK_pos.le
    linarith
  have hL_bd := symWorstL_bounds hr0.le (hrB_le8.trans' hrrB |>.trans (by norm_num))
  -- Apply `worstCost_ge_of_Bcirc_lower` with `L_lb := symWorstL r - C_final * r ^ 6 * δ`!
  have hlb : ∀ x : E4, symWorstL r - C_final * r ^ 6 * δ ≤ Bcirc r K δ x := by
    intro x
    by_cases hge : symWorstL r ≤ Bcirc r K δ x
    · linarith [show 0 ≤ C_final * r ^ 6 * δ by positivity]
    push Not at hge
    -- Since `Bcirc r K δ x < symWorstL r`, and `Bcirc = (1 - r - K r²) D0 + K r² D0Bar + r H`,
    -- nonnegativity of `D0Bar` and `H` gives `D0 x (r • x) ≤ 2 * symWorstL r ≤ (π²/2) r² ≤ ε0`!
    have hD0_le : D0 x (r • x) ≤ Real.pi ^ 2 / 2 * r ^ 2 := by
      have hD0Bar_nn : 0 ≤ D0Bar δ x (r • x) := by
        unfold D0Bar
        exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun θ _ => D0_nonneg _ _)
      have hH_nn : 0 ≤ r * shellH ((1 - r) • x) := mul_nonneg hr0.le (shellH_nonneg _)
      have hrew : Bcirc r K δ x =
          (1 - r - K * r ^ 2) * D0 x (r • x) + K * r ^ 2 * D0Bar δ x (r • x) +
          r * shellH ((1 - r) • x) := by unfold Bcirc Bfun; ring
      rw [hrew] at hge
      have h1 : (1 / 2 : ℝ) * D0 x (r • x) ≤ (1 - r - K * r ^ 2) * D0 x (r • x) :=
        mul_le_mul_of_nonneg_right hwt_half (D0_nonneg _ _)
      have h2 : 0 ≤ K * r ^ 2 * D0Bar δ x (r • x) := mul_nonneg (by positivity) hD0Bar_nn
      linarith
    have hD0_le_ε0 : D0 x (r • x) ≤ ε0 := by
      have h := hrr0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hsq := pow_le_pow_left₀ hr0.le h 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      have h1 : Real.pi ^ 2 * r ^ 2 ≤ ε0 := by
        have := (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mp hsq
        linarith
      linarith
    obtain ⟨p, q, hp, hq, hpq, hxp, hyq⟩ := hD0_small x (r • x) hD0_le_ε0
    have hsqrt_le : Real.sqrt (D0 x (r • x)) ≤ Real.pi * r := by
      have h1 : D0 x (r • x) ≤ (Real.pi * r) ^ 2 := by nlinarith [sq_nonneg Real.pi, sq_nonneg r]
      calc Real.sqrt (D0 x (r • x)) ≤ Real.sqrt ((Real.pi * r) ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.pi * r := Real.sqrt_sq (by positivity)
    have hxp_r : dist x p ≤ C_near * r := by
      calc dist x p ≤ C0 * Real.sqrt (D0 x (r • x)) := hxp
        _ ≤ C0 * (Real.pi * r) := mul_le_mul_of_nonneg_left hsqrt_le hC0_pos.le
        _ = C_near * r := by dsimp [C_near]; ring
    have hyq_r : dist (r • x) q ≤ C_near * r := by
      calc dist (r • x) q ≤ C0 * Real.sqrt (D0 x (r • x)) := hyq
        _ ≤ C0 * (Real.pi * r) := mul_le_mul_of_nonneg_left hsqrt_le hC0_pos.le
        _ = C_near * r := by dsimp [C_near]; ring
    by_cases hq0 : q = 0
    · -- Case 1 (`q = 0`): `‖x‖ ≤ C_near`, use `(B)` + `D0Bar_sub_D0_bounded`!
      subst hq0
      have hx_bd : ‖x‖ ≤ C_near := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le] at hyq_r
        nlinarith
      have hBx := hB r hr0 hrrB x hx_bd
      have hcorr := D0Bar_sub_D0_bounded hδ0 hδ1 x (r • x)
      have hnorm4 : ‖r • x‖ ^ 4 ≤ (C_near * r) ^ 4 := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith) 4
      have hcorr_r : -(25 * Real.pi ^ 4 * δ * (C_near * r) ^ 4) ≤ D0Bar δ x (r • x) - D0 x (r • x) := by
        have h1 := (abs_le.mp hcorr).1
        have h2 := mul_le_mul_of_nonneg_left hnorm4 (show 0 ≤ 25 * Real.pi ^ 4 * δ by positivity)
        linarith
      unfold Bcirc
      have hmul := mul_le_mul_of_nonneg_left hcorr_r (show 0 ≤ K * r ^ 2 by positivity)
      have hrew : K * r ^ 2 * -(25 * Real.pi ^ 4 * δ * (C_near * r) ^ 4) = -(C_final * r ^ 6 * δ) := by
        dsimp [C_final]; ring
      rw [hrew] at hmul
      linarith
    · -- Case 2 (`q ≠ 0`): combine `(D)` and `(E)` to get `symWorstL r ≤ Bcirc r K δ x`, contradiction!
      have hq_ge1 : 1 ≤ ‖q‖ := norm_ge_one_of_mem_dualD4_ne_zero hq hq0
      have hgain := hD r δ hr0 hrrD hδ0 hδ1 x (r • x) p q hp hq hpq hq0 hxp_r hyq_r hD0_le
      have hred := hE r hr0 hrrE x p q hp hq hpq hq0 hxp_r hyq_r
      have hmin_mono : min 1 (δ * ‖q‖) ≤ min 1 (δ * ‖q‖ ^ 2) := by
        refine min_le_min le_rfl ?_
        have : ‖q‖ ≤ ‖q‖ ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left this hδ0
      have hKr2_gain : C4 * r ^ 2 * min 1 (δ * ‖q‖) ≤ K * r ^ 2 * (D0Bar δ x (r • x) - D0 x (r • x)) := by
        calc C4 * r ^ 2 * min 1 (δ * ‖q‖)
            ≤ (K * c1) * r ^ 2 * min 1 (δ * ‖q‖ ^ 2) := by
              have h1 := mul_le_mul_of_nonneg_right hKc1 (sq_nonneg r)
              exact mul_le_mul h1 hmin_mono (le_min zero_le_one (by positivity)) (by positivity)
          _ = K * r ^ 2 * (c1 * min 1 (δ * ‖q‖ ^ 2)) := by ring
          _ ≤ K * r ^ 2 * (D0Bar δ x (r • x) - D0 x (r • x)) :=
              mul_le_mul_of_nonneg_left hgain (by positivity)
      unfold Bcirc at hge
      linarith
  have hw := worstCost_ge_of_Bcirc_lower hr0 hK_pos.le (by linarith) hδ0 hδ1 hlb
  linarith

end CheckerboardWeights
