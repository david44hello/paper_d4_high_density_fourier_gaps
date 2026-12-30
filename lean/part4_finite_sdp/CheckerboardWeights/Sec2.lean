-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CheckerboardWeights.Sec2Bump
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Section 2: Finite Sine-Weighted PSD Matrix Limit and Quantitative Bound

Proves `section2_proposition` and `section2_quantitative_variant` unconditionally.
-/

@[expose] public section
noncomputable section

namespace CheckerboardWeights

open Real MeasureTheory Filter
open scoped InnerProductSpace Matrix Topology ENNReal Classical BigOperators BoundedContinuousFunction

/-! ## 0. Small Local Helpers (Avoids Unfolding Heavy Types) -/

private lemma hatKernel_nonneg_local (x : E4) : 0 ≤ hatKernel x :=
  Finset.prod_nonneg fun _ _ => le_max_left _ _

private lemma prod_le_one_local {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) : ∏ i ∈ s, x i ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons]
    have ha0 := h0 a (Finset.mem_cons_self a s)
    have ha1 := h1 a (Finset.mem_cons_self a s)
    have hp0 : 0 ≤ ∏ i ∈ s, x i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_cons_of_mem hi)
    have hp1 := ih (fun i hi => h0 i (Finset.mem_cons_of_mem hi)) (fun i hi => h1 i (Finset.mem_cons_of_mem hi))
    nlinarith

private lemma sq_sum_le_card_mul_sum_sq_local {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i j : ι, (f i - f j) ^ 2 = (f i) ^ 2 + (f j) ^ 2 - 2 * (f i * f j) := fun _ _ => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, sq]
    ring
  linarith

private lemma continuous_finset_sum_local {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a => ∑ b ∈ s, f b a) := by
  induction s using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons b s hbs ih =>
    simp only [Finset.sum_cons]
    exact (hf b (Finset.mem_cons_self b s)).add (ih fun c hc => hf c (Finset.mem_cons_of_mem hc))

private lemma continuous_finset_prod_local {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a => ∏ b ∈ s, f b a) := by
  induction s using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons b s hbs ih =>
    simp only [Finset.prod_cons]
    exact (hf b (Finset.mem_cons_self b s)).mul (ih fun c hc => hf c (Finset.mem_cons_of_mem hc))

private lemma integrable_finset_sum_local {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun a => ∑ b ∈ s, f b a) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hbs ih =>
    simp only [Finset.sum_cons]
    exact (hf b (Finset.mem_cons_self b s)).add (ih fun c hc => hf c (Finset.mem_cons_of_mem hc))

private lemma integral_finset_sum_local {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Integrable (f b) μ) :
    (∫ a, (∑ b ∈ s, f b a) ∂μ) = ∑ b ∈ s, ∫ a, f b a ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hbs ih =>
    simp only [Finset.sum_cons]
    rw [integral_add (hf b (Finset.mem_cons_self b s))
      (integrable_finset_sum_local s f fun c hc => hf c (Finset.mem_cons_of_mem hc)),
      ih fun c hc => hf c (Finset.mem_cons_of_mem hc)]

private lemma prod_sum_fin4 {α : Type*} [DecidableEq α] (S : Fin 4 → Finset α) (f : Fin 4 → α → ℝ) :
    (∏ i : Fin 4, ∑ a ∈ S i, f i a) = ∑ g ∈ Fintype.piFinset S, ∏ i : Fin 4, f i (g i) := by
  rw [Fin.prod_univ_four]
  have h1 : (∑ a ∈ S 0, f 0 a) * (∑ b ∈ S 1, f 1 b) * (∑ c ∈ S 2, f 2 c) * (∑ d ∈ S 3, f 3 d) =
      ∑ p ∈ (S 0 ×ˢ (S 1 ×ˢ (S 2 ×ˢ S 3))),
        f 0 p.1 * f 1 p.2.1 * f 2 p.2.2.1 * f 3 p.2.2.2 := by
    simp_rw [Finset.sum_product]
    calc (∑ a ∈ S 0, f 0 a) * (∑ b ∈ S 1, f 1 b) * (∑ c ∈ S 2, f 2 c) * (∑ d ∈ S 3, f 3 d)
        = (∑ a ∈ S 0, f 0 a) * ((∑ b ∈ S 1, f 1 b) * ((∑ c ∈ S 2, f 2 c) * (∑ d ∈ S 3, f 3 d))) := by ring
      _ = ∑ a ∈ S 0, ∑ b ∈ S 1, ∑ c ∈ S 2, ∑ d ∈ S 3, f 0 a * (f 1 b * (f 2 c * f 3 d)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ a ∈ S 0, ∑ b ∈ S 1, ∑ c ∈ S 2, ∑ d ∈ S 3, f 0 a * f 1 b * f 2 c * f 3 d := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1]
  refine Finset.sum_bij (fun p _ => ![p.1, p.2.1, p.2.2.1, p.2.2.2]) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product] at hp
    rw [Fintype.mem_piFinset]
    intro i; fin_cases i <;> simp [hp]
  · intro p₁ _ p₂ _ h
    have h0 := congrFun h 0; have h1' := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1' h2 h3
    exact Prod.ext h0 (Prod.ext h1' (Prod.ext h2 h3))
  · intro g hg
    rw [Fintype.mem_piFinset] at hg
    refine ⟨(g 0, (g 1, (g 2, g 3))), ?_, ?_⟩
    · simp only [Finset.mem_product]; exact ⟨hg 0, hg 1, hg 2, hg 3⟩
    · ext i; fin_cases i <;> simp
  · intro p _
    rw [Fin.prod_univ_four]; simp

/-! ## 1. 1D & 4D Sine-Weight Identities and Autocorrelation Bound -/

private def a1 (N : ℕ) (r : ℤ) : ℝ :=
  if 1 ≤ r ∧ r ≤ ((2 * N ^ 2 + 1 : ℕ) : ℤ) then
    Real.sqrt (2 / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) *
      Real.sin (Real.pi * (r : ℝ) / ((2 * N ^ 2 + 2 : ℕ) : ℝ))
  else 0

private lemma a1_nonneg (N : ℕ) (r : ℤ) : 0 ≤ a1 N r := by
  unfold a1
  split_ifs with hr
  · refine mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
    · have h1 : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ r by omega)
      positivity
    · have hle : (r : ℝ) ≤ ((2 * N ^ 2 + 2 : ℕ) : ℝ) := by
        have : r ≤ ((2 * N ^ 2 + 2 : ℕ) : ℤ) := by omega
        exact_mod_cast this
      have hpos : (0 : ℝ) < ((2 * N ^ 2 + 2 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hpos]
      nlinarith [Real.pi_pos]
  · exact le_rfl

private lemma a1_zero (N : ℕ) : a1 N 0 = 0 := by simp [a1]

private lemma a1_top (N : ℕ) : a1 N ((2 * N ^ 2 + 2 : ℕ) : ℤ) = 0 := by
  unfold a1; rw [if_neg (by omega)]

private lemma a1_eq_sin_formula (N : ℕ) {r : ℤ} (h0 : 0 ≤ r) (hle : r ≤ ((2 * N ^ 2 + 2 : ℕ) : ℤ)) :
    a1 N r = Real.sqrt (2 / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) *
      Real.sin (Real.pi * (r : ℝ) / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) := by
  by_cases h1 : r = 0
  · subst h1; simp [a1]
  · by_cases h2 : r = ((2 * N ^ 2 + 2 : ℕ) : ℤ)
    · subst h2
      rw [a1_top]
      have harg : Real.pi * (((2 * N ^ 2 + 2 : ℕ) : ℤ) : ℝ) / ((2 * N ^ 2 + 2 : ℕ) : ℝ) = Real.pi := by
        have hpos : ((2 * N ^ 2 + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [Int.cast_natCast, mul_div_cancel_right₀ _ hpos]
      rw [harg, Real.sin_pi, mul_zero]
    · unfold a1; rw [if_pos (by omega)]

private lemma sum_cos_two_mul_theta {M : ℕ} (hM : 2 ≤ M) :
    (∑ k ∈ Finset.Ico 1 M, Real.cos (2 * (k : ℝ) * (Real.pi / (M : ℝ)))) = -1 := by
  set θ : ℝ := Real.pi / (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hM_pos
  have hθ_lt : θ < Real.pi := by
    rw [div_lt_iff₀ hM_pos]
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hterm : ∀ k : ℕ,
      2 * Real.sin θ * Real.cos (2 * (k : ℝ) * θ) =
      Real.sin ((2 * (k : ℝ) + 1) * θ) - Real.sin ((2 * (k : ℝ) - 1) * θ) := by
    intro k
    have h1 : (2 * (k : ℝ) + 1) * θ = 2 * (k : ℝ) * θ + θ := by ring
    have h2 : (2 * (k : ℝ) - 1) * θ = 2 * (k : ℝ) * θ - θ := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have hsum : 2 * Real.sin θ * ∑ k ∈ Finset.Ico 1 M, Real.cos (2 * (k : ℝ) * θ) =
      Real.sin ((2 * (M : ℝ) - 1) * θ) - Real.sin θ := by
    rw [Finset.mul_sum]
    have hrew : ∑ k ∈ Finset.Ico 1 M, 2 * Real.sin θ * Real.cos (2 * (k : ℝ) * θ) =
        ∑ k ∈ Finset.Ico 1 M, (Real.sin ((2 * ((k + 1 : ℕ) : ℝ) - 1) * θ) - Real.sin ((2 * (k : ℝ) - 1) * θ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hterm k]; push_cast; ring_nf
    rw [hrew, Finset.sum_Ico_sub (f := fun k : ℕ => Real.sin ((2 * (k : ℝ) - 1) * θ)) (by omega)]
    norm_num
  have hsin_end : Real.sin ((2 * (M : ℝ) - 1) * θ) = -Real.sin θ := by
    have harg : (2 * (M : ℝ) - 1) * θ = -θ + 2 * Real.pi := by
      simp only [θ]; field_simp [hM_pos.ne']; ring
    rw [harg, Real.sin_add_two_pi, Real.sin_neg]
  rw [hsin_end] at hsum
  nlinarith

private lemma sum_cos_odd_mul_theta {M : ℕ} (hM : 3 ≤ M) :
    (∑ k ∈ Finset.Ico 1 (M - 1), Real.cos ((2 * (k : ℝ) + 1) * (Real.pi / (M : ℝ)))) =
      -2 * Real.cos (Real.pi / (M : ℝ)) := by
  set θ : ℝ := Real.pi / (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hM_pos
  have hθ_lt : θ < Real.pi := by
    rw [div_lt_iff₀ hM_pos]
    have : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hterm : ∀ k : ℕ,
      2 * Real.sin θ * Real.cos ((2 * (k : ℝ) + 1) * θ) =
      Real.sin ((2 * (k : ℝ) + 2) * θ) - Real.sin (2 * (k : ℝ) * θ) := by
    intro k
    have h1 : (2 * (k : ℝ) + 2) * θ = (2 * (k : ℝ) + 1) * θ + θ := by ring
    have h2 : 2 * (k : ℝ) * θ = (2 * (k : ℝ) + 1) * θ - θ := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have hsum : 2 * Real.sin θ * ∑ k ∈ Finset.Ico 1 (M - 1), Real.cos ((2 * (k : ℝ) + 1) * θ) =
      Real.sin (2 * ((M - 1 : ℕ) : ℝ) * θ) - Real.sin (2 * θ) := by
    rw [Finset.mul_sum]
    have hrew : ∑ k ∈ Finset.Ico 1 (M - 1), 2 * Real.sin θ * Real.cos ((2 * (k : ℝ) + 1) * θ) =
        ∑ k ∈ Finset.Ico 1 (M - 1), (Real.sin (2 * ((k + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (k : ℝ) * θ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hterm k]; push_cast; ring_nf
    rw [hrew, Finset.sum_Ico_sub (f := fun k : ℕ => Real.sin (2 * (k : ℝ) * θ)) (by omega)]
    norm_num
  have hsin_end : Real.sin (2 * ((M - 1 : ℕ) : ℝ) * θ) = -Real.sin (2 * θ) := by
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have harg : 2 * ((M - 1 : ℕ) : ℝ) * θ = -(2 * θ) + 2 * Real.pi := by
      rw [hcast]; simp only [θ]; field_simp [hM_pos.ne']; ring
    rw [harg, Real.sin_add_two_pi, Real.sin_neg]
  rw [hsin_end, Real.sin_two_mul] at hsum
  nlinarith

private lemma a1_sum_sq (N : ℕ) :
    (∑ k : Fin (2 * N ^ 2 + 1), (a1 N (k.val + 1)) ^ 2) = 1 := by
  set M : ℕ := 2 * N ^ 2 + 2
  have hM_ge : 2 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hrew : (∑ k : Fin (2 * N ^ 2 + 1), (a1 N (k.val + 1)) ^ 2) =
      (2 / (M : ℝ)) * ∑ k ∈ Finset.Ico 1 M, Real.sin (Real.pi * (k : ℝ) / (M : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k.val + 1) ?_ ?_ ?_ ?_
    · intro k _; simp [M]; omega
    · intro a _ b _ h; exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_Ico] at hm
      exact ⟨⟨m - 1, by dsimp only [M] at hm; omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hm.1⟩
    · intro k _
      have hkl : k.val < 2 * N ^ 2 + 1 := k.isLt
      have hk1 : 1 ≤ ((k.val : ℤ) + 1) ∧ ((k.val : ℤ) + 1) ≤ ((2 * N ^ 2 + 1 : ℕ) : ℤ) := by omega
      unfold a1
      rw [if_pos hk1, mul_pow, Real.sq_sqrt (by positivity)]
      simp only [M, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_pow]
      ring
  rw [hrew]
  have hsin2 : ∀ k : ℕ, Real.sin (Real.pi * (k : ℝ) / (M : ℝ)) ^ 2 =
      (1 - Real.cos (2 * (k : ℝ) * (Real.pi / (M : ℝ)))) / 2 := by
    intro k
    have harg : 2 * (k : ℝ) * (Real.pi / (M : ℝ)) = 2 * (Real.pi * (k : ℝ) / (M : ℝ)) := by ring
    rw [harg, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi * (k : ℝ) / (M : ℝ))]
  simp_rw [hsin2, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div, sum_cos_two_mul_theta hM_ge]
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hcast]
  field_simp [hM_pos.ne']
  ring

private lemma a1_unit_shift (N : ℕ) (hN : 1 ≤ N) :
    (∑ r ∈ Finset.Icc (0 : ℤ) ((2 * N ^ 2 + 1 : ℕ) : ℤ), (a1 N (r + 1) - a1 N r) ^ 2) ≤
      (Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) ^ 2 := by
  set Q : ℕ := 2 * N ^ 2 + 1 with hQ_def
  set M : ℕ := 2 * N ^ 2 + 2 with hM_def
  have hQ_pos : 1 ≤ Q := by omega
  have hM_eq : M = Q + 1 := by omega
  have hM_ge3 : 3 ≤ M := by
    have hN2 : 1 ≤ N ^ 2 := by nlinarith
    omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsum_sq1 : ∑ r ∈ Finset.Icc (0 : ℤ) (Q : ℤ), (a1 N r) ^ 2 = 1 := by
    rw [← a1_sum_sq N]
    have hsplit : Finset.Icc (0 : ℤ) (Q : ℤ) = insert 0 (Finset.Icc (1 : ℤ) (Q : ℤ)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), a1_zero, zero_pow two_ne_zero, zero_add]
    symm
    refine Finset.sum_bij (fun k _ => ((k.val + 1 : ℕ) : ℤ)) ?_ ?_ ?_ ?_
    · intro k _; have := k.isLt; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; exact Fin.ext (by omega)
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      have htn : ((r - 1).toNat : ℤ) = r - 1 := Int.toNat_of_nonneg (by omega)
      have hlt : (r - 1).toNat < 2 * N ^ 2 + 1 := by
        have : r ≤ ((2 * N ^ 2 + 1 : ℕ) : ℤ) := by rw [← hQ_def]; exact hr.2
        omega
      refine ⟨⟨(r - 1).toNat, hlt⟩, Finset.mem_univ _, by push_cast; omega⟩
    · intro k _; push_cast; rfl
  have hsum_sq2 : ∑ r ∈ Finset.Icc (0 : ℤ) (Q : ℤ), (a1 N (r + 1)) ^ 2 = 1 := by
    rw [← a1_sum_sq N]
    have hsplit : Finset.Icc (0 : ℤ) (Q : ℤ) = insert (Q : ℤ) (Finset.Icc (0 : ℤ) ((Q - 1 : ℕ) : ℤ)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      show (Q : ℤ) + 1 = ((2 * N ^ 2 + 2 : ℕ) : ℤ) by omega, a1_top,
      zero_pow two_ne_zero, zero_add]
    symm
    refine Finset.sum_bij (fun k _ => (k.val : ℤ)) ?_ ?_ ?_ ?_
    · intro k _; have := k.isLt; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; exact Fin.ext (by omega)
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      have htn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
      have hlt : r.toNat < 2 * N ^ 2 + 1 := by omega
      exact ⟨⟨r.toNat, hlt⟩, Finset.mem_univ _, by omega⟩
    · intro k _; rfl
  have hcross : ∑ r ∈ Finset.Icc (0 : ℤ) (Q : ℤ), a1 N (r + 1) * a1 N r =
      Real.cos (Real.pi / (M : ℝ)) := by
    have hsplit : Finset.Icc (0 : ℤ) (Q : ℤ) =
        insert 0 (insert (Q : ℤ) (Finset.Icc (1 : ℤ) ((Q - 1 : ℕ) : ℤ))) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      a1_zero, mul_zero, zero_add,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      show (Q : ℤ) + 1 = ((2 * N ^ 2 + 2 : ℕ) : ℤ) by omega, a1_top, zero_mul, zero_add]
    have hbij : (∑ r ∈ Finset.Icc (1 : ℤ) ((Q - 1 : ℕ) : ℤ), a1 N (r + 1) * a1 N r) =
        (1 / (M : ℝ)) * ∑ k ∈ Finset.Ico 1 (M - 1),
          (Real.cos (Real.pi / (M : ℝ)) - Real.cos ((2 * (k : ℝ) + 1) * (Real.pi / (M : ℝ)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => r.toNat) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_Ico]; omega
      · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
      · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨(k : ℤ), by rw [Finset.mem_Icc]; omega, by omega⟩
      · intro r hr
        rw [Finset.mem_Icc] at hr
        rw [a1_eq_sin_formula N (by omega) (by omega), a1_eq_sin_formula N (by omega) (by omega)]
        have hsq : Real.sqrt (2 / (M : ℝ)) * Real.sqrt (2 / (M : ℝ)) = 2 / (M : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        have hcast : (r.toNat : ℝ) = (r : ℝ) := by
          have h1 : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
          exact_mod_cast h1
        rw [hcast]
        have hprod : 2 * Real.sin (Real.pi * ((r + 1 : ℤ) : ℝ) / (M : ℝ)) *
            Real.sin (Real.pi * (r : ℝ) / (M : ℝ)) =
            Real.cos (Real.pi / (M : ℝ)) - Real.cos ((2 * (r : ℝ) + 1) * (Real.pi / (M : ℝ))) := by
          have h1 := Real.cos_sub (Real.pi * ((r + 1 : ℤ) : ℝ) / (M : ℝ)) (Real.pi * (r : ℝ) / (M : ℝ))
          have h2 := Real.cos_add (Real.pi * ((r + 1 : ℤ) : ℝ) / (M : ℝ)) (Real.pi * (r : ℝ) / (M : ℝ))
          have ha : Real.pi * ((r + 1 : ℤ) : ℝ) / (M : ℝ) - Real.pi * (r : ℝ) / (M : ℝ) =
              Real.pi / (M : ℝ) := by push_cast; ring
          have hb : Real.pi * ((r + 1 : ℤ) : ℝ) / (M : ℝ) + Real.pi * (r : ℝ) / (M : ℝ) =
              (2 * (r : ℝ) + 1) * (Real.pi / (M : ℝ)) := by push_cast; ring
          rw [ha] at h1; rw [hb] at h2; linarith
        calc Real.sqrt (2 / (M : ℝ)) * Real.sin (Real.pi * ((r + 1 : ℤ) : ℝ) / (M : ℝ)) *
              (Real.sqrt (2 / (M : ℝ)) * Real.sin (Real.pi * (r : ℝ) / (M : ℝ)))
            = (Real.sqrt (2 / (M : ℝ)) * Real.sqrt (2 / (M : ℝ))) *
              (Real.sin (Real.pi * ((r + 1 : ℤ) : ℝ) / (M : ℝ)) * Real.sin (Real.pi * (r : ℝ) / (M : ℝ))) := by ring
          _ = (1 / (M : ℝ)) * (2 * Real.sin (Real.pi * ((r + 1 : ℤ) : ℝ) / (M : ℝ)) *
              Real.sin (Real.pi * (r : ℝ) / (M : ℝ))) := by rw [hsq]; ring
          _ = _ := by rw [hprod]
    rw [hbij, Finset.sum_sub_distrib, sum_cos_odd_mul_theta hM_ge3]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcast : ((M - 1 - 1 : ℕ) : ℝ) = (M : ℝ) - 2 := by
      have : M - 1 - 1 = M - 2 := by omega
      rw [this, Nat.cast_sub (by omega)]; norm_num
    rw [hcast]
    field_simp [hM_pos.ne']
    ring
  have hexpand :
      (∑ r ∈ Finset.Icc (0 : ℤ) (Q : ℤ), (a1 N (r + 1) - a1 N r) ^ 2) =
      2 * (1 - Real.cos (Real.pi / (M : ℝ))) := by
    have hsub : ∀ r : ℤ, (a1 N (r + 1) - a1 N r) ^ 2 =
        (a1 N (r + 1)) ^ 2 + (a1 N r) ^ 2 - 2 * (a1 N (r + 1) * a1 N r) := fun _ => by ring
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_sq1, hsum_sq2, hcross]
    ring
  rw [hexpand]
  -- `2 (1 - cos x) = 4 sin²(x/2) ≤ 4 (x/2)² = x²`
  set x : ℝ := Real.pi / (M : ℝ)
  have h1 : 2 * (1 - Real.cos x) = 4 * Real.sin (x / 2) ^ 2 := by
    have : x = 2 * (x / 2) := by ring
    conv_lhs => rw [this, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [h1]
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    nlinarith [abs_nonneg (Real.sin (x / 2)), abs_nonneg (x / 2)]
  linarith

private def r1 (N : ℕ) (l : ℤ) : ℝ :=
  ∑ k : Fin (2 * N ^ 2 + 1), a1 N (k.val + 1) * a1 N (k.val + 1 + l)

private lemma r1_nonneg (N : ℕ) (l : ℤ) : 0 ≤ r1 N l :=
  Finset.sum_nonneg fun k _ => mul_nonneg (a1_nonneg N _) (a1_nonneg N _)

private lemma r1_neg (N : ℕ) (l : ℤ) : r1 N (-l) = r1 N l := by
  set Q : ℕ := 2 * N ^ 2 + 1 with hQ_def
  unfold r1
  have hsum_box : ∀ m : ℤ, r1 N m =
      ∑ r ∈ Finset.Icc (-|m| - 1) ((Q : ℤ) + 1 + |m|), a1 N r * a1 N (r + m) := by
    intro m
    unfold r1
    have hsub : ∀ r ∈ Finset.Icc (-|m| - 1) ((Q : ℤ) + 1 + |m|),
        r ∉ Finset.Icc (1 : ℤ) (Q : ℤ) → a1 N r * a1 N (r + m) = 0 := by
      intro r _ hr
      rw [Finset.mem_Icc] at hr
      have : a1 N r = 0 := by unfold a1; rw [if_neg hr]
      rw [this, zero_mul]
    rw [← Finset.sum_subset (show Finset.Icc (1 : ℤ) (Q : ℤ) ⊆
        Finset.Icc (-|m| - 1) ((Q : ℤ) + 1 + |m|) from by
          intro r hr; rw [Finset.mem_Icc] at hr ⊢; have := abs_nonneg m; omega) hsub]
    refine Finset.sum_bij (fun k _ => ((k.val + 1 : ℕ) : ℤ)) ?_ ?_ ?_ ?_
    · intro k _; have := k.isLt; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; exact Fin.ext (by omega)
    · intro r hr; rw [Finset.mem_Icc] at hr
      have htn : ((r - 1).toNat : ℤ) = r - 1 := Int.toNat_of_nonneg (by omega)
      have hlt : (r - 1).toNat < 2 * N ^ 2 + 1 := by
        have : r ≤ ((2 * N ^ 2 + 1 : ℕ) : ℤ) := by rw [← hQ_def]; exact hr.2
        omega
      exact ⟨⟨(r - 1).toNat, hlt⟩, Finset.mem_univ _, by push_cast; omega⟩
    · intro k _; push_cast; rfl
  have h1 := hsum_box (-l)
  have h2 := hsum_box l
  unfold r1 at h1 h2
  rw [h1, h2]
  have habs : |-l| = |l| := abs_neg l
  rw [habs]
  refine Finset.sum_bij_ne_zero (fun r _ _ => r - l) ?_ ?_ ?_ ?_
  · intro r hr hne
    have ha : a1 N r ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have hb : a1 N (r + -l) ≠ 0 := fun h => hne (by rw [h, mul_zero])
    have hr1 : 1 ≤ r ∧ r ≤ (Q : ℤ) := by
      by_contra hc; exact ha (by unfold a1; rw [if_neg hc])
    have hr2 : 1 ≤ r - l ∧ r - l ≤ (Q : ℤ) := by
      by_contra hc; exact hb (by unfold a1; rw [if_neg (by omega)])
    rw [Finset.mem_Icc]; have := abs_nonneg l; omega
  · intro a _ _ b _ _ h; omega
  · intro s hs hne
    have ha : a1 N s ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have hb : a1 N (s + l) ≠ 0 := fun h => hne (by rw [h, mul_zero])
    have hs1 : 1 ≤ s ∧ s ≤ (Q : ℤ) := by
      by_contra hc; exact ha (by unfold a1; rw [if_neg hc])
    have hs2 : 1 ≤ s + l ∧ s + l ≤ (Q : ℤ) := by
      by_contra hc; exact hb (by unfold a1; rw [if_neg hc])
    refine ⟨s + l, ?_, ?_, by omega⟩
    · rw [Finset.mem_Icc]; have := abs_nonneg l; omega
    · intro h0; apply hne; rw [show s + l + -l = s by ring, mul_comm] at h0; exact h0
  · intro r _ _; rw [show r - l + l = r by ring, show r + -l = r - l by ring, mul_comm]

private lemma r1_bound (N : ℕ) (hN : 1 ≤ N) (l : ℤ) :
    r1 N l ≤ 1 ∧ 1 - r1 N l ≤ (Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) ^ 2 * (l : ℝ) ^ 2 / 2 := by
  set Q : ℕ := 2 * N ^ 2 + 1 with hQ_def
  suffices hnonneg : ∀ m : ℕ,
      r1 N (m : ℤ) ≤ 1 ∧ 1 - r1 N (m : ℤ) ≤ (Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) ^ 2 * (m : ℝ) ^ 2 / 2 by
    by_cases hl : 0 ≤ l
    · have h := hnonneg l.toNat
      have heq : (l.toNat : ℤ) = l := Int.toNat_of_nonneg hl
      have heqr : (l.toNat : ℝ) = (l : ℝ) := by exact_mod_cast heq
      rwa [heq, heqr] at h
    · have h := hnonneg (-l).toNat
      have heq : ((-l).toNat : ℤ) = -l := Int.toNat_of_nonneg (by omega)
      have heqr : ((-l).toNat : ℝ) = -(l : ℝ) := by exact_mod_cast heq
      rw [heq, heqr, r1_neg, neg_sq] at h
      exact h
  intro m
  set B : Finset ℤ := Finset.Icc (-(m : ℤ) - 1) ((Q : ℤ) + 1 + (m : ℤ))
  have ha1_sq_shift : ∀ t : ℤ, 0 ≤ t → t ≤ (m : ℤ) →
      ∑ r ∈ B, (a1 N (r + t)) ^ 2 = 1 := by
    intro t ht0 htm
    rw [← a1_sum_sq N]
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ => ((k.val + 1 : ℕ) : ℤ) - t) ?_ ?_ ?_ ?_
    · intro k _ _; have := k.isLt; simp only [B, Finset.mem_Icc]; omega
    · intro a _ _ b _ _ h; exact Fin.ext (by omega)
    · intro r _ hne
      have ha : a1 N (r + t) ≠ 0 := fun h => hne (by rw [h, zero_pow two_ne_zero])
      have hrt : 1 ≤ r + t ∧ r + t ≤ (Q : ℤ) := by
        by_contra hc; exact ha (by unfold a1; rw [if_neg hc])
      have htn : ((r + t - 1).toNat : ℤ) = r + t - 1 := Int.toNat_of_nonneg (by omega)
      have hlt : (r + t - 1).toNat < 2 * N ^ 2 + 1 := by
        have : r + t ≤ ((2 * N ^ 2 + 1 : ℕ) : ℤ) := by rw [← hQ_def]; exact hrt.2
        omega
      refine ⟨⟨(r + t - 1).toNat, hlt⟩, Finset.mem_univ _, ?_, by push_cast; omega⟩
      intro h0; apply hne
      have : (((r + t - 1).toNat : ℕ) : ℤ) + 1 = r + t := by omega
      rwa [this] at h0
    · intro k _ _; push_cast; ring_nf
  have hr1_eq_B : r1 N (m : ℤ) = ∑ r ∈ B, a1 N r * a1 N (r + (m : ℤ)) := by
    unfold r1
    refine Finset.sum_bij_ne_zero (fun k _ _ => ((k.val + 1 : ℕ) : ℤ)) ?_ ?_ ?_ ?_
    · intro k _ _; have := k.isLt; simp only [B, Finset.mem_Icc]; omega
    · intro a _ _ b _ _ h; exact Fin.ext (by omega)
    · intro r _ hne
      have ha : a1 N r ≠ 0 := fun h => hne (by rw [h, zero_mul])
      have hr : 1 ≤ r ∧ r ≤ (Q : ℤ) := by
        by_contra hc; exact ha (by unfold a1; rw [if_neg hc])
      have htn : ((r - 1).toNat : ℤ) = r - 1 := Int.toNat_of_nonneg (by omega)
      have hlt : (r - 1).toNat < 2 * N ^ 2 + 1 := by
        have : r ≤ ((2 * N ^ 2 + 1 : ℕ) : ℤ) := by rw [← hQ_def]; exact hr.2
        omega
      refine ⟨⟨(r - 1).toNat, hlt⟩, Finset.mem_univ _, ?_, by push_cast; omega⟩
      intro h0; apply hne
      have : (((r - 1).toNat : ℕ) : ℤ) + 1 = r := by omega
      rwa [this] at h0
    · intro k _ _; push_cast; rfl
  have hdiff_id : ∑ r ∈ B, (a1 N (r + (m : ℤ)) - a1 N r) ^ 2 = 2 * (1 - r1 N (m : ℤ)) := by
    have hsq : ∀ r : ℤ, (a1 N (r + (m : ℤ)) - a1 N r) ^ 2 =
        (a1 N (r + (m : ℤ))) ^ 2 + (a1 N r) ^ 2 - 2 * (a1 N r * a1 N (r + (m : ℤ))) := fun _ => by ring
    simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ha1_sq_shift m (by omega) le_rfl, ← hr1_eq_B]
    have h0 := ha1_sq_shift 0 le_rfl (by omega)
    simp only [add_zero] at h0
    rw [h0]; ring
  have hle1 : r1 N (m : ℤ) ≤ 1 := by
    have hnn : 0 ≤ ∑ r ∈ B, (a1 N (r + (m : ℤ)) - a1 N r) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  refine ⟨hle1, ?_⟩
  have htele : ∀ r : ℤ, (a1 N (r + (m : ℤ)) - a1 N r) ^ 2 ≤
      (m : ℝ) * ∑ t ∈ Finset.range m, (a1 N (r + (t : ℤ) + 1) - a1 N (r + (t : ℤ))) ^ 2 := by
    intro r
    have hsum : a1 N (r + (m : ℤ)) - a1 N r =
        ∑ t ∈ Finset.range m, (a1 N (r + ((t + 1 : ℕ) : ℤ)) - a1 N (r + (t : ℤ))) := by
      rw [Finset.sum_range_sub (f := fun t : ℕ => a1 N (r + (t : ℤ)))]
      simp
    have hcs := sq_sum_le_card_mul_sum_sq_local (Finset.range m)
      (fun t : ℕ => a1 N (r + ((t + 1 : ℕ) : ℤ)) - a1 N (r + (t : ℤ)))
    rw [← hsum, Finset.card_range] at hcs
    convert hcs using 2
    refine Finset.sum_congr rfl fun t _ => ?_
    push_cast; ring_nf
  have hunit_B : ∀ t ∈ Finset.range m,
      ∑ r ∈ B, (a1 N (r + (t : ℤ) + 1) - a1 N (r + (t : ℤ))) ^ 2 ≤
        (Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) ^ 2 := by
    intro t ht
    rw [Finset.mem_range] at ht
    have heq : ∑ r ∈ B, (a1 N (r + (t : ℤ) + 1) - a1 N (r + (t : ℤ))) ^ 2 =
        ∑ s ∈ Finset.Icc (0 : ℤ) (Q : ℤ), (a1 N (s + 1) - a1 N s) ^ 2 := by
      refine Finset.sum_bij_ne_zero (fun r _ _ => r + (t : ℤ)) ?_ ?_ ?_ ?_
      · intro r _ hne
        rw [Finset.mem_Icc]
        by_contra hc
        apply hne
        have h1 : a1 N (r + (t : ℤ) + 1) = 0 := by unfold a1; rw [if_neg (by omega)]
        have h2 : a1 N (r + (t : ℤ)) = 0 := by unfold a1; rw [if_neg (by omega)]
        rw [h1, h2]; ring
      · intro a _ _ b _ _ h; omega
      · intro s hs hne
        rw [Finset.mem_Icc] at hs
        refine ⟨s - (t : ℤ), by simp only [B, Finset.mem_Icc]; omega, ?_, by omega⟩
        simpa [sub_add_cancel] using hne
      · intro r _ _; rfl
    rw [heq]
    exact a1_unit_shift N hN
  have htot : 2 * (1 - r1 N (m : ℤ)) ≤
      (m : ℝ) ^ 2 * (Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) ^ 2 := by
    rw [← hdiff_id]
    calc ∑ r ∈ B, (a1 N (r + (m : ℤ)) - a1 N r) ^ 2
        ≤ ∑ r ∈ B, (m : ℝ) * ∑ t ∈ Finset.range m,
            (a1 N (r + (t : ℤ) + 1) - a1 N (r + (t : ℤ))) ^ 2 :=
          Finset.sum_le_sum fun r _ => htele r
      _ = (m : ℝ) * ∑ t ∈ Finset.range m, ∑ r ∈ B,
            (a1 N (r + (t : ℤ) + 1) - a1 N (r + (t : ℤ))) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (m : ℝ) * ∑ _t ∈ Finset.range m, (Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hunit_B) (Nat.cast_nonneg m)
      _ = (m : ℝ) ^ 2 * (Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  linarith

private def r4 (N : ℕ) (l : Fin 4 → ℤ) : ℝ := ∏ i : Fin 4, r1 N (l i)

private lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∏ i ∈ s, x i ≤ ∑ i ∈ s, (1 - x i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    have ha0 := h0 a (Finset.mem_cons_self a s)
    have ha1 := h1 a (Finset.mem_cons_self a s)
    have hp0 : 0 ≤ ∏ i ∈ s, x i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_cons_of_mem hi)
    have hp1 : ∏ i ∈ s, x i ≤ 1 := prod_le_one_local s x
      (fun i hi => h0 i (Finset.mem_cons_of_mem hi)) (fun i hi => h1 i (Finset.mem_cons_of_mem hi))
    have hih := ih (fun i hi => h0 i (Finset.mem_cons_of_mem hi))
      (fun i hi => h1 i (Finset.mem_cons_of_mem hi))
    nlinarith

private lemma r4_bound (N : ℕ) (hN : 1 ≤ N) (l : Fin 4 → ℤ) :
    0 ≤ 1 - r4 N l ∧
    1 - r4 N l ≤ (Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) ^ 2 * (∑ i : Fin 4, (l i : ℝ) ^ 2) / 2 := by
  have hle : r4 N l ≤ 1 := prod_le_one_local Finset.univ (fun i => r1 N (l i))
    (fun i _ => r1_nonneg N (l i)) (fun i _ => (r1_bound N hN (l i)).1)
  refine ⟨by linarith, ?_⟩
  calc 1 - r4 N l ≤ ∑ i : Fin 4, (1 - r1 N (l i)) :=
        one_sub_prod_le_sum Finset.univ (fun i => r1 N (l i))
          (fun i _ => r1_nonneg N (l i)) (fun i _ => (r1_bound N hN (l i)).1)
    _ ≤ ∑ i : Fin 4, (Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) ^ 2 * (l i : ℝ) ^ 2 / 2 :=
        Finset.sum_le_sum fun i _ => (r1_bound N hN (l i)).2
    _ = (Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) ^ 2 * (∑ i : Fin 4, (l i : ℝ) ^ 2) / 2 := by
        rw [← Finset.sum_div, ← Finset.mul_sum]

private lemma sineWeight_eq_prod_a1 (N : ℕ) (j : GridIdx N) :
    sineWeight N j = ∏ i : Fin 4, a1 N ((j i).val + 1) := by
  unfold sineWeight
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold a1
  have hmem : 1 ≤ (((j i).val : ℤ) + 1) ∧ (((j i).val : ℤ) + 1) ≤ ((2 * N ^ 2 + 1 : ℕ) : ℤ) := by
    have := (j i).isLt; omega
  rw [if_pos hmem]; push_cast; rfl

private lemma sineWeight_nonneg (N : ℕ) (j : GridIdx N) : 0 ≤ sineWeight N j := by
  rw [sineWeight_eq_prod_a1]
  exact Finset.prod_nonneg fun i _ => a1_nonneg N _

private lemma sineWeight_sum_sq (N : ℕ) : ∑ j : GridIdx N, (sineWeight N j) ^ 2 = 1 := by
  have h1 : ∀ j : GridIdx N, (sineWeight N j) ^ 2 = ∏ i : Fin 4, (a1 N ((j i).val + 1)) ^ 2 := fun j => by
    rw [sineWeight_eq_prod_a1, Finset.prod_pow]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin 4) (k : Fin (2 * N ^ 2 + 1)) => (a1 N ((k.val : ℤ) + 1)) ^ 2)]
  refine Finset.prod_eq_one fun _ _ => a1_sum_sq N

/-! ## 2. Feasible Matrix Attainment and `costI κ ≤ costIN N κ` -/

private lemma matrixWeight_admissible (N : ℕ) (hN : 1 ≤ N)
    {M : Matrix (GridIdx N) (GridIdx N) ℝ} (hM : FeasibleMat N M) :
    Admissible (matrixWeight N M) := by
  let p : GridIdx N → E4 := fun j => (N : ℝ)⁻¹ • idxToVec N j
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsep : ∀ j k : GridIdx N, j ≠ k → ∃ i : Fin 4, (1 : ℝ) ≤ |(N : ℝ) * (p j i - p k i)| := by
    intro j k hjk
    have hex : ∃ i : Fin 4, j i ≠ k i := by
      by_contra hall; exact hjk (funext fun i => not_not.mp fun hi => hall ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have hcoord : (N : ℝ) * (p j i - p k i) = ((j i).val : ℝ) - ((k i).val : ℝ) := by
      simp only [p, PiLp.smul_apply, smul_eq_mul, idxToVec, WithLp.ofLp_toLp, idxToInt]
      field_simp [hN_pos.ne']; push_cast; ring
    rw [hcoord]
    have hne : ((j i).val : ℤ) ≠ ((k i).val : ℤ) := by exact_mod_cast (Fin.val_ne_of_ne hi)
    have hge1 : (1 : ℤ) ≤ |((j i).val : ℤ) - ((k i).val : ℤ)| := by
      have hnz : ((j i).val : ℤ) - ((k i).val : ℤ) ≠ 0 := sub_ne_zero.mpr hne
      exact Int.one_le_abs hnz
    exact_mod_cast hge1
  have hadm := (box_interp_admissible N hN p hsep (sineWeight N) (sineWeight_nonneg N)
    (sineWeight_sum_sq N) M hM.1 hM.2.1 hM.2.2).2.2
  have heq : (fun ξ : E4 => (1 + 3 * ∑ j : GridIdx N, ∑ k : GridIdx N,
      sineWeight N j * sineWeight N k * M j k * hatKernel ((N : ℝ) • (ξ - p j + p k))) / 4) =
      matrixWeight N M := by
    ext ξ
    unfold matrixWeight
    have harg : ∀ j k : GridIdx N,
        (N : ℝ) • (ξ - p j + p k) = (N : ℝ) • ξ - idxToVec N j + idxToVec N k := by
      intro j k
      simp only [p, smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hN_pos.ne', one_smul]
    simp_rw [harg]
    ring
  rwa [heq] at hadm

private lemma feasibleMat_nonempty (N : ℕ) :
    ∃ M : Matrix (GridIdx N) (GridIdx N) ℝ, FeasibleMat N M := by
  let M : Matrix (GridIdx N) (GridIdx N) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  refine ⟨M, ?_, fun _ => rfl, fun _ _ => by norm_num [M]⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext j k; rfl, fun v => ?_⟩
  simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, one_mul, star_trivial]
  have hsq : ∑ j : GridIdx N, v j * ∑ k : GridIdx N, v k = (∑ j : GridIdx N, v j) ^ 2 := by
    calc ∑ j : GridIdx N, v j * ∑ k : GridIdx N, v k
        = (∑ j : GridIdx N, v j) * (∑ k : GridIdx N, v k) := (Finset.sum_mul _ _ _).symm
      _ = (∑ j : GridIdx N, v j) ^ 2 := (sq _).symm
  rw [hsq]; exact sq_nonneg _

private lemma feasibleMat_compact (N : ℕ) :
    IsCompact {M : Matrix (GridIdx N) (GridIdx N) ℝ | FeasibleMat N M} := by
  have hclosed : IsClosed {M : Matrix (GridIdx N) (GridIdx N) ℝ | FeasibleMat N M} := by
    have h1 : IsClosed {M : Matrix (GridIdx N) (GridIdx N) ℝ | M.PosSemidef} := by
      have heq : {M : Matrix (GridIdx N) (GridIdx N) ℝ | M.PosSemidef} =
          (⋂ j : GridIdx N, ⋂ k : GridIdx N, {M | M j k = M k j}) ∩
          (⋂ v : GridIdx N → ℝ, {M | 0 ≤ ∑ j : GridIdx N, v j * ∑ k : GridIdx N, M j k * v k}) := by
        ext M
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
          Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, dotProduct, Matrix.mulVec,
          star_trivial]
        constructor
        · rintro ⟨hsym, hq⟩
          refine ⟨fun j k => ?_, hq⟩
          have h := congrFun (congrFun hsym k) j
          simpa [Matrix.conjTranspose_apply] using h
        · rintro ⟨hsym, hq⟩
          refine ⟨by ext j k; simpa [Matrix.conjTranspose_apply] using (hsym k j), hq⟩
      rw [heq]
      refine IsClosed.inter
        (isClosed_iInter fun j => isClosed_iInter fun k =>
          isClosed_eq ((continuous_apply k).comp (continuous_apply j))
            ((continuous_apply j).comp (continuous_apply k)))
        (isClosed_iInter fun v => isClosed_le continuous_const ?_)
      exact continuous_finset_sum_local _ _ fun j _ => continuous_const.mul
        (continuous_finset_sum_local _ _ fun k _ =>
          ((continuous_apply k).comp (continuous_apply j) :
            Continuous (fun M : Matrix (GridIdx N) (GridIdx N) ℝ => M j k)).mul continuous_const)
    have h2 : IsClosed {M : Matrix (GridIdx N) (GridIdx N) ℝ | ∀ j, M j j = 1} := by
      have : {M : Matrix (GridIdx N) (GridIdx N) ℝ | ∀ j, M j j = 1} =
          ⋂ j : GridIdx N, {M | M j j = 1} := by ext M; simp
      rw [this]
      exact isClosed_iInter fun j =>
        isClosed_eq ((continuous_apply j).comp (continuous_apply j)) continuous_const
    have h3 : IsClosed {M : Matrix (GridIdx N) (GridIdx N) ℝ | ∀ j k, -(1 / 3 : ℝ) ≤ M j k} := by
      have : {M : Matrix (GridIdx N) (GridIdx N) ℝ | ∀ j k, -(1 / 3 : ℝ) ≤ M j k} =
          ⋂ j : GridIdx N, ⋂ k : GridIdx N, {M | -(1 / 3 : ℝ) ≤ M j k} := by ext M; simp
      rw [this]
      exact isClosed_iInter fun j => isClosed_iInter fun k =>
        isClosed_le continuous_const ((continuous_apply k).comp (continuous_apply j))
    have hset : {M : Matrix (GridIdx N) (GridIdx N) ℝ | FeasibleMat N M} =
        ({M | M.PosSemidef} ∩ {M | ∀ j, M j j = 1}) ∩ {M | ∀ j k, -(1 / 3 : ℝ) ≤ M j k} := by
      ext M; simp only [FeasibleMat, Set.mem_setOf_eq, Set.mem_inter_iff]; tauto
    rw [hset]
    exact (h1.inter h2).inter h3
  let cube : Set (Matrix (GridIdx N) (GridIdx N) ℝ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
  have hcube_comp : IsCompact cube :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : {M : Matrix (GridIdx N) (GridIdx N) ℝ | FeasibleMat N M} ⊆ cube := by
    intro M hM j _ k _
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM.1).2
    have hsym : M k j = M j k := by
      have h := congrFun (congrFun hM.1.1 j) k
      simpa [Matrix.conjTranspose_apply] using h
    by_cases hjk : j = k
    · subst hjk; rw [hM.2.1]; constructor <;> norm_num
    · have hp := hpsd (fun t => (if t = j then 1 else 0) + (if t = k then 1 else 0))
      have hm := hpsd (fun t => (if t = j then 1 else 0) - (if t = k then 1 else 0))
      simp only [dotProduct, Matrix.mulVec, star_trivial, add_mul, sub_mul, mul_add, mul_sub,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hM.2.1, hsym] at hp hm
      exact ⟨by linarith, by linarith⟩
  exact hcube_comp.of_isClosed_subset hclosed hsub

private lemma hatKernel_continuous : Continuous hatKernel :=
  continuous_finset_prod_local _ _ fun i _ =>
    continuous_const.max (continuous_const.sub (continuous_abs.comp (PiLp.continuous_apply 2 _ i)))

private lemma hatKernel_le_one (x : E4) : hatKernel x ≤ 1 :=
  prod_le_one_local Finset.univ _ (fun _ _ => le_max_left _ _)
    (fun i _ => max_le zero_le_one (by linarith [abs_nonneg (x i)]))

private lemma integral_double_sum_affine {ι : Type*} (s : Finset ι) (κ : Measure E4) [IsFiniteMeasure κ]
    (c : ι → ι → ℝ) (f : ι → ι → E4 → ℝ) (hf : ∀ j ∈ s, ∀ k ∈ s, Integrable (f j k) κ) :
    (∫ ξ : E4, (1 / 4 : ℝ) + (3 / 4 : ℝ) * ∑ j ∈ s, ∑ k ∈ s, c j k * f j k ξ ∂κ) =
      (1 / 4 : ℝ) * κ.real Set.univ + (3 / 4 : ℝ) * ∑ j ∈ s, ∑ k ∈ s, c j k * ∫ ξ : E4, f j k ξ ∂κ := by
  have hterm : ∀ j ∈ s, ∀ k ∈ s, Integrable (fun ξ : E4 => c j k * f j k ξ) κ :=
    fun j hj k hk => (hf j hj k hk).const_mul _
  have hsum : Integrable (fun ξ : E4 => ∑ j ∈ s, ∑ k ∈ s, c j k * f j k ξ) κ :=
    integrable_finset_sum_local s _ fun j hj =>
      integrable_finset_sum_local s _ fun k hk => hterm j hj k hk
  rw [integral_add (integrable_const _) (hsum.const_mul _),
    integral_const, smul_eq_mul, mul_comm (κ.real Set.univ), integral_const_mul,
    integral_finset_sum_local s _ (fun j hj =>
      integrable_finset_sum_local s _ fun k hk => hterm j hj k hk)]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finset_sum_local s _ (fun k hk => hterm j hj k hk)]
  refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _

private lemma matrixObjective_eq_affine (N : ℕ) (κ : Measure E4) [IsFiniteMeasure κ]
    (M : Matrix (GridIdx N) (GridIdx N) ℝ) :
    matrixObjective N κ M =
      (1 / 4 : ℝ) * κ.real Set.univ + (3 / 4 : ℝ) *
        ∑ j : GridIdx N, ∑ k : GridIdx N,
          (sineWeight N j * sineWeight N k * M j k) *
            ∫ ξ : E4, hatKernel ((N : ℝ) • ξ - idxToVec N j + idxToVec N k) ∂κ := by
  unfold matrixObjective matrixWeight
  rw [integral_double_sum_affine _ κ (fun j k => sineWeight N j * sineWeight N k * M j k)
    (fun j k ξ => hatKernel ((N : ℝ) • ξ - idxToVec N j + idxToVec N k)) fun j _ k _ =>
      Integrable.of_bound
        (hatKernel_continuous.comp
          (((continuous_id.const_smul (N : ℝ)).sub continuous_const).add continuous_const)).aestronglyMeasurable
        1 (ae_of_all _ fun ξ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hatKernel_nonneg_local _)]
          exact hatKernel_le_one _)]

private lemma matrixObjective_continuous (N : ℕ) (κ : Measure E4) [IsFiniteMeasure κ] :
    Continuous (matrixObjective N κ) := by
  have heq : matrixObjective N κ = fun M =>
      (1 / 4 : ℝ) * κ.real Set.univ + (3 / 4 : ℝ) *
        ∑ j : GridIdx N, ∑ k : GridIdx N,
          (sineWeight N j * sineWeight N k * M j k) *
            ∫ ξ : E4, hatKernel ((N : ℝ) • ξ - idxToVec N j + idxToVec N k) ∂κ :=
    funext (matrixObjective_eq_affine N κ)
  rw [heq]
  exact continuous_const.add (continuous_const.mul
    (continuous_finset_sum_local Finset.univ _ fun j _ =>
      continuous_finset_sum_local Finset.univ _ fun k _ =>
        (continuous_const.mul ((continuous_apply k).comp (continuous_apply j) :
          Continuous (fun M : Matrix (GridIdx N) (GridIdx N) ℝ => M j k))).mul continuous_const))

private lemma exists_matrix_min (N : ℕ) (κ : Measure E4) [IsFiniteMeasure κ] :
    ∃ M : Matrix (GridIdx N) (GridIdx N) ℝ, FeasibleMat N M ∧ matrixObjective N κ M = costIN N κ := by
  obtain ⟨M₀, hM₀⟩ := feasibleMat_nonempty N
  obtain ⟨M, hM_mem, hM_min⟩ := (feasibleMat_compact N).exists_isMinOn ⟨M₀, hM₀⟩
    (matrixObjective_continuous N κ).continuousOn
  refine ⟨M, hM_mem, ?_⟩
  symm
  apply le_antisymm
  · exact csInf_le ⟨matrixObjective N κ M, by rintro _ ⟨M', hM', rfl⟩; exact hM_min hM'⟩ ⟨M, hM_mem, rfl⟩
  · exact le_csInf ⟨matrixObjective N κ M, M, hM_mem, rfl⟩ (by rintro _ ⟨M', hM', rfl⟩; exact hM_min hM')

private lemma costI_le_costIN (N : ℕ) (hN : 1 ≤ N) (κ : Measure E4) [IsFiniteMeasure κ] :
    costI κ ≤ costIN N κ := by
  obtain ⟨M, hM, hEq⟩ := exists_matrix_min N κ
  rw [← hEq, matrixObjective]
  exact costI_le_of_admissible κ (matrixWeight_admissible N hN hM)

/-! ## 3. Multilinear Interpolation Error `(1)` and Limit `costIN N κ → costI κ` -/

private lemma cos_taylor_bound (a h : ℝ) :
    |Real.cos (a + h) - Real.cos a + h * Real.sin a| ≤ h ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => Real.cos (a + t) - Real.cos a + t * Real.sin a
  have hderiv : ∀ t : ℝ, HasDerivAt f (-Real.sin (a + t) + Real.sin a) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => a + s) 1 t :=
      (hasDerivAt_id' t).const_add a
    have hcos : HasDerivAt (fun s : ℝ => Real.cos (a + s)) (-Real.sin (a + t) * 1) t :=
      (Real.hasDerivAt_cos (a + t)).comp t h1
    have hlin : HasDerivAt (fun s : ℝ => s * Real.sin a) (1 * Real.sin a) t :=
      (hasDerivAt_id' t).mul_const (Real.sin a)
    convert (hcos.sub (hasDerivAt_const t (Real.cos a))).add hlin using 1; ring
  have hcont : Continuous (fun t : ℝ => -Real.sin (a + t) + Real.sin a) :=
    (Real.continuous_sin.comp (continuous_const.add continuous_id)).neg.add continuous_const
  have hftc : f h - f 0 = ∫ t in (0 : ℝ)..h, (-Real.sin (a + t) + Real.sin a) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont.intervalIntegrable 0 h)).symm
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero] at hftc
  change |f h| ≤ h ^ 2 / 2
  rw [hftc]
  have hbound : ∀ t : ℝ, |-Real.sin (a + t) + Real.sin a| ≤ |t| := by
    intro t
    have h1 : |-Real.sin (a + t) + Real.sin a| = |Real.sin (a + t) - Real.sin a| := by
      rw [← abs_neg]; ring_nf
    rw [h1]
    have hlip := Real.abs_sin_sub_sin_le (a + t) a
    simpa using hlip
  by_cases hh : 0 ≤ h
  · calc |∫ t in (0 : ℝ)..h, (-Real.sin (a + t) + Real.sin a)|
        ≤ ∫ t in (0 : ℝ)..h, |-Real.sin (a + t) + Real.sin a| :=
          intervalIntegral.abs_integral_le_integral_abs hh
      _ ≤ ∫ t in (0 : ℝ)..h, t := by
          refine intervalIntegral.integral_mono_on hh (hcont.abs.intervalIntegrable 0 h)
            (continuous_id.intervalIntegrable 0 h) fun t ht => ?_
          simpa [abs_of_nonneg ht.1] using hbound t
      _ = h ^ 2 / 2 := by
          have hF : ∀ t ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := fun t _ => by
            convert (hasDerivAt_pow 2 t).div_const 2 using 1; norm_num
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (continuous_id.intervalIntegrable 0 h)]
          ring
  · have hneg : h ≤ 0 := le_of_not_ge hh
    rw [intervalIntegral.integral_symm, abs_neg]
    calc |∫ t in h..(0 : ℝ), (-Real.sin (a + t) + Real.sin a)|
        ≤ ∫ t in h..(0 : ℝ), |-Real.sin (a + t) + Real.sin a| :=
          intervalIntegral.abs_integral_le_integral_abs hneg
      _ ≤ ∫ t in h..(0 : ℝ), (-t) := by
          refine intervalIntegral.integral_mono_on hneg (hcont.abs.intervalIntegrable h 0)
            (continuous_neg.intervalIntegrable h 0) fun t ht => ?_
          simpa [abs_of_nonpos ht.2] using hbound t
      _ = h ^ 2 / 2 := by
          have hF : ∀ t ∈ Set.uIcc h (0 : ℝ), HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t := fun t _ => by
            convert ((hasDerivAt_pow 2 t).div_const 2).neg using 1; norm_num
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (continuous_neg.intervalIntegrable h 0)]
          ring

private def intVec (l : Fin 4 → ℤ) : E4 :=
  WithLp.toLp 2 (fun i => (l i : ℝ))

private def gramMat (N : ℕ) (lam : Measure E4) : Matrix (GridIdx N) (GridIdx N) ℝ :=
  fun j k => fourierCos lam ((N : ℝ)⁻¹ • (idxToVec N j - idxToVec N k))

private lemma gramMat_feasible (N : ℕ) {lam : Measure E4} (hep : IsEvenProb lam)
    (hadm : Admissible (weightOf lam)) : FeasibleMat N (gramMat N lam) := by
  have := hep.1
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext j k
      simp only [Matrix.conjTranspose_apply, star_trivial, gramMat, fourierCos]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      have hneg : (N : ℝ)⁻¹ • (idxToVec N k - idxToVec N j) = -((N : ℝ)⁻¹ • (idxToVec N j - idxToVec N k)) := by
        rw [← smul_neg, neg_sub]
      rw [hneg, inner_neg_left, mul_neg, Real.cos_neg]
    · simp only [dotProduct, Matrix.mulVec, star_trivial, gramMat, fourierCos]
      have hterm_int : ∀ j k : GridIdx N, Integrable (fun x : E4 =>
          v j * (Real.cos (2 * Real.pi * ⟪(N : ℝ)⁻¹ • (idxToVec N j - idxToVec N k), x⟫_ℝ) * v k)) lam := by
        intro j k
        exact Integrable.of_bound
          (continuous_const.mul ((Real.continuous_cos.comp
            (continuous_const.mul (continuous_const.inner continuous_id))).mul continuous_const)).aestronglyMeasurable
          (|v j| * |v k|) (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            calc |v j| * (|Real.cos _| * |v k|) ≤ |v j| * (1 * |v k|) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)) (abs_nonneg _)
              _ = |v j| * |v k| := by ring)
      have hsum_eq :
          (∑ j : GridIdx N, v j * ∑ k : GridIdx N,
            (∫ x : E4, Real.cos (2 * Real.pi * ⟪(N : ℝ)⁻¹ • (idxToVec N j - idxToVec N k), x⟫_ℝ) ∂lam) * v k) =
          ∫ x : E4, (∑ j : GridIdx N, v j * Real.cos (2 * Real.pi * ⟪(N : ℝ)⁻¹ • idxToVec N j, x⟫_ℝ)) ^ 2 +
            (∑ j : GridIdx N, v j * Real.sin (2 * Real.pi * ⟪(N : ℝ)⁻¹ • idxToVec N j, x⟫_ℝ)) ^ 2 ∂lam := by
        have h1 : ∀ j : GridIdx N,
            v j * ∑ k : GridIdx N,
              (∫ x : E4, Real.cos (2 * Real.pi * ⟪(N : ℝ)⁻¹ • (idxToVec N j - idxToVec N k), x⟫_ℝ) ∂lam) * v k =
            ∫ x : E4, ∑ k : GridIdx N,
              v j * (Real.cos (2 * Real.pi * ⟪(N : ℝ)⁻¹ • (idxToVec N j - idxToVec N k), x⟫_ℝ) * v k) ∂lam := by
          intro j
          rw [Finset.mul_sum, integral_finset_sum_local Finset.univ _ (fun k _ => hterm_int j k)]
          refine Finset.sum_congr rfl fun k _ => by rw [← integral_mul_const, ← integral_const_mul]
        simp_rw [h1]
        rw [← integral_finset_sum_local Finset.univ _ (fun j _ =>
          integrable_finset_sum_local Finset.univ _ fun k _ => hterm_int j k)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        have hcos_sub : ∀ j k : GridIdx N,
            Real.cos (2 * Real.pi * ⟪(N : ℝ)⁻¹ • (idxToVec N j - idxToVec N k), x⟫_ℝ) =
            Real.cos (2 * Real.pi * ⟪(N : ℝ)⁻¹ • idxToVec N j, x⟫_ℝ) *
              Real.cos (2 * Real.pi * ⟪(N : ℝ)⁻¹ • idxToVec N k, x⟫_ℝ) +
            Real.sin (2 * Real.pi * ⟪(N : ℝ)⁻¹ • idxToVec N j, x⟫_ℝ) *
              Real.sin (2 * Real.pi * ⟪(N : ℝ)⁻¹ • idxToVec N k, x⟫_ℝ) := by
          intro j k
          rw [smul_sub, inner_sub_left, mul_sub, Real.cos_sub]
        simp_rw [hcos_sub, add_mul, mul_add, Finset.sum_add_distrib]
        have hsq1 : (∑ j : GridIdx N, v j * Real.cos (2 * Real.pi * ⟪(N : ℝ)⁻¹ • idxToVec N j, x⟫_ℝ)) ^ 2 =
            ∑ j : GridIdx N, ∑ k : GridIdx N,
              v j * (Real.cos (2 * Real.pi * ⟪(N : ℝ)⁻¹ • idxToVec N j, x⟫_ℝ) *
                Real.cos (2 * Real.pi * ⟪(N : ℝ)⁻¹ • idxToVec N k, x⟫_ℝ) * v k) := by
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        have hsq2 : (∑ j : GridIdx N, v j * Real.sin (2 * Real.pi * ⟪(N : ℝ)⁻¹ • idxToVec N j, x⟫_ℝ)) ^ 2 =
            ∑ j : GridIdx N, ∑ k : GridIdx N,
              v j * (Real.sin (2 * Real.pi * ⟪(N : ℝ)⁻¹ • idxToVec N j, x⟫_ℝ) *
                Real.sin (2 * Real.pi * ⟪(N : ℝ)⁻¹ • idxToVec N k, x⟫_ℝ) * v k) := by
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        rw [hsq1, hsq2]
      rw [hsum_eq]
      exact integral_nonneg fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro j
    simp [gramMat, fourierCos]
  · intro j k
    have hnn := hadm.1 ((N : ℝ)⁻¹ • (idxToVec N j - idxToVec N k))
    rw [weightOf] at hnn
    change -(1 / 3 : ℝ) ≤ fourierCos lam ((N : ℝ)⁻¹ • (idxToVec N j - idxToVec N k))
    linarith

private lemma matrixWeight_gram_eq_r4 (N : ℕ) (lam : Measure E4) (ξ : E4) :
    let Lbox : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(2 * (N : ℤ) ^ 2)) (2 * (N : ℤ) ^ 2)
    matrixWeight N (gramMat N lam) ξ =
      1 / 4 + (3 / 4 : ℝ) * ∑ l ∈ Lbox,
        r4 N l * fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) := by
  dsimp only
  unfold matrixWeight
  congr 2
  set Lbox : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(2 * (N : ℤ) ^ 2)) (2 * (N : ℤ) ^ 2)
  let diffMap : GridIdx N × GridIdx N → (Fin 4 → ℤ) :=
    fun p i => idxToInt N (p.1 i) - idxToInt N (p.2 i)
  have hQcast : ((2 * N ^ 2 + 1 : ℕ) : ℤ) = 2 * (N : ℤ) ^ 2 + 1 := by push_cast; ring
  have hdiff_mem : ∀ p : GridIdx N × GridIdx N, diffMap p ∈ Lbox := by
    intro p
    rw [Fintype.mem_piFinset]
    intro i
    simp only [diffMap, idxToInt, Finset.mem_Icc]
    have hj : ((p.1 i).val : ℤ) < 2 * (N : ℤ) ^ 2 + 1 := by
      rw [← hQcast]; exact_mod_cast (p.1 i).isLt
    have hk : ((p.2 i).val : ℤ) < 2 * (N : ℤ) ^ 2 + 1 := by
      rw [← hQcast]; exact_mod_cast (p.2 i).isLt
    omega
  have hvec_sub : ∀ j k : GridIdx N,
      idxToVec N j - idxToVec N k = intVec (diffMap (j, k)) := by
    intro j k; ext i; simp [idxToVec, intVec, diffMap]
  have hfiber : ∀ l ∈ Lbox,
      (∑ p ∈ (Finset.univ : Finset (GridIdx N × GridIdx N)).filter (fun p => diffMap p = l),
        sineWeight N p.1 * sineWeight N p.2) = r4 N l := by
    intro l _
    let S1 : Fin 4 → Finset (Fin (2 * N ^ 2 + 1) × Fin (2 * N ^ 2 + 1)) :=
      fun i => Finset.univ.filter (fun p => idxToInt N p.1 - idxToInt N p.2 = l i)
    have h1d : ∀ i : Fin 4,
        (∑ p ∈ S1 i, a1 N (p.1.val + 1) * a1 N (p.2.val + 1)) = r1 N (l i) := by
      intro i
      unfold r1
      refine Finset.sum_bij_ne_zero (fun p _ _ => p.2) ?_ ?_ ?_ ?_
      · intro _ _ _; exact Finset.mem_univ _
      · intro p hp _ q hq _ h2
        rw [Finset.mem_filter] at hp hq
        have hp1 : (p.1.val : ℤ) - (p.2.val : ℤ) = l i := by simpa [idxToInt] using hp.2
        have hq1 : (q.1.val : ℤ) - (q.2.val : ℤ) = l i := by simpa [idxToInt] using hq.2
        exact Prod.ext (Fin.ext (by omega)) h2
      · intro k _ hne
        have ha : a1 N ((k.val : ℤ) + 1 + l i) ≠ 0 := fun h => hne (by rw [h, mul_zero])
        have hrange : 1 ≤ (k.val : ℤ) + 1 + l i ∧ (k.val : ℤ) + 1 + l i ≤ ((2 * N ^ 2 + 1 : ℕ) : ℤ) := by
          by_contra hc; exact ha (by unfold a1; rw [if_neg hc])
        let j : Fin (2 * N ^ 2 + 1) := ⟨((k.val : ℤ) + l i).toNat, by omega⟩
        have hj_val : (j.val : ℤ) = (k.val : ℤ) + l i := by simp only [j]; omega
        refine ⟨(j, k), ?_, ?_, rfl⟩
        · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simp only [idxToInt]; omega⟩
        · intro h0; apply hne
          rw [hj_val, show (k.val : ℤ) + l i + 1 = (k.val : ℤ) + 1 + l i by ring, mul_comm] at h0
          exact h0
      · intro p hp _
        rw [Finset.mem_filter] at hp
        have hp1 : (p.1.val : ℤ) - (p.2.val : ℤ) = l i := by simpa [idxToInt] using hp.2
        have heq : (p.1.val : ℤ) + 1 = (p.2.val : ℤ) + 1 + l i := by omega
        rw [heq, mul_comm]
    unfold r4
    simp_rw [← h1d]
    rw [prod_sum_fin4]
    symm
    refine Finset.sum_bij (fun f _ => (fun i => (f i).1, fun i => (f i).2)) ?_ ?_ ?_ ?_
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, funext fun i => (Finset.mem_filter.mp (hf i)).2⟩
    · intro f₁ _ f₂ _ h
      funext i
      exact Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i)
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨fun i => (p.1 i, p.2 i), ?_, rfl⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, congrFun hp.2 i⟩
    · intro f _
      rw [sineWeight_eq_prod_a1, sineWeight_eq_prod_a1, ← Finset.prod_mul_distrib]
  have hprod_eq : (∑ j : GridIdx N, ∑ k : GridIdx N,
      sineWeight N j * sineWeight N k * gramMat N lam j k *
        hatKernel ((N : ℝ) • ξ - idxToVec N j + idxToVec N k)) =
      ∑ p : GridIdx N × GridIdx N,
        sineWeight N p.1 * sineWeight N p.2 * gramMat N lam p.1 p.2 *
          hatKernel ((N : ℝ) • ξ - idxToVec N p.1 + idxToVec N p.2) :=
    (Fintype.sum_prod_type (fun p : GridIdx N × GridIdx N =>
      sineWeight N p.1 * sineWeight N p.2 * gramMat N lam p.1 p.2 *
        hatKernel ((N : ℝ) • ξ - idxToVec N p.1 + idxToVec N p.2))).symm
  rw [hprod_eq]
  have hmap : ∀ p ∈ (Finset.univ : Finset (GridIdx N × GridIdx N)), diffMap p ∈ Lbox :=
    fun p _ => hdiff_mem p
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hcongr : ∀ p ∈ Finset.univ.filter (fun p => diffMap p = l),
      sineWeight N p.1 * sineWeight N p.2 * gramMat N lam p.1 p.2 *
        hatKernel ((N : ℝ) • ξ - idxToVec N p.1 + idxToVec N p.2) =
      (sineWeight N p.1 * sineWeight N p.2) *
        (fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hsub : idxToVec N p.1 - idxToVec N p.2 = intVec l := by
      rw [hvec_sub, hp.2]
    have harg : (N : ℝ) • ξ - idxToVec N p.1 + idxToVec N p.2 = (N : ℝ) • ξ - intVec l := by
      rw [← hsub]; abel
    rw [gramMat, hsub, harg]; ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hfiber l hl, mul_assoc]

/-! ### Corner Partition of Unity and Multilinear Interpolation -/

private def corners (N : ℕ) (ξ : E4) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun i : Fin 4 => ({⌊(N : ℝ) * ξ i⌋, ⌊(N : ℝ) * ξ i⌋ + 1} : Finset ℤ)

private lemma hatKernel_eq_zero_of_not_mem_corners (N : ℕ) (ξ : E4) {l : Fin 4 → ℤ}
    (hl : l ∉ corners N ξ) : hatKernel ((N : ℝ) • ξ - intVec l) = 0 := by
  rw [corners, Fintype.mem_piFinset] at hl
  push_neg at hl
  obtain ⟨i, hi⟩ := hl
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  rw [hatKernel]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have hcoord : ((N : ℝ) • ξ - intVec l) i = (N : ℝ) * ξ i - (l i : ℝ) := by
    simp [intVec]
  rw [hcoord, max_eq_left_iff]
  have hfl1 : (⌊(N : ℝ) * ξ i⌋ : ℝ) ≤ (N : ℝ) * ξ i := Int.floor_le _
  have hfl2 : (N : ℝ) * ξ i < (⌊(N : ℝ) * ξ i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hge1 : 1 ≤ |(N : ℝ) * ξ i - (l i : ℝ)| := by
    by_cases hlt : l i < ⌊(N : ℝ) * ξ i⌋
    · have hle : (l i : ℝ) + 1 ≤ (⌊(N : ℝ) * ξ i⌋ : ℝ) := by exact_mod_cast (show l i + 1 ≤ ⌊(N : ℝ) * ξ i⌋ by omega)
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hge : ⌊(N : ℝ) * ξ i⌋ + 2 ≤ l i := by omega
      have hge' : (⌊(N : ℝ) * ξ i⌋ : ℝ) + 2 ≤ (l i : ℝ) := by exact_mod_cast hge
      rw [abs_of_nonpos (by linarith)]; linarith
  linarith

private lemma corners_subset_Lbox {N : ℕ} (hN : 2 ≤ N) {ξ : E4} (hξ : ‖ξ‖ ≤ √2) :
    corners N ξ ⊆ Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(2 * (N : ℤ) ^ 2)) (2 * (N : ℤ) ^ 2) := by
  intro l hl
  rw [corners, Fintype.mem_piFinset] at hl
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hi_abs : |ξ i| ≤ √2 := by
    have h1 : |ξ i| ≤ ‖ξ‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le ξ i
    exact h1.trans hξ
  have h4 : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt2 : √2 < 2 := by
    have : √2 < √4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hbound : |(N : ℝ) * ξ i| < 2 * (N : ℝ) ^ 2 - 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have : (N : ℝ) * |ξ i| ≤ (N : ℝ) * √2 := mul_le_mul_of_nonneg_left hi_abs (by positivity)
    nlinarith
  have hfl_ge : -(2 * (N : ℤ) ^ 2) ≤ ⌊(N : ℝ) * ξ i⌋ := by
    rw [Int.le_floor]
    have := (abs_lt.mp hbound).1
    push_cast; linarith
  have hfl_le : ⌊(N : ℝ) * ξ i⌋ + 1 ≤ 2 * (N : ℤ) ^ 2 := by
    have hlt : (⌊(N : ℝ) * ξ i⌋ : ℝ) < 2 * (N : ℝ) ^ 2 - 1 :=
      (Int.floor_le _).trans_lt (abs_lt.mp hbound).2
    have hltz : ⌊(N : ℝ) * ξ i⌋ < 2 * (N : ℤ) ^ 2 - 1 := by exact_mod_cast hlt
    omega
  have hli := hl i
  simp only [Finset.mem_insert, Finset.mem_singleton] at hli
  rcases hli with h | h <;> omega

private lemma corners_norm_sq_le {N : ℕ} (hN : 2 ≤ N) {ξ : E4} (hξ : ‖ξ‖ ≤ √2)
    {l : Fin 4 → ℤ} (hl : l ∈ corners N ξ) :
    ∑ i : Fin 4, (l i : ℝ) ^ 2 ≤ 6 * (N : ℝ) ^ 2 := by
  rw [corners, Fintype.mem_piFinset] at hl
  have hcoord : ∀ i : Fin 4, |(l i : ℝ) - (N : ℝ) * ξ i| ≤ 1 := by
    intro i
    have hfl1 : (⌊(N : ℝ) * ξ i⌋ : ℝ) ≤ (N : ℝ) * ξ i := Int.floor_le _
    have hfl2 : (N : ℝ) * ξ i < (⌊(N : ℝ) * ξ i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hli := hl i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hli
    rw [abs_le]
    rcases hli with h | h
    · rw [h]; constructor <;> linarith
    · rw [h]; push_cast; constructor <;> linarith
  have hterm : ∀ i : Fin 4, (l i : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 * (ξ i) ^ 2 + 2 := by
    intro i
    have hc := abs_le.mp (hcoord i)
    have hdiff_sq : ((l i : ℝ) - (N : ℝ) * ξ i) ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
    nlinarith [sq_nonneg ((l i : ℝ) - 2 * (N : ℝ) * ξ i)]
  have hsum : ∑ i : Fin 4, (l i : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 * ‖ξ‖ ^ 2 + 8 := by
    calc ∑ i : Fin 4, (l i : ℝ) ^ 2
        ≤ ∑ i : Fin 4, (2 * (N : ℝ) ^ 2 * (ξ i) ^ 2 + 2) := Finset.sum_le_sum fun i _ => hterm i
      _ = 2 * (N : ℝ) ^ 2 * (∑ i : Fin 4, (ξ i) ^ 2) + 8 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
      _ = 2 * (N : ℝ) ^ 2 * ‖ξ‖ ^ 2 + 8 := by rw [norm_sq_E4]
  have hξ2 : ‖ξ‖ ^ 2 ≤ 2 := by
    have : ‖ξ‖ ^ 2 ≤ (√2) ^ 2 := by nlinarith [norm_nonneg ξ, Real.sqrt_nonneg 2]
    rwa [Real.sq_sqrt (by norm_num)] at this
  have hN2 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  nlinarith

private lemma corners_moments {N : ℕ} (hN : 1 ≤ N) (ξ : E4) :
    (∑ l ∈ corners N ξ, hatKernel ((N : ℝ) • ξ - intVec l) = 1) ∧
    (∀ k : Fin 4, ∑ l ∈ corners N ξ, hatKernel ((N : ℝ) • ξ - intVec l) *
        ((N : ℝ)⁻¹ * (l k : ℝ) - ξ k) = 0) ∧
    (∑ l ∈ corners N ξ, hatKernel ((N : ℝ) • ξ - intVec l) *
        ‖(N : ℝ)⁻¹ • intVec l - ξ‖ ^ 2 ≤ 1 / (N : ℝ) ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let p : Fin 4 → ℝ := fun i => Int.fract ((N : ℝ) * ξ i)
  let S : Fin 4 → Finset ℤ := fun i => {⌊(N : ℝ) * ξ i⌋, ⌊(N : ℝ) * ξ i⌋ + 1}
  let w : Fin 4 → ℤ → ℝ := fun i m => max 0 (1 - |(N : ℝ) * ξ i - (m : ℝ)|)
  have hw0 : ∀ i : Fin 4, w i ⌊(N : ℝ) * ξ i⌋ = 1 - p i := by
    intro i
    simp only [w, p, Int.fract]
    have h0 : 0 ≤ (N : ℝ) * ξ i - (⌊(N : ℝ) * ξ i⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le _)
    have h1 : (N : ℝ) * ξ i - (⌊(N : ℝ) * ξ i⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
    rw [abs_of_nonneg h0, max_eq_right (by linarith)]
  have hw1 : ∀ i : Fin 4, w i (⌊(N : ℝ) * ξ i⌋ + 1) = p i := by
    intro i
    simp only [w, p, Int.fract]
    have h0 : 0 ≤ (N : ℝ) * ξ i - (⌊(N : ℝ) * ξ i⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le _)
    have h1 : (N : ℝ) * ξ i - (⌊(N : ℝ) * ξ i⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
    have hsub : (N : ℝ) * ξ i - ((⌊(N : ℝ) * ξ i⌋ + 1 : ℤ) : ℝ) =
        ((N : ℝ) * ξ i - (⌊(N : ℝ) * ξ i⌋ : ℝ)) - 1 := by push_cast; ring
    rw [hsub, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  have hne : ∀ i : Fin 4, ⌊(N : ℝ) * ξ i⌋ ≠ ⌊(N : ℝ) * ξ i⌋ + 1 := fun i => by omega
  have hsum_w : ∀ i : Fin 4, ∑ m ∈ S i, w i m = 1 := by
    intro i
    simp only [S, Finset.sum_pair (hne i), hw0 i, hw1 i]; ring
  have hmean_w : ∀ i : Fin 4, ∑ m ∈ S i, w i m * ((N : ℝ)⁻¹ * (m : ℝ) - ξ i) = 0 := by
    intro i
    simp only [S, Finset.sum_pair (hne i), hw0 i, hw1 i]
    have hp : (⌊(N : ℝ) * ξ i⌋ : ℝ) = (N : ℝ) * ξ i - p i := by simp only [p, Int.fract]; ring
    push_cast
    rw [hp]
    field_simp [hN_pos.ne']
    ring
  have hvar_w : ∀ i : Fin 4, ∑ m ∈ S i, w i m * ((N : ℝ)⁻¹ * (m : ℝ) - ξ i) ^ 2 ≤ 1 / (4 * (N : ℝ) ^ 2) := by
    intro i
    simp only [S, Finset.sum_pair (hne i), hw0 i, hw1 i]
    have hp : (⌊(N : ℝ) * ξ i⌋ : ℝ) = (N : ℝ) * ξ i - p i := by simp only [p, Int.fract]; ring
    have heq : (1 - p i) * ((N : ℝ)⁻¹ * (⌊(N : ℝ) * ξ i⌋ : ℝ) - ξ i) ^ 2 +
        p i * ((N : ℝ)⁻¹ * (((⌊(N : ℝ) * ξ i⌋ + 1 : ℤ) : ℝ)) - ξ i) ^ 2 =
        p i * (1 - p i) / (N : ℝ) ^ 2 := by
      push_cast; rw [hp]; field_simp [hN_pos.ne']; ring
    rw [heq]
    have h4 : p i * (1 - p i) ≤ 1 / 4 := by nlinarith [sq_nonneg (p i - 1 / 2)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hN_pos]
  have hhat_eq : ∀ l : Fin 4 → ℤ, hatKernel ((N : ℝ) • ξ - intVec l) = ∏ i : Fin 4, w i (l i) := by
    intro l; unfold hatKernel w; refine Finset.prod_congr rfl fun i _ => by simp [intVec]
  have h1 : ∑ l ∈ corners N ξ, hatKernel ((N : ℝ) • ξ - intVec l) = 1 := by
    simp_rw [hhat_eq]
    rw [corners, ← prod_sum_fin4]
    simp [S, hsum_w]
  have h2 : ∀ k : Fin 4, ∑ l ∈ corners N ξ, hatKernel ((N : ℝ) • ξ - intVec l) *
      ((N : ℝ)⁻¹ * (l k : ℝ) - ξ k) = 0 := by
    intro k
    have hrew : ∀ l : Fin 4 → ℤ,
        hatKernel ((N : ℝ) • ξ - intVec l) * ((N : ℝ)⁻¹ * (l k : ℝ) - ξ k) =
        ∏ i : Fin 4, (if i = k then w i (l i) * ((N : ℝ)⁻¹ * (l i : ℝ) - ξ i) else w i (l i)) := by
      intro l
      rw [hhat_eq l, ← Finset.mul_prod_erase Finset.univ (fun i => w i (l i)) (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ
          (fun i => if i = k then w i (l i) * ((N : ℝ)⁻¹ * (l i : ℝ) - ξ i) else w i (l i))
          (Finset.mem_univ k)]
      have hc : ∏ i ∈ Finset.univ.erase k,
          (if i = k then w i (l i) * ((N : ℝ)⁻¹ * (l i : ℝ) - ξ i) else w i (l i)) =
          ∏ i ∈ Finset.univ.erase k, w i (l i) :=
        Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [hc, if_pos rfl]; ring
    simp_rw [hrew]
    rw [corners, ← prod_sum_fin4 S (fun i m => if i = k then w i m * ((N : ℝ)⁻¹ * (m : ℝ) - ξ i) else w i m)]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp [S, hmean_w k]
  have h3 : ∑ l ∈ corners N ξ, hatKernel ((N : ℝ) • ξ - intVec l) *
      ‖(N : ℝ)⁻¹ • intVec l - ξ‖ ^ 2 ≤ 1 / (N : ℝ) ^ 2 := by
    have hnorm : ∀ l : Fin 4 → ℤ,
        ‖(N : ℝ)⁻¹ • intVec l - ξ‖ ^ 2 = ∑ k : Fin 4, ((N : ℝ)⁻¹ * (l k : ℝ) - ξ k) ^ 2 := by
      intro l; rw [norm_sq_E4]; refine Finset.sum_congr rfl fun k _ => by simp [intVec]
    simp_rw [hnorm, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord_var : ∀ k : Fin 4,
        ∑ l ∈ corners N ξ, hatKernel ((N : ℝ) • ξ - intVec l) * ((N : ℝ)⁻¹ * (l k : ℝ) - ξ k) ^ 2 ≤
          1 / (4 * (N : ℝ) ^ 2) := by
      intro k
      have hrew : ∀ l : Fin 4 → ℤ,
          hatKernel ((N : ℝ) • ξ - intVec l) * ((N : ℝ)⁻¹ * (l k : ℝ) - ξ k) ^ 2 =
          ∏ i : Fin 4, (if i = k then w i (l i) * ((N : ℝ)⁻¹ * (l i : ℝ) - ξ i) ^ 2 else w i (l i)) := by
        intro l
        rw [hhat_eq l, ← Finset.mul_prod_erase Finset.univ (fun i => w i (l i)) (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ
            (fun i => if i = k then w i (l i) * ((N : ℝ)⁻¹ * (l i : ℝ) - ξ i) ^ 2 else w i (l i))
            (Finset.mem_univ k)]
        have hc : ∏ i ∈ Finset.univ.erase k,
            (if i = k then w i (l i) * ((N : ℝ)⁻¹ * (l i : ℝ) - ξ i) ^ 2 else w i (l i)) =
            ∏ i ∈ Finset.univ.erase k, w i (l i) :=
          Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
        rw [hc, if_pos rfl]; ring
      simp_rw [hrew]
      rw [corners, ← prod_sum_fin4 S (fun i m => if i = k then w i m * ((N : ℝ)⁻¹ * (m : ℝ) - ξ i) ^ 2 else w i m),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hrest : ∏ i ∈ Finset.univ.erase k,
          ∑ m ∈ S i, (if i = k then w i m * ((N : ℝ)⁻¹ * (m : ℝ) - ξ i) ^ 2 else w i m) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        simp [Finset.ne_of_mem_erase hi, hsum_w i]
      rw [hrest, mul_one]
      have heq_s : ∑ m ∈ S k, (if k = k then w k m * ((N : ℝ)⁻¹ * (m : ℝ) - ξ k) ^ 2 else w k m) =
          ∑ m ∈ S k, w k m * ((N : ℝ)⁻¹ * (m : ℝ) - ξ k) ^ 2 :=
        Finset.sum_congr rfl fun m _ => by simp
      rw [heq_s]
      exact hvar_w k
    calc ∑ k : Fin 4, ∑ l ∈ corners N ξ,
            hatKernel ((N : ℝ) • ξ - intVec l) * ((N : ℝ)⁻¹ * (l k : ℝ) - ξ k) ^ 2
        ≤ ∑ _k : Fin 4, (1 / (4 * (N : ℝ) ^ 2)) := Finset.sum_le_sum fun k _ => hcoord_var k
      _ = 1 / (N : ℝ) ^ 2 := by simp; ring
  exact ⟨h1, h2, h3⟩

private lemma matrixWeight_gram_le_of_second_moment {N : ℕ} (hN : 2 ≤ N)
    {lam : Measure E4} (hep : IsEvenProb lam) (hsq : Integrable (fun x : E4 => ‖x‖ ^ 2) lam)
    {ξ : E4} (hξ : ‖ξ‖ ≤ √2) :
    matrixWeight N (gramMat N lam) ξ ≤
      weightOf lam ξ + (3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) *
        (1 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂lam) := by
  have := hep.1
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [matrixWeight_gram_eq_r4]
  set Lbox : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(2 * (N : ℤ) ^ 2)) (2 * (N : ℤ) ^ 2)
  have hsub_sum :
      ∑ l ∈ Lbox, r4 N l * fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) =
      ∑ l ∈ corners N ξ, r4 N l * fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) := by
    symm
    refine Finset.sum_subset (corners_subset_Lbox hN hξ) fun l _ hnot => ?_
    rw [hatKernel_eq_zero_of_not_mem_corners N ξ hnot, mul_zero]
  rw [hsub_sum]
  obtain ⟨hsum1, hmean0, hvar⟩ := corners_moments hN1 ξ
  -- Bound 1: replacing `r4 N l` by `1` costs at most `π² / N²`
  have herr1 :
      ∑ l ∈ corners N ξ, r4 N l * fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) -
      ∑ l ∈ corners N ξ, fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) ≤
        Real.pi ^ 2 / (N : ℝ) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ l ∈ corners N ξ, (r4 N l * fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) -
            fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l))
        ≤ ∑ l ∈ corners N ξ, (Real.pi ^ 2 / (N : ℝ) ^ 2) * hatKernel ((N : ℝ) • ξ - intVec l) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hr := r4_bound N hN1 l
          have hnorm := corners_norm_sq_le hN hξ hl
          have h1mr : 1 - r4 N l ≤ Real.pi ^ 2 / (N : ℝ) ^ 2 := by
            have hM : (2 * (N : ℝ) ^ 2 : ℝ) ≤ ((2 * N ^ 2 + 2 : ℕ) : ℝ) := by push_cast; linarith
            have hdiv : (Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) ^ 2 ≤ (Real.pi / (2 * (N : ℝ) ^ 2)) ^ 2 := by
              have h1 : Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ) ≤ Real.pi / (2 * (N : ℝ) ^ 2) :=
                div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hM
              have h0 : 0 ≤ Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ) := by positivity
              nlinarith
            have hstep : (Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) ^ 2 * (∑ i : Fin 4, (l i : ℝ) ^ 2) / 2 ≤
                (Real.pi / (2 * (N : ℝ) ^ 2)) ^ 2 * (6 * (N : ℝ) ^ 2) / 2 := by
              have : 0 ≤ ∑ i : Fin 4, (l i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
              nlinarith [sq_nonneg (Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ))]
            have hsimp : (Real.pi / (2 * (N : ℝ) ^ 2)) ^ 2 * (6 * (N : ℝ) ^ 2) / 2 =
                (3 / 4 : ℝ) * (Real.pi ^ 2 / (N : ℝ) ^ 2) := by
              field_simp [hN_pos.ne']; ring
            have hpi : 0 ≤ Real.pi ^ 2 / (N : ℝ) ^ 2 := by positivity
            linarith [hr.2]
          have hfc : |fourierCos lam ((N : ℝ)⁻¹ • intVec l)| ≤ 1 := fourierCos_abs_le_one _
          have hhat : 0 ≤ hatKernel ((N : ℝ) • ξ - intVec l) := hatKernel_nonneg_local _
          have hterm : (r4 N l - 1) * fourierCos lam ((N : ℝ)⁻¹ • intVec l) ≤ 1 - r4 N l := by
            nlinarith [hr.1, (abs_le.mp hfc).1, (abs_le.mp hfc).2]
          have hmul := mul_le_mul_of_nonneg_right (hterm.trans h1mr) hhat
          linarith
      _ = Real.pi ^ 2 / (N : ℝ) ^ 2 := by rw [← Finset.mul_sum, hsum1, mul_one]
  -- Bound 2: multilinear interpolation error `≤ 2 π² V / N²`
  have herr2 :
      ∑ l ∈ corners N ξ, fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) -
      fourierCos lam ξ ≤
        (2 * Real.pi ^ 2 / (N : ℝ) ^ 2) * ∫ x : E4, ‖x‖ ^ 2 ∂lam := by
    have hcos_int : ∀ y : E4, Integrable (fun x : E4 => Real.cos (2 * Real.pi * ⟪y, x⟫_ℝ)) lam := fun y =>
      Integrable.of_bound
        (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable
        1 (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hsum_int :
        ∑ l ∈ corners N ξ, fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) -
        fourierCos lam ξ =
        ∫ x : E4, (∑ l ∈ corners N ξ, hatKernel ((N : ℝ) • ξ - intVec l) *
          (Real.cos (2 * Real.pi * ⟪(N : ℝ)⁻¹ • intVec l, x⟫_ℝ) - Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ))) ∂lam := by
      have h1 : ∀ l ∈ corners N ξ,
          fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) -
          fourierCos lam ξ * hatKernel ((N : ℝ) • ξ - intVec l) =
          ∫ x : E4, hatKernel ((N : ℝ) • ξ - intVec l) *
            (Real.cos (2 * Real.pi * ⟪(N : ℝ)⁻¹ • intVec l, x⟫_ℝ) - Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ)) ∂lam := by
        intro l _
        rw [integral_const_mul, integral_sub (hcos_int _) (hcos_int _)]
        simp only [fourierCos]; ring
      have h2 : ∑ l ∈ corners N ξ, fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) -
          fourierCos lam ξ =
          ∑ l ∈ corners N ξ, (fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) -
            fourierCos lam ξ * hatKernel ((N : ℝ) • ξ - intVec l)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, mul_one]
      rw [h2, Finset.sum_congr rfl h1, ← integral_finset_sum_local]
      intro l _
      exact ((hcos_int _).sub (hcos_int _)).const_mul _
    rw [hsum_int, ← integral_const_mul]
    refine integral_mono ?_ (hsq.const_mul _) fun x => ?_
    · exact integrable_finset_sum_local _ _ fun l _ => ((hcos_int _).sub (hcos_int _)).const_mul _
    · -- Pointwise in `x`: use `cos_taylor_bound` + zero mean + variance bound
      have hlin0 : ∑ l ∈ corners N ξ, hatKernel ((N : ℝ) • ξ - intVec l) *
          (2 * Real.pi * ⟪(N : ℝ)⁻¹ • intVec l - ξ, x⟫_ℝ * Real.sin (2 * Real.pi * ⟪ξ, x⟫_ℝ)) = 0 := by
        have hrew : ∀ l ∈ corners N ξ,
            hatKernel ((N : ℝ) • ξ - intVec l) *
              (2 * Real.pi * ⟪(N : ℝ)⁻¹ • intVec l - ξ, x⟫_ℝ * Real.sin (2 * Real.pi * ⟪ξ, x⟫_ℝ)) =
            ∑ k : Fin 4, (2 * Real.pi * x k * Real.sin (2 * Real.pi * ⟪ξ, x⟫_ℝ)) *
              (hatKernel ((N : ℝ) • ξ - intVec l) * ((N : ℝ)⁻¹ * (l k : ℝ) - ξ k)) := by
          intro l _
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, intVec,
            PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
            Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [← Finset.mul_sum, hmean0 k, mul_zero]
      calc ∑ l ∈ corners N ξ, hatKernel ((N : ℝ) • ξ - intVec l) *
              (Real.cos (2 * Real.pi * ⟪(N : ℝ)⁻¹ • intVec l, x⟫_ℝ) - Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ))
          = ∑ l ∈ corners N ξ, hatKernel ((N : ℝ) • ξ - intVec l) *
              (Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ + 2 * Real.pi * ⟪(N : ℝ)⁻¹ • intVec l - ξ, x⟫_ℝ) -
               Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) +
               (2 * Real.pi * ⟪(N : ℝ)⁻¹ • intVec l - ξ, x⟫_ℝ) * Real.sin (2 * Real.pi * ⟪ξ, x⟫_ℝ)) := by
            have hadd : ∀ l : Fin 4 → ℤ,
                2 * Real.pi * ⟪(N : ℝ)⁻¹ • intVec l, x⟫_ℝ =
                2 * Real.pi * ⟪ξ, x⟫_ℝ + 2 * Real.pi * ⟪(N : ℝ)⁻¹ • intVec l - ξ, x⟫_ℝ := by
              intro l; rw [inner_sub_left]; ring
            simp_rw [← hadd, mul_add, Finset.sum_add_distrib, hlin0, add_zero]
        _ ≤ ∑ l ∈ corners N ξ, hatKernel ((N : ℝ) • ξ - intVec l) *
              (2 * Real.pi ^ 2 * ‖x‖ ^ 2 * ‖(N : ℝ)⁻¹ • intVec l - ξ‖ ^ 2) := by
            refine Finset.sum_le_sum fun l _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hatKernel_nonneg_local _)
            have ht := (le_abs_self _).trans (cos_taylor_bound (2 * Real.pi * ⟪ξ, x⟫_ℝ)
              (2 * Real.pi * ⟪(N : ℝ)⁻¹ • intVec l - ξ, x⟫_ℝ))
            have hcs : ⟪(N : ℝ)⁻¹ • intVec l - ξ, x⟫_ℝ ^ 2 ≤
                ‖(N : ℝ)⁻¹ • intVec l - ξ‖ ^ 2 * ‖x‖ ^ 2 := by
              have h1 := abs_real_inner_le_norm ((N : ℝ)⁻¹ • intVec l - ξ) x
              rw [← sq_abs ⟪(N : ℝ)⁻¹ • intVec l - ξ, x⟫_ℝ]
              nlinarith [abs_nonneg ⟪(N : ℝ)⁻¹ • intVec l - ξ, x⟫_ℝ,
                norm_nonneg ((N : ℝ)⁻¹ • intVec l - ξ), norm_nonneg x]
            calc Real.cos _ - Real.cos _ + _ * Real.sin _
                ≤ (2 * Real.pi * ⟪(N : ℝ)⁻¹ • intVec l - ξ, x⟫_ℝ) ^ 2 / 2 := ht
              _ = 2 * Real.pi ^ 2 * ⟪(N : ℝ)⁻¹ • intVec l - ξ, x⟫_ℝ ^ 2 := by ring
              _ ≤ 2 * Real.pi ^ 2 * (‖(N : ℝ)⁻¹ • intVec l - ξ‖ ^ 2 * ‖x‖ ^ 2) := by
                  nlinarith [Real.pi_pos]
              _ = 2 * Real.pi ^ 2 * ‖x‖ ^ 2 * ‖(N : ℝ)⁻¹ • intVec l - ξ‖ ^ 2 := by ring
        _ = (2 * Real.pi ^ 2 * ‖x‖ ^ 2) *
              ∑ l ∈ corners N ξ, hatKernel ((N : ℝ) • ξ - intVec l) * ‖(N : ℝ)⁻¹ • intVec l - ξ‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
        _ ≤ (2 * Real.pi ^ 2 * ‖x‖ ^ 2) * (1 / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hvar (by positivity)
        _ = 2 * Real.pi ^ 2 / (N : ℝ) ^ 2 * ‖x‖ ^ 2 := by ring
  rw [weightOf]
  have hcombine : (3 / 4 : ℝ) * (Real.pi ^ 2 / (N : ℝ) ^ 2 + (2 * Real.pi ^ 2 / (N : ℝ) ^ 2) * ∫ x : E4, ‖x‖ ^ 2 ∂lam) =
      (3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) * (1 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂lam) := by ring
  linarith

private lemma costIN_le_of_second_moment {κ : Measure E4} [IsFiniteMeasure κ]
    (hsupp : κ {ξ : E4 | ‖ξ‖ ≤ √2}ᶜ = 0)
    {N : ℕ} (hN : 2 ≤ N) {lam : Measure E4} (hep : IsEvenProb lam)
    (hadm : Admissible (weightOf lam)) (hsq : Integrable (fun x : E4 => ‖x‖ ^ 2) lam) :
    costIN N κ ≤ (∫ ξ, weightOf lam ξ ∂κ) +
      (3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) *
        (1 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂lam) * κ.real Set.univ := by
  have hfeas : FeasibleMat N (gramMat N lam) := gramMat_feasible N hep hadm
  have hle_obj : costIN N κ ≤ matrixObjective N κ (gramMat N lam) := by
    obtain ⟨M₀, _, hM₀⟩ := exists_matrix_min N κ
    apply csInf_le
    · refine ⟨matrixObjective N κ M₀, ?_⟩
      rintro _ ⟨M', hM', rfl⟩
      rw [hM₀]
      exact csInf_le ⟨0, by
        rintro _ ⟨M'', hM'', rfl⟩
        exact integral_nonneg (matrixWeight_admissible N (by omega) hM'').1⟩ ⟨M', hM', rfl⟩
    · exact ⟨gramMat N lam, hfeas, rfl⟩
  refine hle_obj.trans ?_
  rw [matrixObjective]
  have hint_mw : Integrable (matrixWeight N (gramMat N lam)) κ := by
    have hadm_mw := matrixWeight_admissible N (by omega) hfeas
    exact Integrable.of_bound (admissible_continuous hadm_mw).aestronglyMeasurable 1
      (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hadm_mw.1 ξ)]
        exact admissible_le_one hadm_mw ξ)
  have hint_w : Integrable (weightOf lam) κ :=
    Integrable.of_bound (admissible_continuous hadm).aestronglyMeasurable 1
      (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hadm.1 ξ)]
        exact admissible_le_one hadm ξ)
  set C : ℝ := (3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) * (1 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂lam)
  have hae : ∀ᵐ ξ ∂κ, matrixWeight N (gramMat N lam) ξ ≤ weightOf lam ξ + C := by
    filter_upwards [ae_iff.mpr hsupp] with ξ hξ
    have hnorm : ‖ξ‖ ≤ √2 := by simpa using hξ
    exact matrixWeight_gram_le_of_second_moment hN hep hsq hnorm
  calc ∫ ξ, matrixWeight N (gramMat N lam) ξ ∂κ
      ≤ ∫ ξ, (weightOf lam ξ + C) ∂κ := integral_mono_ae hint_mw (hint_w.add (integrable_const C)) hae
    _ = (∫ ξ, weightOf lam ξ ∂κ) + C * κ.real Set.univ := by
        rw [integral_add hint_w (integrable_const C), integral_const, smul_eq_mul, mul_comm]

private lemma tendsto_costIN {κ : Measure E4} [IsFiniteMeasure κ]
    (hsupp : κ {ξ : E4 | ‖ξ‖ ≤ √2}ᶜ = 0) :
    Tendsto (fun N : ℕ => costIN N κ) atTop (𝓝 (costI κ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hne : {v : ℝ | ∃ h : E4 → ℝ, Admissible h ∧ v = ∫ ξ, h ξ ∂κ}.Nonempty :=
    ⟨∫ ξ, shellH ξ ∂κ, shellH, shellH_admissible, rfl⟩
  obtain ⟨v, ⟨h, hadm, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : costI κ < costI κ + ε / 3)
  rcases hadm with ⟨hnn, lam, hep, hlam⟩
  have := hep.1
  have hadm_w : Admissible (weightOf lam) := ⟨fun ξ => hlam ξ ▸ hnn ξ, lam, hep, fun _ => rfl⟩
  have heq_int : ∫ ξ, h ξ ∂κ = ∫ ξ, weightOf lam ξ ∂κ :=
    integral_congr_ae (ae_of_all _ hlam)
  rw [heq_int] at hv_lt
  have hK : IsCompact (Metric.closedBall (0 : E4) (√2 + 1)) := isCompact_closedBall 0 _
  have huc : UniformContinuousOn (fourierCos lam) (Metric.closedBall (0 : E4) (√2 + 1)) :=
    hK.uniformContinuousOn_of_continuous fourierCos_continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  set η : ℝ := ε / (3 * (κ.real Set.univ + 1))
  have hη : 0 < η := by
    have : 0 ≤ κ.real Set.univ := ENNReal.toReal_nonneg
    positivity
  obtain ⟨δ, hδ, huc_δ⟩ := huc η hη
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.sqrt (3 * Real.pi ^ 2 * (κ.real Set.univ + 1) / ε))
  refine ⟨max 2 (max N₁ N₂), fun N hN => ?_⟩
  have hN2_ge : 2 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hge : costI κ ≤ costIN N κ := costI_le_costIN N hN1 κ
  have hle : costIN N κ < costI κ + ε := by
    have hfeas : FeasibleMat N (gramMat N lam) := gramMat_feasible N hep hadm_w
    have hcost_le : costIN N κ ≤ matrixObjective N κ (gramMat N lam) := by
      obtain ⟨M₀, _, hM₀⟩ := exists_matrix_min N κ
      apply csInf_le
      · refine ⟨matrixObjective N κ M₀, ?_⟩
        rintro _ ⟨M', hM', rfl⟩
        rw [hM₀]
        exact csInf_le ⟨0, by
          rintro _ ⟨M'', hM'', rfl⟩
          exact integral_nonneg (matrixWeight_admissible N hN1 hM'').1⟩ ⟨M', hM', rfl⟩
      · exact ⟨gramMat N lam, hfeas, rfl⟩
    have hpt : ∀ ξ : E4, ‖ξ‖ ≤ √2 →
        matrixWeight N (gramMat N lam) ξ ≤
          weightOf lam ξ + (3 / 4 : ℝ) * (Real.pi ^ 2 / (N : ℝ) ^ 2 + η) := by
      intro ξ hξ
      rw [matrixWeight_gram_eq_r4]
      set Lbox : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(2 * (N : ℤ) ^ 2)) (2 * (N : ℤ) ^ 2)
      have hsub_sum :
          ∑ l ∈ Lbox, r4 N l * fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) =
          ∑ l ∈ corners N ξ, r4 N l * fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) := by
        symm
        refine Finset.sum_subset (corners_subset_Lbox hN2_ge hξ) fun l _ hnot => ?_
        rw [hatKernel_eq_zero_of_not_mem_corners N ξ hnot, mul_zero]
      rw [hsub_sum]
      obtain ⟨hsum1, _, _⟩ := corners_moments hN1 ξ
      have herr1 :
          ∑ l ∈ corners N ξ, r4 N l * fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) -
          ∑ l ∈ corners N ξ, fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) ≤
            Real.pi ^ 2 / (N : ℝ) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ l ∈ corners N ξ, (r4 N l * fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) -
                fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l))
            ≤ ∑ l ∈ corners N ξ, (Real.pi ^ 2 / (N : ℝ) ^ 2) * hatKernel ((N : ℝ) • ξ - intVec l) := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hr := r4_bound N hN1 l
              have hnorm := corners_norm_sq_le hN2_ge hξ hl
              have h1mr : 1 - r4 N l ≤ Real.pi ^ 2 / (N : ℝ) ^ 2 := by
                have hM : (2 * (N : ℝ) ^ 2 : ℝ) ≤ ((2 * N ^ 2 + 2 : ℕ) : ℝ) := by push_cast; linarith
                have hdiv : (Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) ^ 2 ≤ (Real.pi / (2 * (N : ℝ) ^ 2)) ^ 2 := by
                  have h1 : Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ) ≤ Real.pi / (2 * (N : ℝ) ^ 2) :=
                    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hM
                  have h0 : 0 ≤ Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ) := by positivity
                  nlinarith
                have hstep : (Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) ^ 2 * (∑ i : Fin 4, (l i : ℝ) ^ 2) / 2 ≤
                    (Real.pi / (2 * (N : ℝ) ^ 2)) ^ 2 * (6 * (N : ℝ) ^ 2) / 2 := by
                  have : 0 ≤ ∑ i : Fin 4, (l i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
                  nlinarith [sq_nonneg (Real.pi / ((2 * N ^ 2 + 2 : ℕ) : ℝ))]
                have hsimp : (Real.pi / (2 * (N : ℝ) ^ 2)) ^ 2 * (6 * (N : ℝ) ^ 2) / 2 =
                    (3 / 4 : ℝ) * (Real.pi ^ 2 / (N : ℝ) ^ 2) := by
                  field_simp [hN_pos.ne']; ring
                have hpi : 0 ≤ Real.pi ^ 2 / (N : ℝ) ^ 2 := by positivity
                linarith [hr.2]
              have hfc := abs_le.mp (fourierCos_abs_le_one (μ := lam) ((N : ℝ)⁻¹ • intVec l))
              have hterm : (r4 N l - 1) * fourierCos lam ((N : ℝ)⁻¹ • intVec l) ≤ 1 - r4 N l := by
                nlinarith [hr.1, hfc.1, hfc.2]
              linarith [mul_le_mul_of_nonneg_right (hterm.trans h1mr) (hatKernel_nonneg_local ((N : ℝ) • ξ - intVec l))]
          _ = Real.pi ^ 2 / (N : ℝ) ^ 2 := by rw [← Finset.mul_sum, hsum1, mul_one]
      have herr2 :
          ∑ l ∈ corners N ξ, fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) -
          fourierCos lam ξ ≤ η := by
        have hrew : ∑ l ∈ corners N ξ, fourierCos lam ((N : ℝ)⁻¹ • intVec l) * hatKernel ((N : ℝ) • ξ - intVec l) -
            fourierCos lam ξ =
            ∑ l ∈ corners N ξ, (fourierCos lam ((N : ℝ)⁻¹ • intVec l) - fourierCos lam ξ) *
              hatKernel ((N : ℝ) • ξ - intVec l) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, mul_one]
        rw [hrew]
        calc ∑ l ∈ corners N ξ, (fourierCos lam ((N : ℝ)⁻¹ • intVec l) - fourierCos lam ξ) *
                hatKernel ((N : ℝ) • ξ - intVec l)
            ≤ ∑ l ∈ corners N ξ, η * hatKernel ((N : ℝ) • ξ - intVec l) := by
              refine Finset.sum_le_sum fun l hl => ?_
              refine mul_le_mul_of_nonneg_right ?_ (hatKernel_nonneg_local _)
              have hdist_le : dist ((N : ℝ)⁻¹ • intVec l) ξ ≤ 2 / (N : ℝ) := by
                rw [dist_eq_norm]
                have hsq : ‖(N : ℝ)⁻¹ • intVec l - ξ‖ ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := by
                  rw [norm_sq_E4, Fin.sum_univ_four]
                  have hc : ∀ i : Fin 4, ((N : ℝ)⁻¹ * (l i : ℝ) - ξ i) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
                    intro i
                    rw [corners, Fintype.mem_piFinset] at hl
                    have hli := hl i
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hli
                    have hfl1 : (⌊(N : ℝ) * ξ i⌋ : ℝ) ≤ (N : ℝ) * ξ i := Int.floor_le _
                    have hfl2 : (N : ℝ) * ξ i < (⌊(N : ℝ) * ξ i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
                    have habs : |(l i : ℝ) - (N : ℝ) * ξ i| ≤ 1 := by
                      rw [abs_le]
                      rcases hli with h | h
                      · rw [h]; constructor <;> linarith
                      · rw [h]; push_cast; constructor <;> linarith
                    have hscale : (N : ℝ)⁻¹ * (l i : ℝ) - ξ i = ((l i : ℝ) - (N : ℝ) * ξ i) / (N : ℝ) := by
                      field_simp [hN_pos.ne']
                    rw [hscale, div_pow, div_pow, one_pow]
                    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
                    rw [← sq_abs]; nlinarith [abs_nonneg ((l i : ℝ) - (N : ℝ) * ξ i)]
                  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
                  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intVec, WithLp.ofLp_toLp]
                  linarith [show 4 * (1 / (N : ℝ)) ^ 2 = (2 / (N : ℝ)) ^ 2 by ring]
                nlinarith [norm_nonneg ((N : ℝ)⁻¹ • intVec l - ξ), show (0 : ℝ) ≤ 2 / (N : ℝ) by positivity]
              have hdist_lt : dist ((N : ℝ)⁻¹ • intVec l) ξ < δ := by
                have hN_gt : 2 / δ < (N : ℝ) := hN₁.trans_le (by exact_mod_cast ((le_max_left N₁ N₂).trans (le_max_right 2 _)).trans hN)
                have h2d : 2 / (N : ℝ) < δ := by rw [div_lt_iff₀ hN_pos]; rw [div_lt_iff₀ hδ] at hN_gt; linarith
                exact hdist_le.trans_lt h2d
              have hmem1 : (N : ℝ)⁻¹ • intVec l ∈ Metric.closedBall (0 : E4) (√2 + 1) := by
                rw [Metric.mem_closedBall, dist_zero_right]
                have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2_ge
                have h2N : 2 / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hN2r
                calc ‖(N : ℝ)⁻¹ • intVec l‖ ≤ ‖(N : ℝ)⁻¹ • intVec l - ξ‖ + ‖ξ‖ := by
                      simpa [sub_add_cancel] using norm_add_le ((N : ℝ)⁻¹ • intVec l - ξ) ξ
                  _ ≤ 2 / (N : ℝ) + √2 := by rw [← dist_eq_norm]; linarith
                  _ ≤ √2 + 1 := by linarith
              have hmem2 : ξ ∈ Metric.closedBall (0 : E4) (√2 + 1) := by
                rw [Metric.mem_closedBall, dist_zero_right]; linarith
              have hclose := huc_δ _ hmem1 _ hmem2 hdist_lt
              rw [Real.dist_eq] at hclose
              exact ((le_abs_self _).trans hclose.le)
          _ = η := by rw [← Finset.mul_sum, hsum1, mul_one]
      rw [weightOf]; linarith
    have hint_mw : Integrable (matrixWeight N (gramMat N lam)) κ := by
      have hm := matrixWeight_admissible N hN1 hfeas
      exact Integrable.of_bound (admissible_continuous hm).aestronglyMeasurable 1
        (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs, abs_of_nonneg (hm.1 ξ)]; exact admissible_le_one hm ξ)
    have hint_w : Integrable (weightOf lam) κ :=
      Integrable.of_bound (admissible_continuous hadm_w).aestronglyMeasurable 1
        (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs, abs_of_nonneg (hadm_w.1 ξ)]; exact admissible_le_one hadm_w ξ)
    have hint_le : matrixObjective N κ (gramMat N lam) ≤
        (∫ ξ, weightOf lam ξ ∂κ) + (3 / 4 : ℝ) * (Real.pi ^ 2 / (N : ℝ) ^ 2 + η) * κ.real Set.univ := by
      rw [matrixObjective]
      have hae : ∀ᵐ ξ ∂κ, matrixWeight N (gramMat N lam) ξ ≤
          weightOf lam ξ + (3 / 4 : ℝ) * (Real.pi ^ 2 / (N : ℝ) ^ 2 + η) := by
        filter_upwards [ae_iff.mpr hsupp] with ξ hξ
        exact hpt ξ (by simpa using hξ)
      calc ∫ ξ, matrixWeight N (gramMat N lam) ξ ∂κ
          ≤ ∫ ξ, (weightOf lam ξ + (3 / 4 : ℝ) * (Real.pi ^ 2 / (N : ℝ) ^ 2 + η)) ∂κ :=
            integral_mono_ae hint_mw (hint_w.add (integrable_const _)) hae
        _ = (∫ ξ, weightOf lam ξ ∂κ) + (3 / 4 : ℝ) * (Real.pi ^ 2 / (N : ℝ) ^ 2 + η) * κ.real Set.univ := by
            rw [integral_add hint_w (integrable_const _), integral_const, smul_eq_mul, mul_comm]
    have hκ_nn : 0 ≤ κ.real Set.univ := ENNReal.toReal_nonneg
    have hterm1 : (3 / 4 : ℝ) * (Real.pi ^ 2 / (N : ℝ) ^ 2) * κ.real Set.univ < ε / 3 := by
      have hN_gt : Real.sqrt (3 * Real.pi ^ 2 * (κ.real Set.univ + 1) / ε) < (N : ℝ) :=
        hN₂.trans_le (by exact_mod_cast ((le_max_right N₁ N₂).trans (le_max_right 2 _)).trans hN)
      have hsq : 3 * Real.pi ^ 2 * (κ.real Set.univ + 1) / ε < (N : ℝ) ^ 2 := by
        have hnn : 0 ≤ 3 * Real.pi ^ 2 * (κ.real Set.univ + 1) / ε := by positivity
        calc 3 * Real.pi ^ 2 * (κ.real Set.univ + 1) / ε
            = Real.sqrt (3 * Real.pi ^ 2 * (κ.real Set.univ + 1) / ε) ^ 2 := (Real.sq_sqrt hnn).symm
          _ < (N : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg (3 * Real.pi ^ 2 * (κ.real Set.univ + 1) / ε)]
      have hmul : 3 * Real.pi ^ 2 * (κ.real Set.univ + 1) < (N : ℝ) ^ 2 * ε := by
        rwa [div_lt_iff₀ hε] at hsq
      have hdiv : 3 * Real.pi ^ 2 * (κ.real Set.univ + 1) / (4 * (N : ℝ) ^ 2) < ε / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hle_k : (3 / 4 : ℝ) * (Real.pi ^ 2 / (N : ℝ) ^ 2) * κ.real Set.univ ≤
          3 * Real.pi ^ 2 * (κ.real Set.univ + 1) / (4 * (N : ℝ) ^ 2) := by
        have : (3 / 4 : ℝ) * (Real.pi ^ 2 / (N : ℝ) ^ 2) * κ.real Set.univ =
            3 * Real.pi ^ 2 * κ.real Set.univ / (4 * (N : ℝ) ^ 2) := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
      linarith
    have hterm2 : (3 / 4 : ℝ) * η * κ.real Set.univ ≤ ε / 3 := by
      simp only [η]
      have hdiv : κ.real Set.univ / (κ.real Set.univ + 1) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith)
      have heq : (3 / 4 : ℝ) * (ε / (3 * (κ.real Set.univ + 1))) * κ.real Set.univ =
          (ε / 4) * (κ.real Set.univ / (κ.real Set.univ + 1)) := by
        have hpos : κ.real Set.univ + 1 ≠ 0 := by linarith
        field_simp [hpos]
      rw [heq]; nlinarith
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

/-! ## 4. Fubini Swap and Quantitative Variant `(2)` -/

private lemma integral_fourierCos_swap (κ lam : Measure E4) [IsFiniteMeasure κ] [IsFiniteMeasure lam] :
    ∫ ξ : E4, fourierCos lam ξ ∂κ = ∫ x : E4, fourierCos κ x ∂lam := by
  have hpair_int : Integrable (Function.uncurry fun ξ x : E4 =>
      Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ)) (κ.prod lam) := by
    refine Integrable.of_bound
      (Real.continuous_cos.comp (continuous_const.mul (continuous_fst.inner continuous_snd))).aestronglyMeasurable
      1 (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hswap := integral_integral_swap hpair_int
  refine hswap.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  dsimp only [fourierCos]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [real_inner_comm]

private lemma integral_weightOf_eq (κ lam : Measure E4) [IsFiniteMeasure κ] [IsFiniteMeasure lam] :
    ∫ ξ : E4, weightOf lam ξ ∂κ =
      (1 / 4 : ℝ) * κ.real Set.univ + (3 / 4 : ℝ) * ∫ x : E4, fourierCos κ x ∂lam := by
  have hfc_int : Integrable (fourierCos lam) κ :=
    Integrable.of_bound fourierCos_continuous.aestronglyMeasurable
      (lam.real Set.univ) (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, fourierCos]
        calc |∫ x, Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) ∂lam|
            ≤ ∫ x, |Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ)| ∂lam := abs_integral_le_integral_abs
          _ ≤ ∫ _x, (1 : ℝ) ∂lam :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                (integrable_const 1) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
          _ = lam.real Set.univ := by simp)
  have hrew : (fun ξ : E4 => weightOf lam ξ) = fun ξ => (1 / 4 : ℝ) + (3 / 4 : ℝ) * fourierCos lam ξ := by
    ext ξ; unfold weightOf; ring
  rw [hrew, integral_add (integrable_const _) (hfc_int.const_mul _),
    integral_const, smul_eq_mul, mul_comm (κ.real Set.univ), integral_const_mul,
    integral_fourierCos_swap]

private lemma one_sub_exp_le_min (u : ℝ) (hu : 0 ≤ u) :
    1 - Real.exp (-u) ≤ min 1 u := by
  refine le_min ?_ ?_
  · linarith [Real.exp_pos (-u)]
  · linarith [Real.add_one_le_exp (-u)]

private lemma mul_exp_neg_pi_le_one (u : ℝ) (hu : 0 ≤ u) :
    u * Real.exp (-Real.pi * u) ≤ 1 := by
  have h1 : Real.pi * u + 1 ≤ Real.exp (Real.pi * u) := by linarith [Real.add_one_le_exp (Real.pi * u)]
  have hpos : 0 < Real.exp (Real.pi * u) := Real.exp_pos _
  rw [show -Real.pi * u = -(Real.pi * u) by ring, Real.exp_neg]
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  calc u * (Real.exp (Real.pi * u))⁻¹
      ≤ (Real.pi * u + 1) * (Real.exp (Real.pi * u))⁻¹ :=
        mul_le_mul_of_nonneg_right (by nlinarith) (inv_nonneg.mpr hpos.le)
    _ ≤ Real.exp (Real.pi * u) * (Real.exp (Real.pi * u))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpos.le)
    _ = 1 := mul_inv_cancel₀ hpos.ne'

/-- **Section 2 Quantitative Variant (2)** proof. -/
theorem section2_quantitative_variant_proof (β : ℝ) (hβ : 0 < β) :
    ∃ ν : Measure E4, IsEvenProb ν ∧ Integrable (fun x : E4 => ‖x‖ ^ 2) ν ∧
      (∀ ξ : E4, 0 ≤ fourierCos ν ξ) ∧
      (∀ ξ : E4, β ≤ ‖ξ‖ → fourierCos ν ξ = 0) ∧
      ∀ (κ : Measure E4) [IsFiniteMeasure κ],
        κ {ξ : E4 | β ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ √2}ᶜ = 0 →
        ∀ (N : ℕ) (R : ℝ), 2 ≤ N → 0 < R →
          0 ≤ costIN N κ - costI κ ∧
          costIN N κ - costI κ ≤
            (3 / 4 : ℝ) * tailError κ R +
              (3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) *
                (1 + 2 * R ^ 2 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂ν) * κ.real Set.univ := by
  obtain ⟨ν, hν_ep, hν_sq, hν_nn, hν_zero⟩ := exists_bump_measure β hβ
  have := hν_ep.1
  refine ⟨ν, hν_ep, hν_sq, hν_nn, hν_zero, ?_⟩
  intro κ _ hsupp N R hN hR
  have hsupp_sqrt2 : κ {ξ : E4 | ‖ξ‖ ≤ √2}ᶜ = 0 :=
    measure_mono_null (fun ξ hξ => by simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hξ ⊢; intro h; exact hξ h.2) hsupp
  have hsupp_beta : κ {ξ : E4 | β ≤ ‖ξ‖}ᶜ = 0 :=
    measure_mono_null (fun ξ hξ => by simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hξ ⊢; intro h; exact hξ h.1) hsupp
  refine ⟨sub_nonneg.mpr (costI_le_costIN N (by omega) κ), ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hne : {v : ℝ | ∃ h : E4 → ℝ, Admissible h ∧ v = ∫ ξ, h ξ ∂κ}.Nonempty :=
    ⟨∫ ξ, shellH ξ ∂κ, shellH, shellH_admissible, rfl⟩
  obtain ⟨v, ⟨h, hadm, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : costI κ < costI κ + ε)
  rcases hadm with ⟨hnn, lam, hep, hlam⟩
  have := hep.1
  have hadm_w : Admissible (weightOf lam) := ⟨fun ξ => hlam ξ ▸ hnn ξ, lam, hep, fun _ => rfl⟩
  have heq_int : ∫ ξ, h ξ ∂κ = ∫ ξ, weightOf lam ξ ∂κ := integral_congr_ae (ae_of_all _ hlam)
  rw [heq_int] at hv_lt
  let g : E4 → ℝ := fun x => Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)
  have hg_cont : Continuous g :=
    Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).div_const _)
  have hg_nn : ∀ x, 0 ≤ g x := fun _ => (Real.exp_pos _).le
  have hg_le1 : ∀ x, g x ≤ 1 := fun x =>
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg ‖x‖]) (sq_nonneg R))
  have hg_even : ∀ x, g (-x) = g x := fun x => by simp [g, norm_neg]
  have hg_int : Integrable g lam :=
    Integrable.of_bound hg_cont.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]; exact hg_le1 x)
  let lamR : Measure E4 := lam.withDensity (fun x => ENNReal.ofReal (g x))
  have hlamR_univ : lamR Set.univ = ENNReal.ofReal (∫ x, g x ∂lam) := by
    dsimp only [lamR]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
  have hmass_nn : 0 ≤ ∫ x, g x ∂lam := integral_nonneg hg_nn
  have hmass_le1 : ∫ x, g x ∂lam ≤ 1 := by
    calc ∫ x, g x ∂lam ≤ ∫ _x, (1 : ℝ) ∂lam := integral_mono hg_int (integrable_const 1) hg_le1
      _ = 1 := by simp
  have hlamR_fin : IsFiniteMeasure lamR := ⟨by rw [hlamR_univ]; exact ENNReal.ofReal_lt_top⟩
  set c : ℝ := 1 - ∫ x, g x ∂lam
  have hc_nn : 0 ≤ c := by linarith
  have hc_le1 : c ≤ 1 := by linarith
  let lam' : Measure E4 := lamR + ENNReal.ofReal c • ν
  have hprob' : IsProbabilityMeasure lam' := by
    constructor
    simp only [lam', add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, hlamR_univ]
    rw [← ENNReal.ofReal_add hmass_nn hc_nn]
    simp [c]
  have heven' : lam'.map (fun x : E4 => -x) = lam' := by
    ext S hS
    rw [Measure.map_apply measurable_neg hS]
    simp only [lam', add_apply, smul_apply, smul_eq_mul]
    congr 1
    · dsimp only [lamR]
      rw [withDensity_apply _ (measurable_neg hS), withDensity_apply _ hS]
      have hmp : MeasurePreserving (fun x : E4 => -x) lam lam := ⟨measurable_neg, hep.2⟩
      have hpre := hmp.setLIntegral_comp_preimage_emb (Homeomorph.neg E4).measurableEmbedding
        (fun x : E4 => ENNReal.ofReal (g x)) S
      simpa [Function.comp_apply, hg_even] using hpre
    · rw [← Measure.map_apply measurable_neg hS, hν_ep.2]
  have hfc' : ∀ ξ : E4, fourierCos lam' ξ =
      (∫ x, g x * Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) ∂lam) + c * fourierCos ν ξ := by
    intro ξ
    rw [fourierCos]
    dsimp only [lam']
    have hint1 : Integrable (fun x : E4 => Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ)) lamR :=
      Integrable.of_bound
        (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable
        1 (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hint2 : Integrable (fun x : E4 => Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ)) (ENNReal.ofReal c • ν) :=
      (Integrable.of_bound
        (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable
        1 (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hint1 hint2, integral_smul_measure, ENNReal.toReal_ofReal hc_nn, smul_eq_mul]
    congr 1
    dsimp only [lamR]
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (g x))
      (ENNReal.measurable_ofReal.comp hg_cont.measurable)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hg_nn _), smul_eq_mul]
  have hadm' : Admissible (weightOf lam') := by
    refine ⟨fun ξ => ?_, lam', ⟨hprob', heven'⟩, fun _ => rfl⟩
    rw [weightOf, hfc' ξ]
    have hd := damped_fourierCos_ge_neg_one_third hadm_w hR ξ
    have hνp : 0 ≤ c * fourierCos ν ξ := mul_nonneg hc_nn (hν_nn ξ)
    linarith
  have hsq_lamR : Integrable (fun x : E4 => ‖x‖ ^ 2) lamR := by
    dsimp only [lamR]
    rw [integrable_withDensity_iff (f := fun x => ENNReal.ofReal (g x))
      (ENNReal.measurable_ofReal.comp hg_cont.measurable)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hrew : (fun x : E4 => ‖x‖ ^ 2 * (ENNReal.ofReal (g x)).toReal) = fun x => ‖x‖ ^ 2 * g x := by
      ext x; rw [ENNReal.toReal_ofReal (hg_nn x)]
    rw [hrew]
    refine Integrable.of_bound ((continuous_norm.pow 2).mul hg_cont).aestronglyMeasurable
      (R ^ 2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hg_nn x))]
    have hu := mul_exp_neg_pi_le_one (‖x‖ ^ 2 / R ^ 2) (by positivity)
    have harg : -Real.pi * (‖x‖ ^ 2 / R ^ 2) = -Real.pi * ‖x‖ ^ 2 / R ^ 2 := by ring
    rw [harg] at hu
    have hmul : (‖x‖ ^ 2 / R ^ 2 * g x) * R ^ 2 ≤ 1 * R ^ 2 :=
      mul_le_mul_of_nonneg_right hu (sq_nonneg R)
    have heq : ‖x‖ ^ 2 / R ^ 2 * g x * R ^ 2 = ‖x‖ ^ 2 * g x := by
      field_simp [hR.ne']
    linarith
  have hsq_lam' : Integrable (fun x : E4 => ‖x‖ ^ 2) lam' :=
    hsq_lamR.add_measure (hν_sq.smul_measure ENNReal.ofReal_ne_top)
  have hsq_bound : ∫ x : E4, ‖x‖ ^ 2 ∂lam' ≤ R ^ 2 + ∫ x : E4, ‖x‖ ^ 2 ∂ν := by
    dsimp only [lam']
    rw [integral_add_measure hsq_lamR (hν_sq.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, ENNReal.toReal_ofReal hc_nn, smul_eq_mul]
    have h1 : ∫ x : E4, ‖x‖ ^ 2 ∂lamR ≤ R ^ 2 := by
      dsimp only [lamR]
      rw [integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (g x))
        (ENNReal.measurable_ofReal.comp hg_cont.measurable)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp_rw [ENNReal.toReal_ofReal (hg_nn _), smul_eq_mul]
      have hint_g : Integrable (fun x : E4 => g x * ‖x‖ ^ 2) lam := by
        refine Integrable.of_bound (hg_cont.mul (continuous_norm.pow 2)).aestronglyMeasurable
          (R ^ 2) (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn x) (sq_nonneg _))]
        have hu := mul_exp_neg_pi_le_one (‖x‖ ^ 2 / R ^ 2) (by positivity)
        have harg : -Real.pi * (‖x‖ ^ 2 / R ^ 2) = -Real.pi * ‖x‖ ^ 2 / R ^ 2 := by ring
        rw [harg] at hu
        have hmul := mul_le_mul_of_nonneg_right hu (sq_nonneg R)
        have heq : ‖x‖ ^ 2 / R ^ 2 * g x * R ^ 2 = g x * ‖x‖ ^ 2 := by field_simp [hR.ne']
        linarith
      calc ∫ x : E4, g x * ‖x‖ ^ 2 ∂lam
          ≤ ∫ _x : E4, R ^ 2 ∂lam := integral_mono hint_g (integrable_const _) fun x => by
            have hu := mul_exp_neg_pi_le_one (‖x‖ ^ 2 / R ^ 2) (by positivity)
            have harg : -Real.pi * (‖x‖ ^ 2 / R ^ 2) = -Real.pi * ‖x‖ ^ 2 / R ^ 2 := by ring
            rw [harg] at hu
            have hmul := mul_le_mul_of_nonneg_right hu (sq_nonneg R)
            have heq : ‖x‖ ^ 2 / R ^ 2 * g x * R ^ 2 = g x * ‖x‖ ^ 2 := by field_simp [hR.ne']
            linarith
        _ = R ^ 2 := by simp
    have h2 : c * ∫ x : E4, ‖x‖ ^ 2 ∂ν ≤ ∫ x : E4, ‖x‖ ^ 2 ∂ν := by
      have hν_nn_int : 0 ≤ ∫ x : E4, ‖x‖ ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
      nlinarith
    linarith
  have hcost_diff : ∫ ξ, weightOf lam' ξ ∂κ ≤ (∫ ξ, weightOf lam ξ ∂κ) + (3 / 4 : ℝ) * tailError κ R := by
    rw [integral_weightOf_eq κ lam', integral_weightOf_eq κ lam]
    have hν_zero_int : ∫ x : E4, fourierCos κ x ∂ν = 0 := by
      rw [← integral_fourierCos_swap]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_iff.mpr hsupp_beta] with ξ hξ
      exact hν_zero ξ (by simpa using hξ)
    have hfc_κ_int_lamR : Integrable (fourierCos κ) lamR :=
      Integrable.of_bound fourierCos_continuous.aestronglyMeasurable (κ.real Set.univ)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, fourierCos]
          calc |∫ ξ, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ∂κ|
              ≤ ∫ ξ, |Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)| ∂κ := abs_integral_le_integral_abs
            _ ≤ ∫ _ξ, (1 : ℝ) ∂κ :=
                integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                  (integrable_const 1) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
            _ = κ.real Set.univ := by simp)
    have hfc_κ_int_ν : Integrable (fourierCos κ) (ENNReal.ofReal c • ν) :=
      (Integrable.of_bound fourierCos_continuous.aestronglyMeasurable (κ.real Set.univ)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, fourierCos]
          calc |∫ ξ, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ∂κ|
              ≤ ∫ ξ, |Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)| ∂κ := abs_integral_le_integral_abs
            _ ≤ ∫ _ξ, (1 : ℝ) ∂κ :=
                integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                  (integrable_const 1) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
            _ = κ.real Set.univ := by simp)).smul_measure ENNReal.ofReal_ne_top
    have hfc_κ_int_lam : Integrable (fourierCos κ) lam :=
      Integrable.of_bound fourierCos_continuous.aestronglyMeasurable (κ.real Set.univ)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, fourierCos]
          calc |∫ ξ, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ∂κ|
              ≤ ∫ ξ, |Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)| ∂κ := abs_integral_le_integral_abs
            _ ≤ ∫ _ξ, (1 : ℝ) ∂κ :=
                integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                  (integrable_const 1) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
            _ = κ.real Set.univ := by simp)
    have hfc_lam' : ∫ x : E4, fourierCos κ x ∂lam' = ∫ x : E4, g x * fourierCos κ x ∂lam := by
      dsimp only [lam']
      rw [integral_add_measure hfc_κ_int_lamR hfc_κ_int_ν, integral_smul_measure,
        hν_zero_int, smul_zero, add_zero]
      dsimp only [lamR]
      rw [integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (g x))
        (ENNReal.measurable_ofReal.comp hg_cont.measurable)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp_rw [ENNReal.toReal_ofReal (hg_nn _), smul_eq_mul]
    rw [hfc_lam']
    have hint_gfc : Integrable (fun x : E4 => g x * fourierCos κ x) lam :=
      hfc_κ_int_lam.norm.mono' (hg_cont.mul fourierCos_continuous).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn x)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hg_le1 x))
    have hbdd_tail : BddAbove (Set.range fun x : E4 => min 1 (Real.pi * ‖x‖ ^ 2 / R ^ 2) * kappaHatNeg κ x) := by
      refine ⟨κ.real Set.univ, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hkn : kappaHatNeg κ x ≤ κ.real Set.univ := by
        unfold kappaHatNeg
        refine max_le ENNReal.toReal_nonneg ?_
        have hfc : |fourierCos κ x| ≤ κ.real Set.univ := by
          rw [fourierCos]
          calc |∫ ξ, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ∂κ|
              ≤ ∫ ξ, |Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)| ∂κ := abs_integral_le_integral_abs
            _ ≤ ∫ _ξ, (1 : ℝ) ∂κ :=
                integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                  (integrable_const 1) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
            _ = κ.real Set.univ := by simp
        linarith [(abs_le.mp hfc).1]
      have hkn_nn : 0 ≤ kappaHatNeg κ x := le_max_left _ _
      calc min 1 (Real.pi * ‖x‖ ^ 2 / R ^ 2) * kappaHatNeg κ x
          ≤ 1 * kappaHatNeg κ x := mul_le_mul_of_nonneg_right (min_le_left _ _) hkn_nn
        _ ≤ κ.real Set.univ := by linarith
    have hdiff_le : (∫ x : E4, g x * fourierCos κ x ∂lam) - (∫ x : E4, fourierCos κ x ∂lam) ≤
        tailError κ R := by
      rw [← integral_sub hint_gfc hfc_κ_int_lam]
      calc ∫ x : E4, (g x * fourierCos κ x - fourierCos κ x) ∂lam
          ≤ ∫ _x : E4, tailError κ R ∂lam := by
            refine integral_mono (hint_gfc.sub hfc_κ_int_lam) (integrable_const _) fun x => ?_
            have h1mg_nn : 0 ≤ 1 - g x := by linarith [hg_le1 x]
            have h1mg_le : 1 - g x ≤ min 1 (Real.pi * ‖x‖ ^ 2 / R ^ 2) := by
              have h := one_sub_exp_le_min (Real.pi * ‖x‖ ^ 2 / R ^ 2) (by positivity)
              have harg : -(Real.pi * ‖x‖ ^ 2 / R ^ 2) = -Real.pi * ‖x‖ ^ 2 / R ^ 2 := by ring
              rwa [harg] at h
            have hkn : -(fourierCos κ x) ≤ kappaHatNeg κ x := le_max_right _ _
            have hkn_nn : 0 ≤ kappaHatNeg κ x := le_max_left _ _
            calc g x * fourierCos κ x - fourierCos κ x
                = (1 - g x) * (-(fourierCos κ x)) := by ring
              _ ≤ (1 - g x) * kappaHatNeg κ x := mul_le_mul_of_nonneg_left hkn h1mg_nn
              _ ≤ min 1 (Real.pi * ‖x‖ ^ 2 / R ^ 2) * kappaHatNeg κ x :=
                  mul_le_mul_of_nonneg_right h1mg_le hkn_nn
              _ ≤ tailError κ R := le_ciSup hbdd_tail x
        _ = tailError κ R := by simp
    linarith
  have h1 := costIN_le_of_second_moment hsupp_sqrt2 hN ⟨hprob', heven'⟩ hadm' hsq_lam'
  have hcoef_nn : 0 ≤ (3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) * κ.real Set.univ := by
    have : 0 ≤ κ.real Set.univ := ENNReal.toReal_nonneg
    positivity
  have hterm_le :
      (3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) * (1 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂lam') * κ.real Set.univ ≤
      (3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) * (1 + 2 * R ^ 2 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂ν) * κ.real Set.univ := by
    have : 1 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂lam' ≤ 1 + 2 * R ^ 2 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂ν := by linarith
    calc (3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) * (1 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂lam') * κ.real Set.univ
        = ((3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) * κ.real Set.univ) * (1 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂lam') := by ring
      _ ≤ ((3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) * κ.real Set.univ) * (1 + 2 * R ^ 2 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂ν) :=
          mul_le_mul_of_nonneg_left this hcoef_nn
      _ = _ := by ring
  linarith

/-! ## 5. Vague Compactness on `OnePoint E4`, Attainment, and Section 2 Proposition -/

private def extendZeroOnePoint (f : E4 → ℝ) (hf : Continuous f)
    (h0 : Tendsto f (cocompact E4) (𝓝 0)) : OnePoint E4 →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    (OnePoint.continuousMapMk ⟨f, hf⟩ 0 (by rwa [coclosedCompact_eq_cocompact]))

private lemma exists_optimizer_of_tendsto_zero {β : ℝ} (hβ : 0 < β)
    {κ : Measure E4} [IsFiniteMeasure κ]
    (hsupp : κ {ξ : E4 | β ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ √2}ᶜ = 0)
    (htend : Tendsto (kappaHatNeg κ) (cocompact E4) (𝓝 0)) :
    ∃ lam : Measure E4, IsOptimizer κ lam := by
  letI : MeasurableSpace (OnePoint E4) := borel (OnePoint E4)
  haveI : BorelSpace (OnePoint E4) := ⟨rfl⟩
  have hsupp_beta : κ {ξ : E4 | β ≤ ‖ξ‖}ᶜ = 0 :=
    measure_mono_null (fun ξ hξ => by simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hξ ⊢; intro h; exact hξ h.1) hsupp
  -- Pick minimizing sequence `lam_k`
  have hex_seq : ∀ k : ℕ, ∃ lam : Measure E4, IsEvenProb lam ∧ Admissible (weightOf lam) ∧
      ∫ ξ, weightOf lam ξ ∂κ < costI κ + 1 / ((k : ℝ) + 1) := by
    intro k
    have hne : {v : ℝ | ∃ h : E4 → ℝ, Admissible h ∧ v = ∫ ξ, h ξ ∂κ}.Nonempty :=
      ⟨∫ ξ, shellH ξ ∂κ, shellH, shellH_admissible, rfl⟩
    have hpos_k : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨v, ⟨h, hadm, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hne (by linarith : costI κ < costI κ + 1 / ((k : ℝ) + 1))
    rcases hadm with ⟨hnn, lam, hep, hlam⟩
    refine ⟨lam, hep, ⟨fun ξ => hlam ξ ▸ hnn ξ, lam, hep, fun _ => rfl⟩, ?_⟩
    rwa [integral_congr_ae (ae_of_all _ hlam)] at hv
  choose lamS hlam_ep hlam_adm hlam_lt using hex_seq
  have hcost_tend : Tendsto (fun k : ℕ => ∫ ξ, weightOf (lamS k) ξ ∂κ) atTop (𝓝 (costI κ)) := by
    have hupper : Tendsto (fun k : ℕ => costI κ + 1 / ((k : ℝ) + 1)) atTop (𝓝 (costI κ)) := by
      have h := tendsto_const_nhds (x := costI κ).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k => costI_le_of_admissible κ (hlam_adm k)) (fun k => (hlam_lt k).le)
  -- Push forward to `FiniteMeasure (OnePoint E4)` with mass `= 1 ≤ 1`
  have hcoe_meas : Measurable (OnePoint.some : E4 → OnePoint E4) := OnePoint.continuous_coe.measurable
  let μS : ℕ → FiniteMeasure (OnePoint E4) := fun k =>
    ⟨(lamS k).map OnePoint.some, by
      have := (hlam_ep k).1
      exact Measure.isFiniteMeasure_map (lamS k) OnePoint.some⟩
  have hμS_mem : ∀ k : ℕ, μS k ∈ {μ : FiniteMeasure (OnePoint E4) | μ.mass ≤ 1} := by
    intro k
    change ((lamS k).map OnePoint.some Set.univ).toNNReal ≤ 1
    have := (hlam_ep k).1
    rw [Measure.map_apply hcoe_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
    simp
  have hcomp : IsCompact {μ : FiniteMeasure (OnePoint E4) | μ.mass ≤ 1} :=
    isCompact_setOfPred_finiteMeasure_le_of_compactSpace (E := OnePoint E4) 1
  obtain ⟨μ_inf, hμ_mem, hclust⟩ := hcomp.exists_clusterPt (f := Filter.map μS atTop)
    (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall hμS_mem)))
  -- Extract filter `F ≤ atTop` along which `μS → μ_inf`
  rw [ClusterPt] at hclust
  let F : Filter ℕ := atTop ⊓ Filter.comap μS (𝓝 μ_inf)
  haveI hF_neBot : NeBot F := by
    rw [Filter.neBot_iff]
    intro hbot
    rw [Filter.inf_eq_bot_iff] at hbot
    rcases hbot with ⟨s, hs, t', ht', hdisj⟩
    rcases Filter.mem_comap.mp ht' with ⟨t, ht, hsub⟩
    have hmem : t ∩ μS '' s ∈ 𝓝 μ_inf ⊓ Filter.map μS atTop :=
      Filter.inter_mem_inf ht (Filter.image_mem_map hs)
    have hempty : t ∩ μS '' s = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hyt ⟨x, hxs, rfl⟩
      have hx : x ∈ s ∩ t' := ⟨hxs, hsub hyt⟩
      rw [hdisj] at hx
      exact hx
    rw [hempty] at hmem
    exact hclust.ne (Filter.empty_mem_iff_bot.mp hmem)
  have hF_tend_μ : Tendsto μS F (𝓝 μ_inf) := tendsto_comap.mono_left inf_le_right
  have hF_tend_cost : Tendsto (fun k : ℕ => ∫ ξ, weightOf (lamS k) ξ ∂κ) F (𝓝 (costI κ)) :=
    hcost_tend.mono_left inf_le_left
  -- Pull back `μ_inf` to a finite subprobability measure `lamStar` on `E4`
  have hemb : MeasurableEmbedding (OnePoint.some : E4 → OnePoint E4) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  let lamStar : Measure E4 := (μ_inf : Measure (OnePoint E4)).comap OnePoint.some
  haveI hμ_inf_fin : IsFiniteMeasure (μ_inf : Measure (OnePoint E4)) := μ_inf.2
  have hlamStar_univ : lamStar Set.univ ≤ 1 := by
    dsimp only [lamStar]
    rw [Measure.comap_apply _ hemb.injective (fun s hs => hemb.measurableSet_image.mpr hs) _ MeasurableSet.univ]
    have hle1 : (μ_inf : Measure (OnePoint E4)) Set.univ ≤ 1 := by
      have hm : μ_inf.mass ≤ 1 := hμ_mem
      change ((μ_inf : Measure (OnePoint E4)) Set.univ).toNNReal ≤ 1 at hm
      rw [← ENNReal.coe_toNNReal (measure_ne_top _ _)]
      exact_mod_cast hm
    exact (measure_mono (Set.subset_univ _)).trans hle1
  haveI hlamStar_fin : IsFiniteMeasure lamStar := ⟨lt_of_le_of_lt hlamStar_univ ENNReal.one_lt_top⟩
  -- Key vague convergence transfer for any `f ∈ C_0(E4)`
  have hvague : ∀ (f : E4 → ℝ) (hf : Continuous f) (h0 : Tendsto f (cocompact E4) (𝓝 0)),
      Tendsto (fun k : ℕ => ∫ x, f x ∂(lamS k)) F (𝓝 (∫ x, f x ∂lamStar)) := by
    intro f hf h0
    let g : OnePoint E4 →ᵇ ℝ := extendZeroOnePoint f hf h0
    have ht := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hF_tend_μ) g
    have hlhs : ∀ k : ℕ, ∫ y, g y ∂(μS k) = ∫ x, f x ∂(lamS k) := by
      intro k
      change ∫ y, g y ∂((lamS k).map OnePoint.some) = ∫ x, f x ∂(lamS k)
      rw [integral_map hcoe_meas.aemeasurable g.continuous.aestronglyMeasurable]
      rfl
    have hrhs : ∫ y, g y ∂μ_inf = ∫ x, f x ∂lamStar := by
      have hsplit : (Set.univ : Set (OnePoint E4)) = Set.range OnePoint.some ∪ {OnePoint.infty} := by
        ext y; cases y with | infty => simp | coe x => simp
      have hdisj : Disjoint (Set.range (OnePoint.some : E4 → OnePoint E4)) {OnePoint.infty} := by
        rw [Set.disjoint_singleton_right]; rintro ⟨x, hx⟩; exact OnePoint.coe_ne_infty x hx
      have hint_g : Integrable (g : OnePoint E4 → ℝ) (μ_inf : Measure (OnePoint E4)) :=
        g.integrable (μ := (μ_inf : Measure (OnePoint E4)))
      change ∫ y, g y ∂(μ_inf : Measure (OnePoint E4)) = ∫ x, f x ∂lamStar
      rw [← setIntegral_univ, hsplit,
        setIntegral_union hdisj (measurableSet_singleton _) hint_g.integrableOn hint_g.integrableOn]
      have hinf0 : ∫ y in ({OnePoint.infty} : Set (OnePoint E4)), g y ∂(μ_inf : Measure (OnePoint E4)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
        rw [Set.mem_singleton_iff.mp hy]; rfl
      rw [hinf0, add_zero]
      have hmp : MeasurePreserving (OnePoint.some : E4 → OnePoint E4) lamStar
          ((μ_inf : Measure (OnePoint E4)).restrict (Set.range OnePoint.some)) := by
        refine ⟨hcoe_meas, ?_⟩
        ext S hS
        rw [Measure.map_apply hcoe_meas hS, Measure.restrict_apply hS]
        dsimp only [lamStar]
        rw [Measure.comap_apply _ hemb.injective (fun s hs => hemb.measurableSet_image.mpr hs) _ (hcoe_meas hS)]
        congr 1
        ext y
        cases y with
        | infty => simp
        | coe x => simp
      have hcomp := hmp.integral_comp hemb (g : OnePoint E4 → ℝ)
      simpa [g, extendZeroOnePoint, OnePoint.continuousMapMk] using hcomp.symm
    simpa only [hlhs, hrhs] using ht
  -- Helper: Gaussian decay tends to 0 at `cocompact E4`
  have hgauss_c0 : ∀ (R : ℝ), 0 < R →
      Tendsto (fun x : E4 => Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) (cocompact E4) (𝓝 0) := by
    intro R hR
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (Real.sqrt (max 0 (R ^ 2 * Real.log (1 / ε) / Real.pi)))
    refine Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : E4) (M : ℝ), isCompact_closedBall 0 _, ?_⟩
    intro x hx
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    change dist (Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)]
    have hlog : Real.log (1 / ε) < Real.pi * ‖x‖ ^ 2 / R ^ 2 := by
      have hsq : max 0 (R ^ 2 * Real.log (1 / ε) / Real.pi) < (M : ℝ) ^ 2 := by
        have hnn : 0 ≤ max 0 (R ^ 2 * Real.log (1 / ε) / Real.pi) := le_max_left _ _
        calc max 0 (R ^ 2 * Real.log (1 / ε) / Real.pi)
            = Real.sqrt (max 0 (R ^ 2 * Real.log (1 / ε) / Real.pi)) ^ 2 := (Real.sq_sqrt hnn).symm
          _ < (M : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg (max 0 (R ^ 2 * Real.log (1 / ε) / Real.pi))]
      have hgt : R ^ 2 * Real.log (1 / ε) / Real.pi < ‖x‖ ^ 2 := by
        have : (M : ℝ) ^ 2 < ‖x‖ ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
        linarith [le_max_right 0 (R ^ 2 * Real.log (1 / ε) / Real.pi)]
      rw [div_lt_iff₀ Real.pi_pos] at hgt
      rw [lt_div_iff₀ (sq_pos_of_pos hR)]
      linarith
    have hexp_lt : Real.exp (-(Real.pi * ‖x‖ ^ 2 / R ^ 2)) < Real.exp (-Real.log (1 / ε)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hrew : -Real.pi * ‖x‖ ^ 2 / R ^ 2 = -(Real.pi * ‖x‖ ^ 2 / R ^ 2) := by ring
    rw [hrew]
    have hinv : Real.exp (-Real.log (1 / ε)) = ε := by
      rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    linarith
  -- Evenness of `lamStar` via `FiniteMeasure E4` (`T2Space`)
  have hlamStar_even : lamStar.map (fun x : E4 => -x) = lamStar := by
    let fm1 : FiniteMeasure E4 := ⟨lamStar.map (fun x : E4 => -x), Measure.isFiniteMeasure_map lamStar _⟩
    let fm2 : FiniteMeasure E4 := ⟨lamStar, hlamStar_fin⟩
    suffices hfm : fm1 = fm2 from congrArg Subtype.val hfm
    have htend_const : Tendsto (fun _ : ℕ => fm1) atTop (𝓝 fm2) := by
      rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      have heq_int : ∫ x, f x ∂fm1 = ∫ x, f x ∂fm2 := by
        change ∫ x, f x ∂(lamStar.map (fun x : E4 => -x)) = ∫ x, f x ∂lamStar
        rw [integral_map measurable_neg.aemeasurable f.continuous.aestronglyMeasurable]
        have hstep_n : ∀ n : ℕ,
            ∫ x : E4, f (-x) * Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) ∂lamStar =
            ∫ x : E4, f x * Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) ∂lamStar := by
          intro n
          set R : ℝ := (n : ℝ) + 1
          have hR : 0 < R := by positivity
          let gn : E4 → ℝ := fun x => f x * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)
          let gn_neg : E4 → ℝ := fun x => f (-x) * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)
          have hgn_cont : Continuous gn :=
            f.continuous.mul (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).div_const _))
          have hgn_neg_cont : Continuous gn_neg :=
            (f.continuous.comp continuous_neg).mul
              (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).div_const _))
          have hgn_c0 : Tendsto gn (cocompact E4) (𝓝 0) := by
            refine squeeze_zero_norm (a := fun x => ‖f‖ * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2))
              (fun x => ?_) (by simpa using (hgauss_c0 R hR).const_mul ‖f‖)
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (Real.exp_pos _).le
          have hgn_neg_c0 : Tendsto gn_neg (cocompact E4) (𝓝 0) := by
            refine squeeze_zero_norm (a := fun x => ‖f‖ * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2))
              (fun x => ?_) (by simpa using (hgauss_c0 R hR).const_mul ‖f‖)
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm (-x)) (Real.exp_pos _).le
          have heq_k : ∀ k : ℕ, ∫ x, gn_neg x ∂(lamS k) = ∫ x, gn x ∂(lamS k) := by
            intro k
            have hmp : MeasurePreserving (fun x : E4 => -x) (lamS k) (lamS k) :=
              ⟨measurable_neg, (hlam_ep k).2⟩
            have hcomp := hmp.integral_comp (Homeomorph.neg E4).measurableEmbedding gn
            simpa only [gn, gn_neg, Function.comp_apply, norm_neg] using hcomp
          have ht1 := hvague gn_neg hgn_neg_cont hgn_neg_c0
          have ht2 := hvague gn hgn_cont hgn_c0
          simp_rw [heq_k] at ht1
          exact tendsto_nhds_unique ht1 ht2
        have hlim_neg : Tendsto (fun n : ℕ => ∫ x : E4,
            f (-x) * Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) ∂lamStar)
            atTop (𝓝 (∫ x : E4, f (-x) ∂lamStar)) := by
          refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) ?_ (integrable_const _) ?_ ?_
          · intro n
            exact ((f.continuous.comp continuous_neg).mul
              (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).div_const _))).aestronglyMeasurable
          · intro n
            refine ae_of_all _ fun x => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have he1 : Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg ‖x‖]) (sq_nonneg _))
            exact (mul_le_of_le_one_right (abs_nonneg _) he1).trans (f.norm_coe_le_norm (-x))
          · refine ae_of_all _ fun x => ?_
            have harg : Tendsto (fun n : ℕ => -Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
              have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
                tendsto_one_div_add_atTop_nhds_zero_nat
              have h2 := (tendsto_const_nhds (x := -Real.pi * ‖x‖ ^ 2)).mul (h1.mul h1)
              have h3 : (fun n : ℕ => -Real.pi * ‖x‖ ^ 2 * (1 / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)))) =
                  fun n : ℕ => -Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2 := by
                ext n; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
                field_simp [hne]
              rw [h3, mul_zero, mul_zero] at h2; exact h2
            have hexp : Tendsto (fun n : ℕ => Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2)) atTop (𝓝 1) := by
              have h := (Real.continuous_exp.tendsto 0).comp harg
              simpa only [Function.comp_def, Real.exp_zero] using h
            simpa only [mul_one] using tendsto_const_nhds.mul hexp
        have hlim_pos : Tendsto (fun n : ℕ => ∫ x : E4,
            f x * Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) ∂lamStar)
            atTop (𝓝 (∫ x : E4, f x ∂lamStar)) := by
          refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) ?_ (integrable_const _) ?_ ?_
          · intro n
            exact (f.continuous.mul
              (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).div_const _))).aestronglyMeasurable
          · intro n
            refine ae_of_all _ fun x => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have he1 : Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg ‖x‖]) (sq_nonneg _))
            exact (mul_le_of_le_one_right (abs_nonneg _) he1).trans (f.norm_coe_le_norm x)
          · refine ae_of_all _ fun x => ?_
            have harg : Tendsto (fun n : ℕ => -Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
              have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
                tendsto_one_div_add_atTop_nhds_zero_nat
              have h2 := (tendsto_const_nhds (x := -Real.pi * ‖x‖ ^ 2)).mul (h1.mul h1)
              have h3 : (fun n : ℕ => -Real.pi * ‖x‖ ^ 2 * (1 / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)))) =
                  fun n : ℕ => -Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2 := by
                ext n; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
                field_simp [hne]
              rw [h3, mul_zero, mul_zero] at h2; exact h2
            have hexp : Tendsto (fun n : ℕ => Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2)) atTop (𝓝 1) := by
              have h := (Real.continuous_exp.tendsto 0).comp harg
              simpa only [Function.comp_def, Real.exp_zero] using h
            simpa only [mul_one] using tendsto_const_nhds.mul hexp
        simp_rw [hstep_n] at hlim_neg
        exact tendsto_nhds_unique hlim_neg hlim_pos
      simpa only [heq_int] using tendsto_const_nhds
    exact tendsto_const_nhds_iff.mp htend_const
  -- Step A: `fourierCos lamStar ξ ≥ -1/3` for all `ξ`
  have hfc_star_ge : ∀ ξ : E4, -(1 / 3 : ℝ) ≤ fourierCos lamStar ξ := by
    intro ξ
    have hstep : ∀ n : ℕ, -(1 / 3 : ℝ) ≤
        ∫ x : E4, Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) *
          Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) ∂lamStar := by
      intro n
      set R : ℝ := (n : ℝ) + 1
      have hR : 0 < R := by positivity
      let fn : E4 → ℝ := fun x => Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) * Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ)
      have hfn_cont : Continuous fn :=
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).div_const _)).mul
          (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id)))
      have hfn_c0 : Tendsto fn (cocompact E4) (𝓝 0) := by
        refine squeeze_zero_norm (a := fun x => Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) (fun x => ?_) (hgauss_c0 R hR)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
      have hge_k : ∀ k : ℕ, -(1 / 3 : ℝ) ≤ ∫ x, fn x ∂(lamS k) := fun k => by
        have := (hlam_ep k).1
        exact damped_fourierCos_ge_neg_one_third (hlam_adm k) hR ξ
      exact ge_of_tendsto (hvague fn hfn_cont hfn_c0) (Eventually.of_forall hge_k)
    have hlim : Tendsto (fun n : ℕ => ∫ x : E4,
        Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) *
          Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) ∂lamStar) atTop (𝓝 (fourierCos lamStar ξ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
      · intro n
        exact ((Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).div_const _)).mul
          (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id)))).aestronglyMeasurable
      · intro n
        refine ae_of_all _ fun x => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have he1 : Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg ‖x‖]) (sq_nonneg _))
        exact mul_le_one₀ he1 (abs_nonneg _) (Real.abs_cos_le_one _)
      · refine ae_of_all _ fun x => ?_
        have harg : Tendsto (fun n : ℕ => -Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have h2 := (tendsto_const_nhds (x := -Real.pi * ‖x‖ ^ 2)).mul (h1.mul h1)
          have h3 : (fun n : ℕ => -Real.pi * ‖x‖ ^ 2 * (1 / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)))) =
              fun n : ℕ => -Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2 := by
            ext n; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]
          rw [h3, mul_zero, mul_zero] at h2; exact h2
        have hexp : Tendsto (fun n : ℕ => Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2)) atTop (𝓝 1) := by
          have h := (Real.continuous_exp.tendsto 0).comp harg
          simpa only [Function.comp_def, Real.exp_zero] using h
        simpa only [one_mul] using hexp.mul tendsto_const_nhds
    exact ge_of_tendsto hlim (Eventually.of_forall hstep)
  -- Step B: Cost inequality `(1/4) κ.real univ + (3/4) ∫ fourierCos κ dlamStar ≤ costI κ`
  have hcost_star : (1 / 4 : ℝ) * κ.real Set.univ + (3 / 4 : ℝ) * ∫ x, fourierCos κ x ∂lamStar ≤ costI κ := by
    have hstep : ∀ n : ℕ,
        (1 / 4 : ℝ) * κ.real Set.univ + (3 / 4 : ℝ) *
          ∫ x : E4, (max 0 (fourierCos κ x) * Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) -
            kappaHatNeg κ x) ∂lamStar ≤ costI κ := by
      intro n
      set R : ℝ := (n : ℝ) + 1
      have hR : 0 < R := by positivity
      let hn : E4 → ℝ := fun x =>
        max 0 (fourierCos κ x) * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) - kappaHatNeg κ x
      have hhn_cont : Continuous hn :=
        ((continuous_const.max fourierCos_continuous).mul
          (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).div_const _))).sub
          (continuous_const.max fourierCos_continuous.neg)
      have hhn_c0 : Tendsto hn (cocompact E4) (𝓝 0) := by
        have hpos_c0 : Tendsto (fun x : E4 => max 0 (fourierCos κ x) * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2))
            (cocompact E4) (𝓝 0) := by
          refine squeeze_zero_norm (a := fun x => κ.real Set.univ * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2))
            (fun x => ?_) (by simpa using (hgauss_c0 R hR).const_mul (κ.real Set.univ))
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_left _ _), abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine max_le ENNReal.toReal_nonneg ?_
          rw [fourierCos]
          have hcos_int : Integrable (fun ξ : E4 => Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)) κ :=
            Integrable.of_bound
              (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable
              1 (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
          calc ∫ ξ, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ∂κ
              ≤ ∫ _ξ, (1 : ℝ) ∂κ := integral_mono hcos_int (integrable_const 1) fun _ => Real.cos_le_one _
            _ = κ.real Set.univ := by simp
        have hsub := hpos_c0.sub htend
        simpa only [sub_zero] using hsub
      have hle_k : ∀ k : ℕ, (1 / 4 : ℝ) * κ.real Set.univ + (3 / 4 : ℝ) * ∫ x, hn x ∂(lamS k) ≤
          ∫ ξ, weightOf (lamS k) ξ ∂κ := by
        intro k
        have := (hlam_ep k).1
        rw [integral_weightOf_eq κ (lamS k)]
        have hpt : ∀ x : E4, hn x ≤ fourierCos κ x := by
          intro x
          have he1 : Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg ‖x‖]) (sq_nonneg _))
          have hsplit : fourierCos κ x = max 0 (fourierCos κ x) - kappaHatNeg κ x := by
            unfold kappaHatNeg
            by_cases h : 0 ≤ fourierCos κ x
            · rw [max_eq_right h, max_eq_left (by linarith)]; ring
            · rw [max_eq_left (le_of_not_ge h), max_eq_right (by linarith)]; ring
          dsimp only [hn]
          have h1 : max 0 (fourierCos κ x) * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) ≤ max 0 (fourierCos κ x) :=
            mul_le_of_le_one_right (le_max_left _ _) he1
          linarith
        have hint_hn : Integrable hn (lamS k) := by
          refine Integrable.of_bound hhn_cont.aestronglyMeasurable (2 * κ.real Set.univ) (ae_of_all _ fun x => ?_)
          have hfc_bd : |fourierCos κ x| ≤ κ.real Set.univ := by
            rw [fourierCos]
            calc |∫ ξ, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ∂κ|
                ≤ ∫ ξ, |Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)| ∂κ := abs_integral_le_integral_abs
              _ ≤ ∫ _ξ, (1 : ℝ) ∂κ := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                  (integrable_const 1) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
              _ = κ.real Set.univ := by simp
          have hpos_bd : 0 ≤ max 0 (fourierCos κ x) ∧ max 0 (fourierCos κ x) ≤ κ.real Set.univ :=
            ⟨le_max_left _ _, max_le ENNReal.toReal_nonneg (abs_le.mp hfc_bd).2⟩
          have hneg_bd : 0 ≤ kappaHatNeg κ x ∧ kappaHatNeg κ x ≤ κ.real Set.univ :=
            ⟨le_max_left _ _, max_le ENNReal.toReal_nonneg (by linarith [(abs_le.mp hfc_bd).1])⟩
          have he1 : 0 ≤ Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) ∧ Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) ≤ 1 :=
            ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg ‖x‖]) (sq_nonneg _))⟩
          rw [Real.norm_eq_abs, abs_le]; dsimp only [hn]
          constructor <;> nlinarith
        have hint_fc : Integrable (fourierCos κ) (lamS k) :=
          Integrable.of_bound fourierCos_continuous.aestronglyMeasurable (κ.real Set.univ) (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, fourierCos]
            calc |∫ ξ, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ∂κ|
                ≤ ∫ ξ, |Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)| ∂κ := abs_integral_le_integral_abs
              _ ≤ ∫ _ξ, (1 : ℝ) ∂κ := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                  (integrable_const 1) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
              _ = κ.real Set.univ := by simp)
        linarith [integral_mono hint_hn hint_fc hpt]
      have ht_lhs : Tendsto (fun k : ℕ => (1 / 4 : ℝ) * κ.real Set.univ + (3 / 4 : ℝ) * ∫ x, hn x ∂(lamS k))
          F (𝓝 ((1 / 4 : ℝ) * κ.real Set.univ + (3 / 4 : ℝ) * ∫ x, hn x ∂lamStar)) :=
        tendsto_const_nhds.add ((hvague hn hhn_cont hhn_c0).const_mul (3 / 4 : ℝ))
      exact le_of_tendsto_of_tendsto ht_lhs hF_tend_cost (Eventually.of_forall hle_k)
    have hlim : Tendsto (fun n : ℕ =>
        (1 / 4 : ℝ) * κ.real Set.univ + (3 / 4 : ℝ) *
          ∫ x : E4, (max 0 (fourierCos κ x) * Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) -
            kappaHatNeg κ x) ∂lamStar)
        atTop (𝓝 ((1 / 4 : ℝ) * κ.real Set.univ + (3 / 4 : ℝ) * ∫ x, fourierCos κ x ∂lamStar)) := by
      refine tendsto_const_nhds.add (Tendsto.const_mul (3 / 4 : ℝ) ?_)
      refine tendsto_integral_of_dominated_convergence (fun _ => 2 * κ.real Set.univ) ?_ (integrable_const _) ?_ ?_
      · intro n
        exact (((continuous_const.max fourierCos_continuous).mul
          (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).div_const _))).sub
          (continuous_const.max fourierCos_continuous.neg)).aestronglyMeasurable
      · intro n
        refine ae_of_all _ fun x => ?_
        have hfc_bd : |fourierCos κ x| ≤ κ.real Set.univ := by
          rw [fourierCos]
          calc |∫ ξ, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ∂κ|
              ≤ ∫ ξ, |Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)| ∂κ := abs_integral_le_integral_abs
            _ ≤ ∫ _ξ, (1 : ℝ) ∂κ := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                (integrable_const 1) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
            _ = κ.real Set.univ := by simp
        have hpos_bd : 0 ≤ max 0 (fourierCos κ x) ∧ max 0 (fourierCos κ x) ≤ κ.real Set.univ :=
          ⟨le_max_left _ _, max_le ENNReal.toReal_nonneg (abs_le.mp hfc_bd).2⟩
        have hneg_bd : 0 ≤ kappaHatNeg κ x ∧ kappaHatNeg κ x ≤ κ.real Set.univ :=
          ⟨le_max_left _ _, max_le ENNReal.toReal_nonneg (by linarith [(abs_le.mp hfc_bd).1])⟩
        have he1 : 0 ≤ Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) ∧
            Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) ≤ 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg ‖x‖]) (sq_nonneg _))⟩
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith
      · refine ae_of_all _ fun x => ?_
        have harg : Tendsto (fun n : ℕ => -Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have h2 := (tendsto_const_nhds (x := -Real.pi * ‖x‖ ^ 2)).mul (h1.mul h1)
          have h3 : (fun n : ℕ => -Real.pi * ‖x‖ ^ 2 * (1 / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)))) =
              fun n : ℕ => -Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2 := by
            ext n; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]
          rw [h3, mul_zero, mul_zero] at h2; exact h2
        have hexp : Tendsto (fun n : ℕ => Real.exp (-Real.pi * ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2)) atTop (𝓝 1) := by
          have h := (Real.continuous_exp.tendsto 0).comp harg
          simpa only [Function.comp_def, Real.exp_zero] using h
        have hsplit : max 0 (fourierCos κ x) * 1 - kappaHatNeg κ x = fourierCos κ x := by
          unfold kappaHatNeg
          by_cases h : 0 ≤ fourierCos κ x
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
          · rw [max_eq_left (le_of_not_ge h), max_eq_right (by linarith)]; ring
        have hcomb := (tendsto_const_nhds (x := max 0 (fourierCos κ x)).mul hexp).sub
          (tendsto_const_nhds (x := kappaHatNeg κ x))
        rwa [hsplit] at hcomb
    exact le_of_tendsto hlim (Eventually.of_forall hstep)
  -- Step C: Fill missing mass with `ν` from `exists_bump_measure β hβ`
  obtain ⟨ν, hν_ep, _, hν_nn, hν_zero⟩ := exists_bump_measure β hβ
  have := hν_ep.1
  set c : ℝ := 1 - lamStar.real Set.univ
  have hc_nn : 0 ≤ c := by
    have hle1 : lamStar.real Set.univ ≤ 1 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hlamStar_univ)
    linarith
  let lam : Measure E4 := lamStar + ENNReal.ofReal c • ν
  have hprob : IsProbabilityMeasure lam := by
    constructor
    simp only [lam, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    have h1 : lamStar Set.univ = ENNReal.ofReal (lamStar.real Set.univ) :=
      (ENNReal.ofReal_toReal (measure_ne_top lamStar Set.univ)).symm
    have hnn_ls : 0 ≤ lamStar.real Set.univ := ENNReal.toReal_nonneg
    rw [h1, ← ENNReal.ofReal_add hnn_ls hc_nn]
    simp [c]
  have heven : lam.map (fun x : E4 => -x) = lam := by
    ext S hS
    rw [Measure.map_apply measurable_neg hS]
    simp only [lam, add_apply, smul_apply, smul_eq_mul]
    rw [← Measure.map_apply measurable_neg hS, ← Measure.map_apply measurable_neg hS,
      hlamStar_even, hν_ep.2]
  have hfc_lam : ∀ ξ : E4, fourierCos lam ξ = fourierCos lamStar ξ + c * fourierCos ν ξ := by
    intro ξ
    rw [fourierCos]
    dsimp only [lam]
    have hint1 : Integrable (fun x : E4 => Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ)) lamStar :=
      Integrable.of_bound
        (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable
        1 (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hint2 : Integrable (fun x : E4 => Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ)) (ENNReal.ofReal c • ν) :=
      (Integrable.of_bound
        (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable
        1 (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hint1 hint2, integral_smul_measure, ENNReal.toReal_ofReal hc_nn, smul_eq_mul]
    rfl
  have hadm : Admissible (weightOf lam) := by
    refine ⟨fun ξ => ?_, lam, ⟨hprob, heven⟩, fun _ => rfl⟩
    rw [weightOf, hfc_lam ξ]
    linarith [hfc_star_ge ξ, mul_nonneg hc_nn (hν_nn ξ)]
  have hcost_eq : ∫ ξ, weightOf lam ξ ∂κ = costI κ := by
    apply le_antisymm
    · rw [integral_weightOf_eq κ lam]
      have hν_zero_int : ∫ x : E4, fourierCos κ x ∂ν = 0 := by
        rw [← integral_fourierCos_swap]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_iff.mpr hsupp_beta] with ξ hξ
        exact hν_zero ξ (by simpa using hξ)
      have hfc_int1 : Integrable (fourierCos κ) lamStar :=
        Integrable.of_bound fourierCos_continuous.aestronglyMeasurable (κ.real Set.univ) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, fourierCos]
          calc |∫ ξ, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ∂κ|
              ≤ ∫ ξ, |Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)| ∂κ := abs_integral_le_integral_abs
            _ ≤ ∫ _ξ, (1 : ℝ) ∂κ := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                (integrable_const 1) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
            _ = κ.real Set.univ := by simp)
      have hfc_int2 : Integrable (fourierCos κ) (ENNReal.ofReal c • ν) :=
        (Integrable.of_bound fourierCos_continuous.aestronglyMeasurable (κ.real Set.univ) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, fourierCos]
          calc |∫ ξ, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) ∂κ|
              ≤ ∫ ξ, |Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)| ∂κ := abs_integral_le_integral_abs
            _ ≤ ∫ _ξ, (1 : ℝ) ∂κ := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                (integrable_const 1) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
            _ = κ.real Set.univ := by simp)).smul_measure ENNReal.ofReal_ne_top
      dsimp only [lam]
      rw [integral_add_measure hfc_int1 hfc_int2, integral_smul_measure, hν_zero_int, smul_zero, add_zero]
      exact hcost_star
    · exact costI_le_of_admissible κ hadm
  exact ⟨lam, ⟨hprob, heven⟩, hadm, hcost_eq⟩

theorem section2_proposition_proof (β : ℝ) (hβ : 0 < β) (κ : Measure E4) [IsFiniteMeasure κ]
    (hsupp : κ {ξ : E4 | β ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ √2}ᶜ = 0) :
    (∀ N : ℕ, 2 ≤ N →
      (∃ M : Matrix (GridIdx N) (GridIdx N) ℝ, FeasibleMat N M ∧ matrixObjective N κ M = costIN N κ) ∧
      costI κ ≤ costIN N κ) ∧
    Tendsto (fun N : ℕ => costIN N κ) atTop (𝓝 (costI κ)) ∧
    (∀ (N : ℕ) (lam : Measure E4), 2 ≤ N → IsEvenProb lam → Admissible (weightOf lam) →
      Integrable (fun x : E4 => ‖x‖ ^ 2) lam →
      costIN N κ ≤ (∫ ξ, weightOf lam ξ ∂κ) +
        (3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) *
          (1 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂lam) * κ.real Set.univ) ∧
    (Tendsto (kappaHatNeg κ) (cocompact E4) (𝓝 0) →
      (∃ lam : Measure E4, IsOptimizer κ lam) ∧
      (costI κ = 0 ↔
        ∃ h : E4 → ℝ, Admissible h ∧
          ∀ ξ : E4, (∀ U : Set E4, IsOpen U → ξ ∈ U → κ U ≠ 0) → h ξ = 0)) := by
  have hsupp_sqrt2 : κ {ξ : E4 | ‖ξ‖ ≤ √2}ᶜ = 0 :=
    measure_mono_null (fun ξ hξ => by simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hξ ⊢; intro h; exact hξ h.2) hsupp
  refine ⟨fun N hN => ⟨exists_matrix_min N κ, costI_le_costIN N (by omega) κ⟩,
    tendsto_costIN hsupp_sqrt2,
    fun N lam hN hep hadm hsq => costIN_le_of_second_moment hsupp_sqrt2 hN hep hadm hsq,
    fun htend => ?_⟩
  obtain ⟨lam_opt, hopt⟩ := exists_optimizer_of_tendsto_zero hβ hsupp htend
  refine ⟨⟨lam_opt, hopt⟩, ?_⟩
  constructor
  · intro h0
    refine ⟨weightOf lam_opt, hopt.2.1, fun ξ hξ => ?_⟩
    by_contra hne
    have hpos : 0 < weightOf lam_opt ξ := lt_of_le_of_ne (hopt.2.1.1 ξ) (Ne.symm hne)
    have hcont : Continuous (weightOf lam_opt) := admissible_continuous hopt.2.1
    let U : Set E4 := {y : E4 | weightOf lam_opt ξ / 2 < weightOf lam_opt y}
    have hU_open : IsOpen U := isOpen_lt continuous_const hcont
    have hξU : ξ ∈ U := by change weightOf lam_opt ξ / 2 < weightOf lam_opt ξ; linarith
    have hκU : κ U ≠ 0 := hξ U hU_open hξU
    have hκU_pos : 0 < κ.real U := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨pos_iff_ne_zero.mpr hκU, measure_lt_top κ U⟩
    have hint_w : Integrable (weightOf lam_opt) κ :=
      Integrable.of_bound hcont.aestronglyMeasurable 1
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hopt.2.1.1 y)]; exact admissible_le_one hopt.2.1 y)
    have hint_pos : 0 < ∫ y, weightOf lam_opt y ∂κ := by
      have hge1 : ∫ y in U, weightOf lam_opt y ∂κ ≤ ∫ y, weightOf lam_opt y ∂κ :=
        setIntegral_le_integral hint_w (ae_of_all _ hopt.2.1.1)
      have hge2 : (weightOf lam_opt ξ / 2) * κ.real U ≤ ∫ y in U, weightOf lam_opt y ∂κ := by
        calc (weightOf lam_opt ξ / 2) * κ.real U
            = ∫ _y in U, (weightOf lam_opt ξ / 2) ∂κ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ y in U, weightOf lam_opt y ∂κ := by
              refine setIntegral_mono_on (integrableOn_const (hs := (measure_lt_top κ U).ne))
                hint_w.integrableOn hU_open.measurableSet fun y hy => le_of_lt hy
      have hprod_pos : 0 < (weightOf lam_opt ξ / 2) * κ.real U := by positivity
      linarith
    linarith [hopt.2.2]
  · rintro ⟨h, hadm, hzero⟩
    have hge : 0 ≤ costI κ := by
      apply Real.sInf_nonneg
      rintro v ⟨h', hh', rfl⟩
      exact integral_nonneg hh'.1
    have hle : costI κ ≤ 0 := by
      refine (costI_le_of_admissible κ hadm).trans ?_
      have hsupp_zero : ∫ ξ, h ξ ∂κ = 0 := by
        -- Complement of topological support is a countable union of open null sets (since E4 is second countable!)
        let S : Set E4 := {ξ : E4 | ∀ U : Set E4, IsOpen U → ξ ∈ U → κ U ≠ 0}
        have hSc_open : ∀ ξ ∈ Sᶜ, ∃ U : Set E4, IsOpen U ∧ ξ ∈ U ∧ κ U = 0 := by
          intro ξ hξ
          simp only [S, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_not] at hξ
          rcases hξ with ⟨U, hUo, hξU, hκ0⟩
          exact ⟨U, hUo, hξU, hκ0⟩
        have hSc_null : κ Sᶜ = 0 := by
          obtain ⟨t, ht_count, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
            (fun (U : {U : Set E4 // IsOpen U ∧ κ U = 0}) => U.1) (fun U => U.2.1)
          have hsub' : Sᶜ ⊆ ⋃ U ∈ t, (U : Set E4) := by
            intro ξ hξ
            obtain ⟨U, hUo, hξU, hκ0⟩ := hSc_open ξ hξ
            have hmem : ξ ∈ ⋃ (V : {V : Set E4 // IsOpen V ∧ κ V = 0}), V.1 :=
              Set.mem_iUnion.mpr ⟨⟨U, hUo, hκ0⟩, hξU⟩
            rwa [← ht_cov] at hmem
          refine measure_mono_null hsub' ?_
          exact (measure_biUnion_null_iff ht_count).mpr fun U _ => U.2.2
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_iff.mpr hSc_null] with ξ hξ
        exact hzero ξ (by simpa [S] using hξ)
      linarith
    linarith

end CheckerboardWeights
