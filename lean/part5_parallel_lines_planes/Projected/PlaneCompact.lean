-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Definitions
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Compactness of planar reciprocal bases
Version 1.00. Minimize the sum of squared lengths while preserving area and integer span.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality Filter
open scoped InnerProductSpace Matrix Topology

set_option autoImplicit false

theorem area_continuous : Continuous area := by
  unfold area
  fun_prop

private theorem area_eq_sqrt_det (a : Pair) : area a = Real.sqrt (Matrix.gram ℝ a).det := by
  rw [Matrix.det_fin_two]
  simp [area, Matrix.gram_apply, real_inner_comm (a 0) (a 1), pow_two]

theorem area_pos_iff {a : Pair} : 0 < area a ↔ LinearIndependent ℝ a := by
  rw [area_eq_sqrt_det, Real.sqrt_pos]
  exact ⟨fun h => Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ) h.ne',
    fun h => (Matrix.posDef_gram_iff_linearIndependent.mpr h).det_pos⟩

theorem mem_range_shift₂ (a : Pair) (i : Fin 2) : a i ∈ Set.range (shift₂ a) := by
  fin_cases i
  · exact ⟨(1, 0), by simp [shift₂]⟩
  · exact ⟨(0, 1), by simp [shift₂]⟩

theorem shift₂_ne_zero {a : Pair} (hi : LinearIndependent ℝ a) {m : Label} (hm : m ≠ 0) :
    shift₂ a m ≠ 0 := by
  intro he
  have hz := Fintype.linearIndependent_iff.mp hi ![(m.1 : ℝ), (m.2 : ℝ)]
    (by simpa [Fin.sum_univ_two, shift₂] using he)
  apply hm
  exact Prod.ext (by simpa using hz 0) (by simpa using hz 1)

namespace PlanePair

private def Same (a b : Pair) : Prop :=
  area b = area a ∧ Set.range (shift₂ b) = Set.range (shift₂ a)

private theorem Same.trans {a b c : Pair} (h : Same a b) (k : Same b c) : Same a c :=
  ⟨k.1.trans h.1, k.2.trans h.2⟩

private def cost (b : Pair) : ℝ := ‖b 0‖ ^ 2 + ‖b 1‖ ^ 2

private def Minimal (b : Pair) : Prop := ∀ c, Same b c → cost b ≤ cost c

-- A finite cover with centers in the lattice already contains every point as a center.
private theorem finite_ball {a : Pair} {δ : ℝ} (hd : 0 < δ)
    (hs : ∀ m : Label, m ≠ 0 → δ ≤ ‖shift₂ a m‖) (R : ℝ) :
    (Set.range (shift₂ a) ∩ Metric.closedBall 0 R).Finite := by
  have ht : TotallyBounded (Set.range (shift₂ a) ∩ Metric.closedBall 0 R) :=
    (isCompact_closedBall (0 : E4) R).totallyBounded.subset Set.inter_subset_right
  obtain ⟨t, hsub, hfin, hcov⟩ := Metric.finite_approx_of_totallyBounded ht δ hd
  apply hfin.subset
  rintro _ ⟨⟨m, rfl⟩, hm⟩
  obtain ⟨x, hx, hball⟩ := Set.mem_iUnion₂.mp (hcov ⟨⟨m, rfl⟩, hm⟩)
  obtain ⟨n, rfl⟩ := (hsub hx).1
  suffices m = n by rwa [this]
  by_contra hne
  have he : shift₂ a (m - n) = shift₂ a m - shift₂ a n := by
    simp only [shift₂, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, sub_smul]
    abel
  rw [Metric.mem_ball, dist_eq_norm, ← he] at hball
  exact hball.not_ge (hs _ (sub_ne_zero.mpr hne))

private theorem minimize {a : Pair} {δ : ℝ} (hd : 0 < δ)
    (hs : ∀ m : Label, m ≠ 0 → δ ≤ ‖shift₂ a m‖) :
    ∃ b : Pair, Same a b ∧ Minimal b := by
  let S := {b : Pair | Same a b ∧ cost b ≤ cost a}
  have hS : S.Finite := by
    refine (Set.Finite.pi' fun _ : Fin 2 => finite_ball hd hs (Real.sqrt (cost a))).subset ?_
    intro b hb i
    refine ⟨hb.1.2 ▸ mem_range_shift₂ b i, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ hb.2
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨b, hb, hmin⟩ := Set.exists_min_image S cost hS ⟨a, ⟨rfl, rfl⟩, le_rfl⟩
  refine ⟨b, hb.1, fun c hc => ?_⟩
  rcases le_total (cost c) (cost a) with h | h
  · exact hmin c ⟨hb.1.trans hc, h⟩
  · exact hb.2.trans h

private theorem shear (b : Pair) (k : ℤ) :
    Same b ![b 0 + (k : ℝ) • b 1, b 1] := by
  constructor
  · simp only [area, Matrix.cons_val_zero, Matrix.cons_val_one, norm_add_sq_real,
      inner_add_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  · apply Set.Subset.antisymm
    · rintro _ ⟨⟨m, n⟩, rfl⟩
      refine ⟨(m, n + m * k), ?_⟩
      simp only [shift₂, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add, Int.cast_mul,
        add_smul, smul_add, mul_smul]
      abel
    · rintro _ ⟨⟨m, n⟩, rfl⟩
      refine ⟨(m, n - m * k), ?_⟩
      simp only [shift₂, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_mul,
        sub_smul, smul_add, mul_smul]
      abel

private theorem swap_minimal {b : Pair} (h : Minimal b) : Minimal ![b 1, b 0] := by
  have he : Same b ![b 1, b 0] := by
    constructor
    · simp [area, real_inner_comm (b 0) (b 1), mul_comm]
    · apply Set.Subset.antisymm <;> rintro _ ⟨⟨m, n⟩, rfl⟩ <;>
        exact ⟨(n, m), by simp [shift₂, add_comm]⟩
  intro c hc
  simpa [cost, add_comm] using h c (he.trans hc)

private theorem inner_bound {b : Pair} (h : Minimal b) :
    |⟪b 0, b 1⟫_ℝ| ≤ ‖b 1‖ ^ 2 / 2 := by
  have hp := h _ (shear b 1)
  have hm := h _ (shear b (-1))
  simp [cost, ← sub_eq_add_neg, norm_add_sq_real, norm_sub_sq_real] at hp hm
  exact abs_le.mpr ⟨by linarith only [hp], by linarith only [hm]⟩

end PlanePair

/-- A basis with the same lattice and area, reduced in both directions. -/
theorem exists_reduced_pair {a : Pair} {δ : ℝ} (hi : LinearIndependent ℝ a) (hd : 0 < δ)
    (hs : ∀ m : Label, m ≠ 0 → δ ≤ ‖shift₂ a m‖) :
    ∃ b : Pair, area b = area a ∧ Set.range (shift₂ b) = Set.range (shift₂ a) ∧
      (∀ i, δ ≤ ‖b i‖) ∧ |⟪b 0, b 1⟫_ℝ| ≤ ‖b 0‖ ^ 2 / 2 ∧
      |⟪b 0, b 1⟫_ℝ| ≤ ‖b 1‖ ^ 2 / 2 := by
  obtain ⟨b, he, hmin⟩ := PlanePair.minimize hd hs
  refine ⟨b, he.1, he.2, ?_, ?_, PlanePair.inner_bound hmin⟩
  · have hb : LinearIndependent ℝ b := area_pos_iff.mp (he.1.symm ▸ area_pos_iff.mpr hi)
    intro i
    have hmem := mem_range_shift₂ b i
    rw [he.2] at hmem
    obtain ⟨m, hm⟩ := hmem
    have hn : m ≠ 0 := by
      rintro rfl
      exact hb.ne_zero i (by rw [← hm]; simp [shift₂])
    exact hm ▸ hs m hn
  · rw [real_inner_comm]
    exact PlanePair.inner_bound (PlanePair.swap_minimal hmin)

/-- Multiplying the two shear bounds controls the off-diagonal Gram term. -/
theorem area_sq_of_reduced {b : Pair} (h₀ : |⟪b 0, b 1⟫_ℝ| ≤ ‖b 0‖ ^ 2 / 2)
    (h₁ : |⟪b 0, b 1⟫_ℝ| ≤ ‖b 1‖ ^ 2 / 2) :
    3 / 4 * (‖b 0‖ ^ 2 * ‖b 1‖ ^ 2) ≤ area b ^ 2 := by
  have h := mul_le_mul h₀ h₁ (abs_nonneg _) (by positivity)
  rw [← sq, sq_abs] at h
  have hp : 0 ≤ ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 := by positivity
  unfold area
  rw [Real.sq_sqrt (by linarith only [hp, h])]
  linarith only [h]

theorem area_sq_lower_of_min {a : Pair} {δ : ℝ} (hi : LinearIndependent ℝ a) (hd : 0 < δ)
    (hs : ∀ m : Label, m ≠ 0 → δ ≤ ‖shift₂ a m‖) : 3 / 4 * δ ^ 4 ≤ area a ^ 2 := by
  obtain ⟨b, he, _, hl, h₀, h₁⟩ := exists_reduced_pair hi hd hs
  rw [← he, show δ ^ 4 = δ ^ 2 * δ ^ 2 by ring]
  refine le_trans ?_ (area_sq_of_reduced h₀ h₁)
  gcongr <;> apply hl

/-- The planar lattice bound for unit minimum. -/
theorem area_sq_lower {a : Pair} (hi : LinearIndependent ℝ a)
    (hs : ∀ m : Label, m ≠ 0 → 1 ≤ ‖shift₂ a m‖) : 3 / 4 ≤ area a ^ 2 := by
  simpa using area_sq_lower_of_min hi zero_lt_one hs

private theorem bounded_pair {a : Pair} {δ C : ℝ} (hi : LinearIndependent ℝ a)
    (hc : area a ≤ C) (hd : 0 < δ) (hs : ∀ m : Label, m ≠ 0 → δ ≤ ‖shift₂ a m‖) :
    ∃ b : Pair, area b = area a ∧ Set.range (shift₂ b) = Set.range (shift₂ a) ∧
      ‖b‖ ≤ 2 * C / δ := by
  obtain ⟨b, he, hr, hl, h₀, h₁⟩ := exists_reduced_pair hi hd hs
  have hC := (area_pos_iff.mpr hi).trans_le hc
  have hprod : ‖b 0‖ * ‖b 1‖ ≤ 2 * C := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow]
    have h := area_sq_of_reduced h₀ h₁
    rw [he] at h
    linarith only [h, pow_le_pow_left₀ (area_pos_iff.mpr hi).le hc 2, sq_nonneg C]
  refine ⟨b, he, hr, (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  intro i
  apply (le_div_iff₀ hd).mpr
  fin_cases i
  · exact (mul_le_mul_of_nonneg_left (hl 1) (norm_nonneg _)).trans hprod
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (hl 0) (norm_nonneg _)).trans hprod

/-- Planar lattice compactness in four-space. The eventual lower bound is
uniform over all nonzero labels. Each new basis generates the original
lattice at the corresponding index of the subsequence. -/
theorem compactPairs (a : ℕ → Pair) (δ C : ℝ) (hd : 0 < δ)
    (hi : ∀ k, LinearIndependent ℝ (a k)) (hc : ∀ k, area (a k) ≤ C)
    (hs : ∀ᶠ k in atTop, ∀ m : Label, m ≠ 0 → δ ≤ ‖shift₂ (a k) m‖) :
    ∃ (s : ℕ → ℕ) (b : ℕ → Pair) (B : Pair),
      StrictMono s ∧ Tendsto b atTop (𝓝 B) ∧ LinearIndependent ℝ B ∧ 0 < area B ∧
      (∀ k, area (b k) = area (a (s k))) ∧
      ∀ k, Set.range (shift₂ (b k)) = Set.range (shift₂ (a (s k))) := by
  obtain ⟨r, hr, hmin⟩ := extraction_of_frequently_atTop hs.frequently
  choose d he hspan hbound using fun k => bounded_pair (hi (r k)) (hc (r k)) hd (hmin k)
  obtain ⟨B, _, t, ht, hlim⟩ :=
    (isCompact_closedBall (0 : Pair) (2 * C / δ)).tendsto_subseq (x := d)
      (fun k => by simpa [Metric.mem_closedBall] using hbound k)
  have hsq : 3 / 4 * δ ^ 4 ≤ area B ^ 2 := by
    apply ge_of_tendsto (((area_continuous.tendsto B).comp hlim).pow 2)
    refine Eventually.of_forall fun k => ?_
    change 3 / 4 * δ ^ 4 ≤ area (d (t k)) ^ 2
    rw [he]
    exact area_sq_lower_of_min (hi _) hd (hmin _)
  have hp : 0 < area B := by
    have hn : 0 ≤ area B := Real.sqrt_nonneg _
    have hpos : 0 < 3 / 4 * δ ^ 4 := by positivity
    nlinarith
  exact ⟨r ∘ t, d ∘ t, B, hr.comp ht, hlim, area_pos_iff.mp hp, hp,
    fun k => he (t k), fun k => hspan (t k)⟩

end Projected
