-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import D4GaussianOptimality.Foundation

@[expose] public section

noncomputable section

namespace Projected.Endpoints

set_option autoImplicit false

open scoped ComplexConjugate

universe u

variable {ι : Type u}

/-- The first phase sums agree up to sign between any two indices. -/
def SignedPhaseSums (a b : ι → ℂ) : Prop :=
  ∀ i j, a i + b i = a j + b j ∨ a i + b i = -(a j + b j)

/-- Equality of unordered pairs, including multiplicities. -/
def SamePhasePair (x y z w : ℂ) : Prop :=
  (x = z ∧ y = w) ∨ (x = w ∧ y = z)

variable {a b : ι → ℂ}

/-- An order-two character times a constant gives the required sign relation. -/
theorem signedPhaseSums_of_signs {ε : ι → ℂ} {c : ℂ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hs : ∀ i, a i + b i = c * ε i) :
    SignedPhaseSums a b := by
  intro i j
  rw [hs i, hs j]
  rcases hε i with hi | hi <;>
    rcases hε j with hj | hj <;>
    simp [hi, hj]

theorem phase_unit_ne_zero {x : ℂ} (hx : ‖x‖ = 1) : x ≠ 0 := by
  intro h
  rw [h, norm_zero] at hx
  exact zero_ne_one hx

theorem phase_mul_conj {x : ℂ} (hx : ‖x‖ = 1) :
    x * conj x = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx, one_pow,
    Complex.ofReal_one]

/-- The product of two unit phases is determined by their nonzero sum. -/
theorem phase_product_of_sum {x y : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x + y ≠ 0) :
    x * y = (x + y) / conj (x + y) := by
  have h : x * y * conj (x + y) = x + y := by
    rw [map_add]
    calc
      x * y * (conj x + conj y) =
          x * (y * conj y) + y * (x * conj x) := by ring
      _ = x + y := by
        rw [phase_mul_conj hy, phase_mul_conj hx, mul_one, mul_one]
  have hc : conj (x + y) ≠ 0 := by
    intro he
    rw [he, mul_zero] at h
    exact hne h.symm
  exact (eq_div_iff hc).2 h

/-- Equal nonzero sums of two unit phases determine the same unordered pair. -/
theorem phase_pair_of_sum {x y z w : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hs : x + y = z + w) (hne : z + w ≠ 0) :
    SamePhasePair x y z w := by
  have hxy : x + y ≠ 0 := fun h => hne (hs.symm.trans h)
  have hp : x * y = z * w := by
    rw [phase_product_of_sum hx hy hxy, phase_product_of_sum hz hw hne, hs]
  have hroot : (x - z) * (x - w) = 0 := by
    calc
      (x - z) * (x - w) = x ^ 2 - x * (z + w) + z * w := by ring
      _ = 0 := by
        rw [← hs, ← hp]
        ring
  rcases mul_eq_zero.mp hroot with h | h
  · have hxz : x = z := sub_eq_zero.mp h
    rw [hxz] at hs
    exact Or.inl ⟨hxz, add_left_cancel hs⟩
  · have hxw : x = w := sub_eq_zero.mp h
    rw [hxw, add_comm z w] at hs
    exact Or.inr ⟨hxw, add_left_cancel hs⟩

/-- Opposite nonzero sums determine opposite unordered pairs. -/
theorem phase_pair_of_neg_sum {x y z w : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hs : x + y = -(z + w)) (hne : z + w ≠ 0) :
    SamePhasePair x y (-z) (-w) := by
  have hn : -z + -w = -(z + w) := by ring
  have hz' : ‖-z‖ = 1 := by rw [norm_neg, hz]
  have hw' : ‖-w‖ = 1 := by rw [norm_neg, hw]
  have hne' : -z + -w ≠ 0 := by
    rw [hn]
    exact neg_ne_zero.mpr hne
  exact phase_pair_of_sum hx hy hz' hw' (hs.trans hn.symm) hne'

theorem SamePhasePair.power_sum {x y z w : ℂ}
    (h : SamePhasePair x y z w) (n : ℕ) :
    x ^ n + y ^ n = z ^ n + w ^ n := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hx, hy]
  · rw [hx, hy, add_comm]

/-- A nonzero first sum fixes the unordered pair everywhere up to common sign. -/
theorem phase_pairs_up_to_sign
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1)
    (hs : SignedPhaseSums a b)
    {p : ι} (hp : a p + b p ≠ 0) (i : ι) :
    SamePhasePair (a i) (b i) (a p) (b p) ∨
      SamePhasePair (a i) (b i) (-(a p)) (-(b p)) := by
  rcases hs i p with h | h
  · exact Or.inl (phase_pair_of_sum (ha i) (hb i) (ha p) (hb p) h hp)
  · exact Or.inr (phase_pair_of_neg_sum (ha i) (hb i) (ha p) (hb p) h hp)

/-- Every even power sum is constant once one first sum is nonzero. -/
theorem phase_even_sums_at
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1)
    (hs : SignedPhaseSums a b)
    {p : ι} (hp : a p + b p ≠ 0) (n : ℕ) (i : ι) :
    a i ^ (2 * n) + b i ^ (2 * n) =
      a p ^ (2 * n) + b p ^ (2 * n) := by
  have hneg (z : ℂ) : (-z) ^ (2 * n) = z ^ (2 * n) := by
    have hsq : (-z) ^ 2 = z ^ 2 := by ring
    rw [pow_mul, hsq, ← pow_mul]
  rcases phase_pairs_up_to_sign ha hb hs hp i with h | h
  · exact h.power_sum (2 * n)
  · rw [h.power_sum (2 * n), hneg, hneg]

/-- The common phase dichotomy in Parts V.4 and VI.1. -/
theorem phase_second_fourth_constant
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1)
    (hs : SignedPhaseSums a b) :
    (∀ i, a i + b i = 0) ∨
      ∃ s₂ s₄ : ℂ,
        (∀ i, a i ^ 2 + b i ^ 2 = s₂) ∧
        (∀ i, a i ^ 4 + b i ^ 4 = s₄) := by
  by_cases hz : ∀ i, a i + b i = 0
  · exact Or.inl hz
  obtain ⟨p, hp⟩ := not_forall.mp hz
  exact Or.inr ⟨a p ^ 2 + b p ^ 2, a p ^ 4 + b p ^ 4,
    phase_even_sums_at ha hb hs hp 1,
    phase_even_sums_at ha hb hs hp 2⟩

/-- Opposite squares have equal fourth powers. -/
theorem phase_fourth_of_second_zero {x y : ℂ}
    (h₂ : x ^ 2 + y ^ 2 = 0) :
    x ^ 4 + y ^ 4 = 2 * x ^ 4 := by
  calc
    x ^ 4 + y ^ 4 =
        2 * x ^ 4 + (y ^ 2 - x ^ 2) * (x ^ 2 + y ^ 2) := by ring
    _ = 2 * x ^ 4 := by rw [h₂, mul_zero, add_zero]

theorem phase_fourth_ne_zero_of_second_zero {x y : ℂ}
    (hx : ‖x‖ = 1) (h₂ : x ^ 2 + y ^ 2 = 0) :
    x ^ 4 + y ^ 4 ≠ 0 := by
  rw [phase_fourth_of_second_zero h₂]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 4 (phase_unit_ne_zero hx))

/-- Part V.4. If both constant even harmonics must vanish, all first
sums vanish. The two hypotheses express the exclusions of constant
coefficients at the second and fourth harmonics separately. -/
theorem phase_line_endpoint
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1)
    (hs : SignedPhaseSums a b)
    (h₂ : ∀ c : ℂ, (∀ i, a i ^ 2 + b i ^ 2 = c) → c = 0)
    (h₄ : ∀ c : ℂ, (∀ i, a i ^ 4 + b i ^ 4 = c) → c = 0) :
    ∀ i, a i + b i = 0 := by
  rcases phase_second_fourth_constant ha hb hs with hz | ⟨s, t, h₂s, h₄t⟩
  · exact hz
  · intro i
    have h₂i : a i ^ 2 + b i ^ 2 = 0 :=
      (h₂s i).trans (h₂ s h₂s)
    have h₄i : a i ^ 4 + b i ^ 4 = 0 :=
      (h₄t i).trans (h₄ t h₄t)
    exact (phase_fourth_ne_zero_of_second_zero (ha i) h₂i h₄i).elim

/-- The exact factorization giving the two possible quarter turns. -/
theorem phase_second_zero_iff_quarter_turn {x y : ℂ} :
    x ^ 2 + y ^ 2 = 0 ↔
      y = Complex.I * x ∨ y = -(Complex.I * x) := by
  have hf : x ^ 2 + y ^ 2 =
      (y - Complex.I * x) * (y - (-(Complex.I * x))) := by
    calc
      x ^ 2 + y ^ 2 = y ^ 2 - Complex.I ^ 2 * x ^ 2 := by
        rw [Complex.I_sq]
        ring
      _ = (y - Complex.I * x) * (y - (-(Complex.I * x))) := by ring
  simp only [hf, mul_eq_zero, sub_eq_zero]

/-- Part VI.1. Excluding the constant second harmonic alone gives
the antipodal case or a quarter turn at every index. -/
theorem phase_row_endpoint
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1)
    (hs : SignedPhaseSums a b)
    (h₂ : ∀ c : ℂ, (∀ i, a i ^ 2 + b i ^ 2 = c) → c = 0) :
    (∀ i, a i + b i = 0) ∨
      ∀ i, a i + b i ≠ 0 ∧
        (b i = Complex.I * a i ∨ b i = -(Complex.I * a i)) := by
  by_cases hz : ∀ i, a i + b i = 0
  · exact Or.inl hz
  obtain ⟨p, hp⟩ := not_forall.mp hz
  have hconst : ∀ i, a i ^ 2 + b i ^ 2 = a p ^ 2 + b p ^ 2 :=
    phase_even_sums_at ha hb hs hp 1
  have hzero : a p ^ 2 + b p ^ 2 = 0 := h₂ _ hconst
  right
  intro i
  have hi : a i + b i ≠ 0 := by
    rcases hs i p with h | h
    · exact fun he => hp (h.symm.trans he)
    · exact fun he => (neg_ne_zero.mpr hp) (h.symm.trans he)
  exact ⟨hi, phase_second_zero_iff_quarter_turn.mp ((hconst i).trans hzero)⟩

/-- The four successive quarter turns of a unit phase are distinct. -/
theorem phase_quarter_turns_nodup {z : ℂ} (hz : ‖z‖ = 1) :
    [z, Complex.I * z, -z, -(Complex.I * z)].Nodup := by
  have hinj : Function.Injective (fun w : ℂ => w * z) := by
    intro x y h
    exact mul_right_cancel₀ (phase_unit_ne_zero hz) h
  have hbase : ([1, Complex.I, -1, -Complex.I] : List ℂ).Nodup := by
    norm_num [List.nodup_cons, Complex.ext_iff]
  simpa only [List.map_cons, List.map_nil, neg_mul, one_mul] using hbase.map hinj

/-- In the nonzero branch of Part VI.1 a single choice of orientation
works for every index. The sign of the first sum selects exactly one
of the two opposite pairs of adjacent quarter turns. -/
theorem phase_row_quarter_pairs
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1)
    (hs : SignedPhaseSums a b)
    (h₂ : ∀ c : ℂ, (∀ i, a i ^ 2 + b i ^ 2 = c) → c = 0)
    {p : ι} (hp : a p + b p ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      a p + b p = z + Complex.I * z ∧
      [z, Complex.I * z, -z, -(Complex.I * z)].Nodup ∧
      ∀ i,
        (a i + b i = a p + b p ∧
          SamePhasePair (a i) (b i) z (Complex.I * z)) ∨
        (a i + b i = -(a p + b p) ∧
          SamePhasePair (a i) (b i) (-z) (-(Complex.I * z))) := by
  have ht := (phase_row_endpoint ha hb hs h₂).resolve_left
    (fun h => hp (h p))
  obtain ⟨z, hz, hsum⟩ :
      ∃ z : ℂ, ‖z‖ = 1 ∧ a p + b p = z + Complex.I * z := by
    rcases (ht p).2 with h | h
    · exact ⟨a p, ha p, by rw [h]⟩
    · have hrot : Complex.I * b p = a p := by
        rw [h, mul_neg, ← mul_assoc, ← pow_two, Complex.I_sq, neg_one_mul, neg_neg]
      exact ⟨b p, hb p, by rw [hrot, add_comm]⟩
  have hw : ‖Complex.I * z‖ = 1 := by
    rw [norm_mul, Complex.norm_I, hz, one_mul]
  have hne : z + Complex.I * z ≠ 0 :=
    fun h => hp (hsum.trans h)
  refine ⟨z, hz, hsum, phase_quarter_turns_nodup hz, ?_⟩
  intro i
  rcases hs i p with h | h
  · exact Or.inl ⟨h, phase_pair_of_sum (ha i) (hb i) hz hw
      (h.trans hsum) hne⟩
  · have hneg : a i + b i = -(z + Complex.I * z) :=
      h.trans (congrArg (fun w : ℂ => -w) hsum)
    exact Or.inr ⟨h, phase_pair_of_neg_sum (ha i) (hb i) hz hw hneg hne⟩

end Projected.Endpoints

end

end
