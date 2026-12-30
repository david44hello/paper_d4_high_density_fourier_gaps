-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Foundation

@[expose] public section

noncomputable section

namespace Projected.Box

set_option autoImplicit false

def m (c : ℝ) : ℝ :=
  (1 + 2 * c) / (2 * (1 + c))

def B (c δ : ℝ) : ℝ :=
  1 / (4 * δ ^ 2 * m c) + m c / 4

theorem m_pos {c : ℝ} (hc : 0 ≤ c) : 0 < m c := by
  unfold m
  positivity

theorem m_eq {c : ℝ} (hc : 0 ≤ c) :
    m c = 1 - 1 / (2 * (1 + c)) := by
  have hn : 2 * (1 + c) ≠ 0 := by positivity
  unfold m
  apply (div_eq_iff hn).2
  rw [sub_mul, div_mul_cancel₀ _ hn]
  ring

theorem B_eq {c δ : ℝ} (hc : 0 ≤ c) (hδ : δ ^ 2 = 1 - c ^ 2) :
    B c δ =
      1 / (2 * (1 - c) * (1 + 2 * c)) +
        (1 + 2 * c) / (8 * (1 + c)) := by
  have hm : m c * (2 * (1 + c)) = 1 + 2 * c := by
    unfold m
    exact div_mul_cancel₀ _ (by positivity)
  have hd : 4 * δ ^ 2 * m c = 2 * (1 - c) * (1 + 2 * c) := by
    calc
      _ = 2 * (1 - c) * (m c * (2 * (1 + c))) := by
        rw [hδ]
        ring
      _ = _ := by rw [hm]
  have ht : m c / 4 = (1 + 2 * c) / (8 * (1 + c)) := by
    apply (eq_div_iff (show 8 * (1 + c) ≠ 0 by positivity)).2
    calc
      _ = m c * (2 * (1 + c)) := by ring
      _ = _ := hm
  rw [B, hd, ht]

theorem B_le {c δ : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 2)
    (hδ : δ ^ 2 = 1 - c ^ 2) :
    B c δ ≤ 5 / 8 + c / (8 * (1 + c)) := by
  have hp : 0 ≤ c * (1 - 2 * c) :=
    mul_nonneg hc (by linarith only [hc'])
  have hd : 2 ≤ 2 * (1 - c) * (1 + 2 * c) := by
    calc
      (2 : ℝ) ≤ 2 + 2 * (c * (1 - 2 * c)) :=
        le_add_of_nonneg_right (mul_nonneg (by norm_num) hp)
      _ = _ := by ring
  have hi : 1 / (2 * (1 - c) * (1 + 2 * c)) ≤ (1 : ℝ) / 2 :=
    one_div_le_one_div_of_le (by norm_num) hd
  have hn : 8 * (1 + c) ≠ 0 := by positivity
  have ht : (1 + 2 * c) / (8 * (1 + c)) =
      1 / 8 + c / (8 * (1 + c)) := by
    apply (div_eq_iff hn).2
    rw [add_mul, div_mul_cancel₀ _ hn]
    ring
  calc
    B c δ = 1 / (2 * (1 - c) * (1 + 2 * c)) +
        (1 + 2 * c) / (8 * (1 + c)) := B_eq hc hδ
    _ ≤ 1 / 2 + (1 + 2 * c) / (8 * (1 + c)) :=
      add_le_add hi le_rfl
    _ = _ := by
      rw [ht]
      ring

lemma square_le_of_bounds {x r : ℝ} (hl : -r ≤ x) (hr : x ≤ r) :
    x ^ 2 ≤ r ^ 2 := by
  have hp : 0 ≤ (r - x) * (r + x) :=
    mul_nonneg (sub_nonneg.mpr hr) (by linarith only [hl])
  apply sub_nonneg.mp
  rw [show r ^ 2 - x ^ 2 = (r - x) * (r + x) by ring]
  exact hp

/-- The longer squared length of a reduced basis in terms of a lower
bound for the shorter squared length and the squared covolume. -/
theorem reduced_upper {r u w d D : ℝ} (hr : 0 < r)
    (hmin : r ≤ u) (horder : u ≤ w) (hred : |d| ≤ u / 2)
    (hdet : u * w - d ^ 2 = D) :
    w ≤ D / r + r / 4 := by
  have hd : d ^ 2 ≤ u ^ 2 / 4 := by
    calc
      d ^ 2 ≤ (u / 2) ^ 2 :=
        square_le_of_bounds (abs_le.mp hred).1 (abs_le.mp hred).2
      _ = _ := by ring
  have hp : 0 ≤ (u - r) * (w - (u + r) / 4) :=
    mul_nonneg (sub_nonneg.mpr hmin)
      (by linarith only [hr, hmin, horder])
  have hsub : (w - r / 4) * r ≤ D := by
    calc
      _ ≤ (w - r / 4) * r + (u - r) * (w - (u + r) / 4) :=
        le_add_of_nonneg_right hp
      _ = u * w - u ^ 2 / 4 := by ring
      _ ≤ u * w - d ^ 2 := by linarith only [hd]
      _ = D := hdet
  have h := (le_div_iff₀ hr).2 hsub
  linarith only [h]

/-- Both reduced horizontal basis labels have squared length at most B. -/
theorem basis_lengths_le_B {c δ u w d : ℝ} (hc : 0 ≤ c)
    (hmin : m c ≤ u) (horder : u ≤ w) (hred : |d| ≤ u / 2)
    (hdet : u * w - d ^ 2 = (1 / (2 * δ)) ^ 2) :
    u ≤ B c δ ∧ w ≤ B c δ := by
  have hw := reduced_upper (m_pos hc) hmin horder hred hdet
  have he : (1 / (2 * δ)) ^ 2 / m c + m c / 4 = B c δ := by
    unfold B
    rw [div_pow, one_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he] at hw
  exact ⟨horder.trans hw, hw⟩

/-- A positive sum of squares certifies the strict polynomial margin. -/
theorem cubic_pos {c : ℝ} (hc : 0 ≤ c) :
    0 < 1 - 9 * c + 20 * c ^ 2 + 20 * c ^ 3 := by
  calc
    0 < 57 / 400 + 28 * (c - 7 / 40) ^ 2 +
        20 * c * (c - 1 / 5) ^ 2 := by positivity
    _ = _ := by ring

theorem box_rhs_le {c δ : ℝ} (hδ : δ ^ 2 = 1 - c ^ 2) :
    (δ ^ 2 + 1 / 4) / 4 + δ ^ 2 / (16 * (δ ^ 2 + 1 / 4)) ≤
      29 / 80 - c ^ 2 / 4 := by
  have hf : δ ^ 2 / (16 * (δ ^ 2 + 1 / 4)) ≤ 1 / 20 := by
    apply (div_le_iff₀
      (show 0 < 16 * (δ ^ 2 + 1 / 4) by positivity)).2
    calc
      δ ^ 2 ≤ δ ^ 2 + c ^ 2 / 5 :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by
        rw [hδ]
        ring
  calc
    _ ≤ (δ ^ 2 + 1 / 4) / 4 + 1 / 20 := add_le_add le_rfl hf
    _ = _ := by
      rw [hδ]
      ring

theorem box_strict {c δ : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 2)
    (hδ : δ ^ 2 = 1 - c ^ 2) :
    (δ ^ 2 + 1 / 4) / 4 + δ ^ 2 / (16 * (δ ^ 2 + 1 / 4)) <
      1 - B c δ := by
  have hf : c / (8 * (1 + c)) <
      1 - 5 / 8 - (29 / 80 - c ^ 2 / 4) := by
    apply (div_lt_iff₀ (show 0 < 8 * (1 + c) by positivity)).2
    calc
      c < c + (1 - 9 * c + 20 * c ^ 2 + 20 * c ^ 3) / 10 :=
        lt_add_of_pos_right _ (div_pos (cubic_pos hc) (by norm_num))
      _ = _ := by ring
  refine lt_of_le_of_lt (box_rhs_le hδ) ?_
  linarith only [hf, B_le hc hc' hδ]

/-- Part II, inequality (3), with s denoting the squared label length. -/
theorem inequality_three {c δ s : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 2)
    (hδ : δ ^ 2 = 1 - c ^ 2) (hs : s ≤ B c δ) :
    1 - s ≥ 1 - B c δ ∧
      1 - B c δ >
        (δ ^ 2 + 1 / 4) / 4 + δ ^ 2 / (16 * (δ ^ 2 + 1 / 4)) := by
  exact ⟨by linarith only [hs], box_strict hc hc' hδ⟩

/-- The row estimate increases with the squared basis length on [1,∞). -/
theorem row_mono {D t T : ℝ} (hD : D ≤ 1) (ht : 1 ≤ t)
    (htT : t ≤ T) :
    t / 4 + D / (16 * t) ≤ T / 4 + D / (16 * T) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hT0 : 0 < T := lt_of_lt_of_le ht0 htT
  have hprod : 1 ≤ t * T := by
    calc
      1 ≤ T := ht.trans htT
      _ = 1 * T := (one_mul _).symm
      _ ≤ t * T := mul_le_mul_of_nonneg_right ht hT0.le
  have hp : 0 ≤ (T - t) * (4 * t * T - D) := by
    apply mul_nonneg (sub_nonneg.mpr htT)
    rw [mul_assoc]
    linarith only [hprod, hD]
  have he : ∀ x : ℝ, 0 < x →
      x / 4 + D / (16 * x) = (4 * x ^ 2 + D) / (16 * x) := by
    intro x hx
    have hn : 16 * x ≠ 0 := by positivity
    apply (eq_div_iff hn).2
    rw [add_mul, div_mul_cancel₀ _ hn]
    ring
  rw [he t ht0, he T hT0]
  apply (div_le_div_iff₀
    (show 0 < 16 * t by positivity)
    (show 0 < 16 * T by positivity)).2
  calc
    (4 * t ^ 2 + D) * (16 * T) ≤
        (4 * t ^ 2 + D) * (16 * T) +
          16 * ((T - t) * (4 * t * T - D)) :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) hp)
    _ = _ := by ring

def Middle (x : ℝ) : Prop :=
  1 / 4 < Int.fract x ∧ Int.fract x < 3 / 4

def InBox (α β : ℝ) : Prop :=
  Middle α ∧ Middle β

lemma nearest_integer (x : ℝ) :
    ∃ i : ℤ, (x - (i : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
  refine ⟨⌊x + 1 / 2⌋, ?_⟩
  apply square_le_of_bounds
  · linarith only [Int.floor_le (x + 1 / 2)]
  · linarith only [Int.lt_floor_add_one (x + 1 / 2)]

lemma quarter_integer_of_not_middle {x : ℝ} (hx : ¬ Middle x) :
    ∃ j : ℤ, (x - (j : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
  change ¬ (1 / 4 < x - (⌊x⌋ : ℝ) ∧
    x - (⌊x⌋ : ℝ) < 3 / 4) at hx
  by_cases h : 1 / 4 < x - (⌊x⌋ : ℝ)
  · have hh : 3 / 4 ≤ x - (⌊x⌋ : ℝ) :=
      le_of_not_gt (fun h' => hx ⟨h, h'⟩)
    refine ⟨⌊x⌋ + 1, ?_⟩
    rw [Int.cast_add, Int.cast_one]
    apply square_le_of_bounds
    · linarith only [hh]
    · linarith only [Int.lt_floor_add_one x]
  · refine ⟨⌊x⌋, ?_⟩
    apply square_le_of_bounds
    · linarith only [Int.floor_le x]
    · exact le_of_not_gt h

/-- Squared length in basis coordinates with Gram entries u, w and d. -/
def gram (u w d x y : ℝ) : ℝ :=
  u * x ^ 2 + 2 * d * x * y + w * y ^ 2

/-- Reduce the first coordinate after fixing the second coordinate. -/
theorem reduce_along_row {u w d D : ℝ} (hu : 0 < u)
    (hdet : u * w - d ^ 2 = D) (α y : ℝ) :
    ∃ i : ℤ, gram u w d (α - (i : ℝ)) y ≤
      u / 4 + D / u * y ^ 2 := by
  obtain ⟨i, hi⟩ := nearest_integer (α + d / u * y)
  refine ⟨i, ?_⟩
  calc
    gram u w d (α - (i : ℝ)) y =
        u * (α + d / u * y - (i : ℝ)) ^ 2 + D / u * y ^ 2 := by
      rw [← hdet]
      unfold gram
      field_simp [hu.ne']
      ring
    _ ≤ u * (1 / 2 : ℝ) ^ 2 + D / u * y ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hi hu.le) le_rfl
    _ = _ := by ring

theorem outside_row {δ u w d β : ℝ} (hδ : δ ^ 2 ≤ 1)
    (hu : 1 ≤ u) (hu' : u ≤ δ ^ 2 + 1 / 4)
    (hdet : u * w - d ^ 2 = δ ^ 2) (α : ℝ) (hβ : ¬ Middle β) :
    ∃ i j : ℤ, gram u w d (α - (i : ℝ)) (β - (j : ℝ)) ≤
      (δ ^ 2 + 1 / 4) / 4 + δ ^ 2 / (16 * (δ ^ 2 + 1 / 4)) := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  obtain ⟨j, hj⟩ := quarter_integer_of_not_middle hβ
  obtain ⟨i, hi⟩ := reduce_along_row hu0 hdet α (β - (j : ℝ))
  have hf : δ ^ 2 / u * (β - (j : ℝ)) ^ 2 ≤ δ ^ 2 / (16 * u) := by
    calc
      _ ≤ δ ^ 2 / u * (1 / 4 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hj (div_nonneg (sq_nonneg δ) hu0.le)
      _ = _ := by
        field_simp [hu0.ne']
        ring
  refine ⟨i, j, ?_⟩
  calc
    _ ≤ u / 4 + δ ^ 2 / u * (β - (j : ℝ)) ^ 2 := hi
    _ ≤ u / 4 + δ ^ 2 / (16 * u) := add_le_add le_rfl hf
    _ ≤ _ := row_mono hδ hu hu'

/-- Outside the open box, one of the two row reductions gives the
upper bound on squared distance appearing on the right of (3). -/
theorem outside_gram {δ u w d α β : ℝ} (hδ : δ ^ 2 ≤ 1)
    (hu : 1 ≤ u) (horder : u ≤ w) (hred : |d| ≤ u / 2)
    (hdet : u * w - d ^ 2 = δ ^ 2) (hout : ¬ InBox α β) :
    ∃ i j : ℤ, gram u w d (α - (i : ℝ)) (β - (j : ℝ)) ≤
      (δ ^ 2 + 1 / 4) / 4 + δ ^ 2 / (16 * (δ ^ 2 + 1 / 4)) := by
  have hw := reduced_upper (r := 1) (by norm_num) hu horder hred hdet
  rw [div_one] at hw
  by_cases hβ : Middle β
  · have hα : ¬ Middle α := fun h => hout ⟨h, hβ⟩
    have hdet' : w * u - d ^ 2 = δ ^ 2 := by
      rw [mul_comm w u, hdet]
    obtain ⟨j, i, hij⟩ :=
      outside_row hδ (hu.trans horder) hw hdet' β hα
    refine ⟨i, j, ?_⟩
    calc
      gram u w d (α - (i : ℝ)) (β - (j : ℝ)) =
          gram w u d (β - (j : ℝ)) (α - (i : ℝ)) := by
        unfold gram
        ring
      _ ≤ _ := hij
  · exact outside_row hδ hu (horder.trans hw) hdet α hβ

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma norm_sq_eq_gram (a b : E) (x y : ℝ) :
    ‖x • a + y • b‖ ^ 2 =
      gram (‖a‖ ^ 2) (‖b‖ ^ 2) (inner ℝ a b) x y := by
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, real_inner_smul_left, inner_smul_right, gram]
  ring

/-- A point outside (4) has a lattice translate whose squared norm
is strictly smaller than 1 - B, including at the box boundary. -/
theorem box_exclusion {c δ α β : ℝ} {a b : E}
    (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) (hδ : δ ^ 2 = 1 - c ^ 2)
    (ha : 1 ≤ ‖a‖ ^ 2) (hab : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2)
    (hred : |inner ℝ a b| ≤ ‖a‖ ^ 2 / 2)
    (hdet : ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 = δ ^ 2)
    (hout : ¬ InBox α β) :
    ∃ i j : ℤ,
      ‖α • a + β • b - ((i : ℝ) • a + (j : ℝ) • b)‖ ^ 2 <
        1 - B c δ := by
  have hδ' : δ ^ 2 ≤ 1 := by linarith only [hδ, sq_nonneg c]
  obtain ⟨i, j, hij⟩ := outside_gram hδ' ha hab hred hdet hout
  refine ⟨i, j, ?_⟩
  have he : α • a + β • b - ((i : ℝ) • a + (j : ℝ) • b) =
      (α - (i : ℝ)) • a + (β - (j : ℝ)) • b := by
    rw [sub_smul, sub_smul]
    abel
  rw [he, norm_sq_eq_gram]
  exact lt_of_le_of_lt hij (box_strict hc hc' hδ)

/-- The pointwise squared-distance condition (2) forces both
coordinates modulo one into the same open middle half. -/
theorem spectral_box {F : Type*} [NormedAddCommGroup F]
    {c δ α β : ℝ} {a b : E} {y : F}
    (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) (hδ : δ ^ 2 = 1 - c ^ 2)
    (hy : ‖y‖ ^ 2 ≤ B c δ)
    (ha : 1 ≤ ‖a‖ ^ 2) (hab : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2)
    (hred : |inner ℝ a b| ≤ ‖a‖ ^ 2 / 2)
    (hdet : ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 = δ ^ 2)
    (hgap : ∀ i j : ℤ, 1 - ‖y‖ ^ 2 ≤
      ‖α • a + β • b - ((i : ℝ) • a + (j : ℝ) • b)‖ ^ 2) :
    (1 / 4 < Int.fract α ∧ Int.fract α < 3 / 4) ∧
      (1 / 4 < Int.fract β ∧ Int.fract β < 3 / 4) := by
  change InBox α β
  by_contra hout
  obtain ⟨i, j, hij⟩ :=
    box_exclusion hc hc' hδ ha hab hred hdet hout
  have hle : 1 - B c δ ≤ 1 - ‖y‖ ^ 2 :=
    (inequality_three hc hc' hδ hy).1
  exact (not_lt_of_ge (hle.trans (hgap i j))) hij

end InnerProduct

end Projected.Box

end

end
