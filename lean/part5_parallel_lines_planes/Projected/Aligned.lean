-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Detection

/-!
# Alignment at equality in successive rounding
Version 1.00. Part V, §3. The two nearest rows in each of the two nearest
layers force all three Gram-Schmidt shear coefficients to be integers.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace Matrix

set_option autoImplicit false

private theorem half_of_far {x : ℝ} (h : ∀ i : ℤ, 1/4 ≤ (x - i)^2) :
    ∃ i : ℤ, x - i = 1/2 := by
  obtain ⟨hl, hu⟩ := round_eq_iff.mp (rfl : round x = round x)
  have h₁ : x - (round x : ℝ) < 1/2 := by linarith only [hu]
  have h₂ : x - (round x : ℝ) ≤ -(1/2) := by
    by_contra! hlt
    linarith only [h (round x), sq_lt_sq' hlt h₁]
  refine ⟨round x - 1, ?_⟩
  rw [Int.cast_sub, Int.cast_one]
  linarith only [hl, h₂]

/-- In one layer, the two nearest rows both have horizontal error one half
modulo the integers. Comparing them determines the row shear. -/
private theorem layer_center {x y α : ℝ}
    (h : ∀ i j : ℤ, 1/2 ≤ (x - j * α - i)^2 + (y - j)^2) :
    ∃ m i j : ℤ, α = m ∧ x - i = 1/2 ∧ y - j = 1/2 := by
  have hy (j : ℤ) : 1/4 ≤ (y - j)^2 := by
    let v := x - j * α
    have hr := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round v) 2
    rw [sq_abs] at hr
    linarith only [h (round v) j, hr]
  have hx (j : ℤ) (hj : (y - j)^2 = 1/4) : ∃ i : ℤ, x - j * α - i = 1/2 :=
    half_of_far fun i => by linarith only [h i j, hj]
  obtain ⟨j, hj⟩ := half_of_far hy
  obtain ⟨i, hi⟩ := hx j (by rw [hj]; norm_num)
  obtain ⟨i', hi'⟩ := hx (j + 1) (by rw [Int.cast_add, Int.cast_one, ← sub_sub, hj]; norm_num)
  have hα : α = ((i - i' : ℤ) : ℝ) := by
    rw [Int.cast_add, Int.cast_one] at hi'
    rw [Int.cast_sub]
    linarith only [hi, hi']
  refine ⟨i - i', i + j * (i - i'), j, hα, ?_, hj⟩
  rw [Int.cast_add, Int.cast_mul, ← hα]
  linarith only [hi]

private theorem unit_split {a : E4} (ha : ‖a‖^2 = 1) (d : ℝ) (w : E4) :
    ‖d • a + w‖^2 = (d + ⟪a,w⟫_ℝ)^2 + ‖shadow a w‖^2 := by
  have hg := shadow_gram a w
  rw [ha, one_mul, one_mul] at hg
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ha,
    real_inner_smul_left, hg]
  ring

variable {a b c : E4} {s t u : ℝ}

/-- A deepest point projects to a square center in each nearest layer.
The difference of the two centers gives the remaining two integral shears. -/
theorem deep_integral_shears (ha : ‖a‖^2 = 1) (hb : ‖shadow a b‖^2 = 1)
    (hz : 0 < ‖orthThird a b c‖^2)
    (h : ¬ Near₃ a b c (1/2 + ‖orthThird a b c‖^2 / 4) s t u) :
    ∃ m n p : ℤ, ⟪a,b⟫_ℝ = m ∧ ⟪a,c⟫_ℝ = n ∧ ⟪shadow a b,shadow a c⟫_ℝ = p := by
  have center (k : ℤ) (hk : (u - k)^2 = 1/4) :
      ∃ m i j : ℤ, ⟪a,b⟫_ℝ = m ∧
        s + t * ⟪a,b⟫_ℝ + (u - k) * ⟪a,c⟫_ℝ - i = 1/2 ∧
        t + (u - k) * ⟪shadow a b,shadow a c⟫_ℝ - j = 1/2 := by
    apply layer_center
    intro i j
    have hmin : 1/2 + ‖orthThird a b c‖^2 / 4 ≤
        ‖(s - i) • a + (t - j) • b + (u - k) • c‖^2 :=
      le_of_not_gt fun hlt => h ⟨i, j, k, hlt⟩
    rw [add_assoc, unit_split ha, shadow_add, shadow_smul, shadow_smul, unit_split hb,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      shadow_smul, ← orthThird, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hk] at hmin
    linarith only [hmin]
  obtain ⟨_, _, rep⟩ := deep_representative ha hb hz
  obtain ⟨_, _, k, _, _, hk⟩ := rep s t u h
  have hk' : u - ((k + 1 : ℤ) : ℝ) = -(1/2) := by
    rw [Int.cast_add, Int.cast_one]
    linarith only [hk]
  obtain ⟨m, i, j, hm, hi, hj⟩ := center k (by rw [hk]; norm_num)
  obtain ⟨_, i', j', _, hi', hj'⟩ := center (k + 1) (by rw [hk']; norm_num)
  rw [hk] at hi hj
  rw [hk'] at hi' hj'
  refine ⟨m, i - i', j - j', hm, ?_, ?_⟩ <;> rw [Int.cast_sub]
  · linarith only [hi, hi']
  · linarith only [hj, hj']

/-- At equality, the original lattice is exactly the orthogonal lattice. -/
theorem deep_aligned (ha : ‖a‖^2 = 1) (hb : ‖shadow a b‖^2 = 1)
    (hz : 0 < ‖orthThird a b c‖^2)
    (h : ¬ Near₃ a b c (1/2 + ‖orthThird a b c‖^2 / 4) s t u) :
    Set.range (shift ![a,b,c]) = Set.range (shift ![a,shadow a b,orthThird a b c]) := by
  obtain ⟨m, n, p, hm, hn, hp⟩ := deep_integral_shears ha hb hz h
  have h₁ := LayerFrame.shear_same ![a,b,c] (i := 1) (j := 0) (by decide) (-m)
  have h₂ := h₁.trans (LayerFrame.shear_same _ (i := 2) (j := 0) (by decide) (-n))
  have h₃ := h₂.trans (LayerFrame.shear_same _ (i := 2) (j := 1) (by decide) (-p))
  refine h₃.2.symm.trans (congrArg (fun d : Frame => Set.range (shift d)) ?_)
  have proj {x y : E4} {z : ℤ} (hx : ‖x‖^2 = 1) (hxy : ⟪x,y⟫_ℝ = z) :
      shadow x y = y + ((-z : ℤ) : ℝ) • x := by
    rw [shadow, hx, hxy, div_one, Int.cast_neg, neg_smul, sub_eq_add_neg]
  rw [orthThird, proj hb hp, proj ha hm, proj ha hn]
  funext i
  fin_cases i <;> rfl

end Projected
