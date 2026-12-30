-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CheckerboardWeights.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Core Properties of D₄, D₄*, the Shortest Shell U, M(x), H(x), and Admissible Weights

Shared unconditional foundation used across Sections 1–6.
-/

@[expose] public section
noncomputable section

namespace CheckerboardWeights

open Real MeasureTheory Filter
open scoped InnerProductSpace Matrix Topology ENNReal Classical BigOperators

/-! ## 1. Coordinates, D₄, dualD4, and the 24-vector shortest shell U -/

@[simp] lemma stdBasis_apply (i j : Fin 4) :
    stdBasis i j = if j = i then (1 : ℝ) else 0 := rfl

@[simp] lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

@[simp] lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

@[simp] lemma boolSign_neg (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign]

lemma inner_stdBasis (x : E4) (i : Fin 4) : ⟪x, stdBasis i⟫_ℝ = x i := by
  rw [PiLp.inner_apply]
  simp [stdBasis_apply]

lemma inner_signedAxisVec (x : E4) (i : Fin 4) (s : Bool) :
    ⟪x, signedAxisVec i s⟫_ℝ = boolSign s * x i := by
  simp [signedAxisVec, inner_smul_right, inner_stdBasis]

lemma inner_halfSignVec (x : E4) (ε : Fin 4 → Bool) :
    ⟪x, halfSignVec ε⟫_ℝ = (1 / 2 : ℝ) * ∑ i : Fin 4, boolSign (ε i) * x i := by
  rw [PiLp.inner_apply]
  simp only [halfSignVec, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma norm_sq_E4 (x : E4) : ‖x‖ ^ 2 = ∑ i : Fin 4, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_stdBasis (i : Fin 4) : ‖stdBasis i‖ = 1 := by
  have hsq : ‖stdBasis i‖ ^ 2 = 1 := by
    rw [norm_sq_E4]
    simp [stdBasis_apply]
  nlinarith [norm_nonneg (stdBasis i)]

lemma norm_signedAxisVec (i : Fin 4) (s : Bool) : ‖signedAxisVec i s‖ = 1 := by
  simp [signedAxisVec, norm_smul, Real.norm_eq_abs, abs_boolSign, norm_stdBasis]

lemma norm_halfSignVec (ε : Fin 4 → Bool) : ‖halfSignVec ε‖ = 1 := by
  have hsq : ‖halfSignVec ε‖ ^ 2 = 1 := by
    rw [norm_sq_E4]
    simp only [halfSignVec, WithLp.ofLp_toLp, div_pow, boolSign_sq]
    norm_num [Fin.sum_univ_four]
  nlinarith [norm_nonneg (halfSignVec ε)]

lemma signedAxisVec_injective : Function.Injective (fun p : Fin 4 × Bool => signedAxisVec p.1 p.2) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have hi := congrArg (fun v : E4 => v i) h
  simp only [signedAxisVec, PiLp.smul_apply, smul_eq_mul, stdBasis_apply, ↓reduceIte, mul_one] at hi
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one] at hi
    have hst : s = t := by
      cases s <;> cases t
      · rfl
      · norm_num [boolSign] at hi
      · norm_num [boolSign] at hi
      · rfl
    exact Prod.ext rfl hst
  · simp only [hij, ↓reduceIte, mul_zero] at hi
    cases s <;> norm_num [boolSign] at hi

lemma halfSignVec_injective : Function.Injective halfSignVec := by
  intro ε₁ ε₂ h
  funext i
  have hi := congrArg (fun v : E4 => v i) h
  simp only [halfSignVec, WithLp.ofLp_toLp] at hi
  cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> simp only [h1, h2, boolSign] at hi
  · rfl
  · norm_num at hi
  · norm_num at hi
  · rfl

lemma signedAxisVec_ne_halfSignVec (i : Fin 4) (s : Bool) (ε : Fin 4 → Bool) :
    signedAxisVec i s ≠ halfSignVec ε := by
  intro h
  have hi := congrArg (fun v : E4 => v i) h
  simp only [signedAxisVec, PiLp.smul_apply, smul_eq_mul, stdBasis_apply, ↓reduceIte, mul_one,
    halfSignVec, WithLp.ofLp_toLp] at hi
  cases s <;> cases hε : ε i <;> simp only [hε, boolSign] at hi <;> norm_num at hi

def shellAxes : Finset E4 :=
  (Finset.univ : Finset (Fin 4 × Bool)).image (fun p => signedAxisVec p.1 p.2)

def shellHalfSigns : Finset E4 :=
  (Finset.univ : Finset (Fin 4 → Bool)).image halfSignVec

lemma shellU_eq_union : shellU = shellAxes ∪ shellHalfSigns := rfl

lemma disjoint_shellAxes_shellHalfSigns : Disjoint shellAxes shellHalfSigns := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_image.mp hx1 with ⟨⟨i, s⟩, _, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨ε, _, h⟩
  exact signedAxisVec_ne_halfSignVec i s ε h.symm

lemma shellAxes_card : shellAxes.card = 8 := by
  rw [shellAxes, Finset.card_image_of_injective _ signedAxisVec_injective]
  simp

lemma shellHalfSigns_card : shellHalfSigns.card = 16 := by
  rw [shellHalfSigns, Finset.card_image_of_injective _ halfSignVec_injective]
  simp

lemma shellU_card : shellU.card = 24 := by
  rw [shellU_eq_union, Finset.card_union_of_disjoint disjoint_shellAxes_shellHalfSigns,
    shellAxes_card, shellHalfSigns_card]

lemma norm_eq_one_of_mem_shellU {u : E4} (hu : u ∈ shellU) : ‖u‖ = 1 := by
  rw [shellU_eq_union, Finset.mem_union] at hu
  rcases hu with h | h
  · rcases Finset.mem_image.mp h with ⟨⟨i, s⟩, _, rfl⟩
    exact norm_signedAxisVec i s
  · rcases Finset.mem_image.mp h with ⟨ε, _, rfl⟩
    exact norm_halfSignVec ε

lemma mem_dualD4_of_mem_shellU {u : E4} (hu : u ∈ shellU) : u ∈ dualD4 := by
  rw [shellU_eq_union, Finset.mem_union] at hu
  rcases hu with h | h
  · rcases Finset.mem_image.mp h with ⟨⟨i, s⟩, _, rfl⟩
    refine Or.inl ⟨fun j => if j = i then (if s then 1 else -1) else 0, fun j => ?_⟩
    simp only [signedAxisVec, PiLp.smul_apply, smul_eq_mul, stdBasis_apply, boolSign]
    by_cases hji : j = i <;> cases s <;> simp [hji]
  · rcases Finset.mem_image.mp h with ⟨ε, _, rfl⟩
    refine Or.inr ⟨fun j => if ε j then 0 else -1, fun j => ?_⟩
    simp only [halfSignVec, WithLp.ofLp_toLp, boolSign]
    cases ε j <;> norm_num

lemma neg_signedAxisVec (i : Fin 4) (s : Bool) : -(signedAxisVec i s) = signedAxisVec i (!s) := by
  ext j
  simp [signedAxisVec, boolSign_neg]

lemma neg_halfSignVec (ε : Fin 4 → Bool) : -(halfSignVec ε) = halfSignVec (fun i => !(ε i)) := by
  ext j
  simp [halfSignVec, boolSign_neg, neg_div]

lemma neg_mem_shellU {u : E4} (hu : u ∈ shellU) : -u ∈ shellU := by
  rw [shellU_eq_union, Finset.mem_union] at hu ⊢
  rcases hu with h | h
  · left
    rcases Finset.mem_image.mp h with ⟨⟨i, s⟩, _, rfl⟩
    rw [neg_signedAxisVec]
    exact Finset.mem_image.mpr ⟨(i, !s), Finset.mem_univ _, rfl⟩
  · right
    rcases Finset.mem_image.mp h with ⟨ε, _, rfl⟩
    rw [neg_halfSignVec]
    exact Finset.mem_image.mpr ⟨fun i => !(ε i), Finset.mem_univ _, rfl⟩

lemma shellU_eq_shortestShell : (shellU : Set E4) = shortestShell := by
  ext v
  simp only [Finset.mem_coe, shortestShell, Set.mem_ofPred_eq]
  constructor
  · intro hv
    exact ⟨mem_dualD4_of_mem_shellU hv, norm_eq_one_of_mem_shellU hv⟩
  · rintro ⟨hdual, hnorm⟩
    have hsq : ∑ i : Fin 4, (v i) ^ 2 = 1 := by
      rw [← norm_sq_E4, hnorm, one_pow]
    rcases hdual with ⟨z, hz⟩ | ⟨z, hz⟩
    · have hzsq : ∑ i : Fin 4, (z i) ^ 2 = 1 := by
        have : ((∑ i : Fin 4, (z i) ^ 2 : ℤ) : ℝ) = 1 := by
          push_cast
          simpa [hz] using hsq
        exact_mod_cast this
      have hnonneg : ∀ i : Fin 4, 0 ≤ (z i) ^ 2 := fun i => sq_nonneg (z i)
      have hle : ∀ i : Fin 4, (z i) ^ 2 ≤ 1 := fun i => by
        have := Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
        linarith
      have hex : ∃ i : Fin 4, (z i) ^ 2 = 1 := by
        by_contra hno
        push Not at hno
        have hall0 : ∀ i : Fin 4, (z i) ^ 2 = 0 := fun i => by
          have h1 := hle i
          have h2 := hnonneg i
          have h3 := hno i
          omega
        simp [hall0] at hzsq
      obtain ⟨i, hi⟩ := hex
      have hother : ∀ j : Fin 4, j ≠ i → z j = 0 := by
        intro j hji
        have hsum2 : (z i) ^ 2 + (z j) ^ 2 ≤ ∑ k : Fin 4, (z k) ^ 2 := by
          have hsub : ({i, j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
          calc (z i) ^ 2 + (z j) ^ 2
              = ∑ k ∈ ({i, j} : Finset (Fin 4)), (z k) ^ 2 := by
                rw [Finset.sum_pair hji.symm]
            _ ≤ ∑ k : Fin 4, (z k) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hnonneg k)
        have hzj : (z j) ^ 2 = 0 := by linarith [hnonneg j]
        exact sq_eq_zero_iff.mp hzj
      have hzi : z i = 1 ∨ z i = -1 := by
        have : (z i - 1) * (z i + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · left; omega
        · right; omega
      rw [shellU_eq_union, Finset.mem_union]
      left
      refine Finset.mem_image.mpr ⟨(i, decide (z i = 1)), Finset.mem_univ _, ?_⟩
      ext j
      rw [hz j]
      simp only [signedAxisVec, PiLp.smul_apply, smul_eq_mul, stdBasis_apply, boolSign]
      by_cases hji : j = i
      · subst hji
        rcases hzi with h1 | h1 <;> simp [h1]
      · simp [hji, hother j hji]
    · have h4 : ∑ i : Fin 4, (2 * z i + 1) ^ 2 = 4 := by
        have hreal : ∑ i : Fin 4, (2 * (z i : ℝ) + 1) ^ 2 = 4 := by
          have : ∀ i : Fin 4, (2 * (z i : ℝ) + 1) ^ 2 = 4 * (v i) ^ 2 := by
            intro i
            rw [hz i]
            ring
          simp_rw [this, ← Finset.mul_sum, hsq]
          ring
        have hcast : ((∑ i : Fin 4, (2 * z i + 1) ^ 2 : ℤ) : ℝ) = (4 : ℤ) := by
          push_cast
          exact hreal
        exact_mod_cast hcast
      have hge1 : ∀ i : Fin 4, 1 ≤ (2 * z i + 1) ^ 2 := fun i => by
        have hne : 2 * z i + 1 ≠ 0 := by omega
        have hpos : 0 < (2 * z i + 1) ^ 2 := sq_pos_of_ne_zero hne
        omega
      have heq1 : ∀ i : Fin 4, (2 * z i + 1) ^ 2 = 1 := by
        intro i
        have hsum : ∑ j : Fin 4, ((2 * z j + 1) ^ 2 - 1) = 0 := by
          rw [Finset.sum_sub_distrib, h4]
          simp
        have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ (2 * z j + 1) ^ 2 - 1 :=
          fun j _ => by linarith [hge1 j]
        have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
        omega
      rw [shellU_eq_union, Finset.mem_union]
      right
      refine Finset.mem_image.mpr ⟨fun i => decide (z i = 0), Finset.mem_univ _, ?_⟩
      ext i
      rw [hz i]
      have hzi : z i = 0 ∨ z i = -1 := by
        have hi := heq1 i
        have : (2 * z i + 1 - 1) * (2 * z i + 1 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2 <;> [left; right] <;> omega
      simp only [halfSignVec, WithLp.ofLp_toLp, boolSign]
      rcases hzi with hz0 | hz1
      · simp [hz0]
      · simp [hz1]; norm_num

/-! ## 2. Exact Product Formula and Lower Bound `-1/3` for `shellM` -/

private lemma cos_add_cos_sub (a b : ℝ) :
    Real.cos (a + b) + Real.cos (a - b) = 2 * Real.cos a * Real.cos b := by
  rw [Real.cos_add, Real.cos_sub]; ring

private lemma sum_bool_cos_add (a b : ℝ) :
    ∑ s : Bool, Real.cos (a + boolSign s * b) = 2 * Real.cos a * Real.cos b := by
  rw [Fintype.sum_bool]
  have h1 : a + boolSign true * b = a + b := by simp [boolSign]
  have h2 : a + boolSign false * b = a - b := by simp [boolSign]; ring
  rw [h1, h2]
  exact cos_add_cos_sub a b

private lemma sum_cos_halfSigns (x : E4) :
    ∑ ε : Fin 4 → Bool, Real.cos (Real.pi * ∑ i : Fin 4, boolSign (ε i) * x i) =
      16 * ∏ i : Fin 4, Real.cos (Real.pi * x i) := by
  let e : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      invFun := fun ε => (ε 0, ε 1, ε 2, ε 3)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ε => by
        funext i
        fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, Fin.sum_univ_four, Fin.prod_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set a := Real.pi * x 0
  set b := Real.pi * x 1
  set c := Real.pi * x 2
  set d := Real.pi * x 3
  have harg : ∀ s0 s1 s2 s3 : Bool,
      Real.pi * (boolSign s0 * x 0 + boolSign s1 * x 1 + boolSign s2 * x 2 + boolSign s3 * x 3) =
        ((boolSign s0 * a + boolSign s1 * b) + boolSign s2 * c) + boolSign s3 * d := by
    intro s0 s1 s2 s3; ring
  have h0 : ∑ s0 : Bool, Real.cos (boolSign s0 * a) = 2 * Real.cos a := by
    rw [Fintype.sum_bool]
    have ht : boolSign true * a = a := by simp [boolSign]
    have hf : boolSign false * a = -a := by simp [boolSign]
    rw [ht, hf, Real.cos_neg]; ring
  simp_rw [harg, sum_bool_cos_add, ← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [sum_bool_cos_add, ← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [sum_bool_cos_add, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [h0]
  ring

/-- Product formula from Section 3:
`M(x) = (∑ c_i² - 2 + 4 ∏ c_i) / 6` where `c_i = cos(π x_i)`. -/
theorem shellM_product_formula (x : E4) :
    shellM x =
      ((∑ i : Fin 4, Real.cos (Real.pi * x i) ^ 2) - 2 +
        4 * ∏ i : Fin 4, Real.cos (Real.pi * x i)) / 6 := by
  rw [shellM, shellU_eq_union, Finset.sum_union disjoint_shellAxes_shellHalfSigns]
  have haxes : ∑ u ∈ shellAxes, Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ) =
      4 * (∑ i : Fin 4, Real.cos (Real.pi * x i) ^ 2) - 8 := by
    rw [shellAxes, Finset.sum_image (fun a _ b _ h => signedAxisVec_injective h)]
    rw [Fintype.sum_prod_type]
    have hpair : ∀ i : Fin 4,
        ∑ s : Bool, Real.cos (2 * Real.pi * ⟪x, signedAxisVec i s⟫_ℝ) =
          4 * Real.cos (Real.pi * x i) ^ 2 - 2 := by
      intro i
      rw [Fintype.sum_bool]
      simp only [inner_signedAxisVec]
      have hpos : 2 * Real.pi * (boolSign true * x i) = 2 * (Real.pi * x i) := by simp [boolSign]; ring
      have hneg : 2 * Real.pi * (boolSign false * x i) = -(2 * (Real.pi * x i)) := by simp [boolSign]; ring
      rw [hpos, hneg, Real.cos_neg, Real.cos_two_mul]
      ring
    simp_rw [hpair, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
    ring
  have hhalf : ∑ u ∈ shellHalfSigns, Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ) =
      16 * ∏ i : Fin 4, Real.cos (Real.pi * x i) := by
    rw [shellHalfSigns, Finset.sum_image (fun a _ b _ h => halfSignVec_injective h)]
    have heq : ∀ ε : Fin 4 → Bool,
        2 * Real.pi * ⟪x, halfSignVec ε⟫_ℝ = Real.pi * ∑ i : Fin 4, boolSign (ε i) * x i := by
      intro ε
      rw [inner_halfSignVec]
      ring
    simp_rw [heq]
    exact sum_cos_halfSigns x
  rw [haxes, hhalf]
  ring

private lemma four_cos_decomp (c0 c1 c2 c3 : ℝ) :
    c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + 4 * (c0 * c1 * c2 * c3) =
      (|c0| - |c1|) ^ 2 + (|c2| - |c3|) ^ 2 +
      2 * (|c0| * |c1|) * (1 - |c2| * |c3|) +
      2 * (|c2| * |c3|) * (1 - |c0| * |c1|) +
      4 * (c0 * c1 * c2 * c3 + |c0| * |c1| * |c2| * |c3|) := by
  have s0 : |c0| ^ 2 = c0 ^ 2 := sq_abs c0
  have s1 : |c1| ^ 2 = c1 ^ 2 := sq_abs c1
  have s2 : |c2| ^ 2 = c2 ^ 2 := sq_abs c2
  have s3 : |c3| ^ 2 = c3 ^ 2 := sq_abs c3
  nlinarith

private lemma four_cos_ineq (c0 c1 c2 c3 : ℝ)
    (h0 : |c0| ≤ 1) (h1 : |c1| ≤ 1) (h2 : |c2| ≤ 1) (h3 : |c3| ≤ 1) :
    0 ≤ c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + 4 * (c0 * c1 * c2 * c3) := by
  rw [four_cos_decomp]
  have habs01 : |c0| * |c1| ≤ 1 := by nlinarith [abs_nonneg c0, abs_nonneg c1]
  have habs23 : |c2| * |c3| ≤ 1 := by nlinarith [abs_nonneg c2, abs_nonneg c3]
  have hprod : 0 ≤ c0 * c1 * c2 * c3 + |c0| * |c1| * |c2| * |c3| := by
    have := neg_abs_le (c0 * c1 * c2 * c3)
    simp only [abs_mul] at this
    linarith
  have t1 : 0 ≤ (|c0| - |c1|) ^ 2 := sq_nonneg _
  have t2 : 0 ≤ (|c2| - |c3|) ^ 2 := sq_nonneg _
  have t3 : 0 ≤ 2 * (|c0| * |c1|) * (1 - |c2| * |c3|) := by
    nlinarith [mul_nonneg (abs_nonneg c0) (abs_nonneg c1)]
  have t4 : 0 ≤ 2 * (|c2| * |c3|) * (1 - |c0| * |c1|) := by
    nlinarith [mul_nonneg (abs_nonneg c2) (abs_nonneg c3)]
  linarith

private lemma four_cos_eq_zero_iff (c0 c1 c2 c3 : ℝ)
    (h0 : |c0| ≤ 1) (h1 : |c1| ≤ 1) (h2 : |c2| ≤ 1) (h3 : |c3| ≤ 1) :
    c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + 4 * (c0 * c1 * c2 * c3) = 0 ↔
      (c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0) ∨
      (|c0| = 1 ∧ |c1| = 1 ∧ |c2| = 1 ∧ |c3| = 1 ∧ c0 * c1 * c2 * c3 = -1) := by
  constructor
  · intro hzero
    rw [four_cos_decomp] at hzero
    have habs01 : |c0| * |c1| ≤ 1 := by nlinarith [abs_nonneg c0, abs_nonneg c1]
    have habs23 : |c2| * |c3| ≤ 1 := by nlinarith [abs_nonneg c2, abs_nonneg c3]
    have hprod : 0 ≤ c0 * c1 * c2 * c3 + |c0| * |c1| * |c2| * |c3| := by
      have := neg_abs_le (c0 * c1 * c2 * c3)
      simp only [abs_mul] at this
      linarith
    have t1 : 0 ≤ (|c0| - |c1|) ^ 2 := sq_nonneg _
    have t2 : 0 ≤ (|c2| - |c3|) ^ 2 := sq_nonneg _
    have t3 : 0 ≤ 2 * (|c0| * |c1|) * (1 - |c2| * |c3|) := by
      nlinarith [mul_nonneg (abs_nonneg c0) (abs_nonneg c1)]
    have t4 : 0 ≤ 2 * (|c2| * |c3|) * (1 - |c0| * |c1|) := by
      nlinarith [mul_nonneg (abs_nonneg c2) (abs_nonneg c3)]
    have e1 : (|c0| - |c1|) ^ 2 = 0 := by linarith
    have e2 : (|c2| - |c3|) ^ 2 = 0 := by linarith
    have e3 : 2 * (|c0| * |c1|) * (1 - |c2| * |c3|) = 0 := by linarith
    have e4 : 2 * (|c2| * |c3|) * (1 - |c0| * |c1|) = 0 := by linarith
    have e5 : c0 * c1 * c2 * c3 + |c0| * |c1| * |c2| * |c3| = 0 := by linarith
    have heq01 : |c0| = |c1| := sub_eq_zero.mp (sq_eq_zero_iff.mp e1)
    have heq23 : |c2| = |c3| := sub_eq_zero.mp (sq_eq_zero_iff.mp e2)
    by_cases hc0 : c0 = 0
    · left
      have hc1 : c1 = 0 := abs_eq_zero.mp (by rw [← heq01, hc0, abs_zero])
      have hc23 : |c2| * |c3| = 0 := by rw [hc0, abs_zero, zero_mul] at e4; linarith
      have hc2 : c2 = 0 := abs_eq_zero.mp (mul_self_eq_zero.mp (by rw [← heq23] at hc23; exact hc23))
      have hc3 : c3 = 0 := abs_eq_zero.mp (by rw [← heq23, hc2, abs_zero])
      exact ⟨hc0, hc1, hc2, hc3⟩
    · right
      have hc01_ne : |c0| * |c1| ≠ 0 := by rw [← heq01]; exact mul_self_ne_zero.mpr (abs_ne_zero.mpr hc0)
      have habs23_eq : |c2| * |c3| = 1 := by
        have : (|c0| * |c1|) * (1 - |c2| * |c3|) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hc01_ne
        · linarith
      have habs01_eq : |c0| * |c1| = 1 := by
        have : (|c2| * |c3|) * (1 - |c0| * |c1|) = 0 := by linarith
        rw [habs23_eq, one_mul] at this
        linarith
      have h0' : |c0| = 1 := by nlinarith [abs_nonneg c0, abs_nonneg c1]
      have h1' : |c1| = 1 := by linarith
      have h2' : |c2| = 1 := by nlinarith [abs_nonneg c2, abs_nonneg c3]
      have h3' : |c3| = 1 := by linarith
      refine ⟨h0', h1', h2', h3', ?_⟩
      rw [h0', h1', h2', h3'] at e5
      linarith
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨h0', h1', h2', h3', hprod⟩)
    · norm_num
    · have s0 : c0 ^ 2 = 1 := by rw [← sq_abs, h0']; norm_num
      have s1 : c1 ^ 2 = 1 := by rw [← sq_abs, h1']; norm_num
      have s2 : c2 ^ 2 = 1 := by rw [← sq_abs, h2']; norm_num
      have s3 : c3 ^ 2 = 1 := by rw [← sq_abs, h3']; norm_num
      linarith

/-- `M(x) ≥ -1/3` everywhere on `ℝ⁴`. -/
theorem shellM_ge_neg_one_third (x : E4) : -(1 / 3 : ℝ) ≤ shellM x := by
  rw [shellM_product_formula, Fin.sum_univ_four, Fin.prod_univ_four]
  have h := four_cos_ineq
    (Real.cos (Real.pi * x 0)) (Real.cos (Real.pi * x 1))
    (Real.cos (Real.pi * x 2)) (Real.cos (Real.pi * x 3))
    (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
  linarith

/-- `M(x) = -1/3` if and only if `x ∈ P \ D`. -/
theorem shellM_eq_neg_one_third_iff (x : E4) : shellM x = -(1 / 3 : ℝ) ↔ x ∈ dualMinusD4 := by
  rw [shellM_product_formula, Fin.sum_univ_four, Fin.prod_univ_four]
  have heq0 : ((Real.cos (Real.pi * x 0) ^ 2 + Real.cos (Real.pi * x 1) ^ 2 +
      Real.cos (Real.pi * x 2) ^ 2 + Real.cos (Real.pi * x 3) ^ 2) - 2 +
      4 * (Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
        Real.cos (Real.pi * x 2) * Real.cos (Real.pi * x 3))) / 6 = -(1 / 3 : ℝ) ↔
      Real.cos (Real.pi * x 0) ^ 2 + Real.cos (Real.pi * x 1) ^ 2 +
      Real.cos (Real.pi * x 2) ^ 2 + Real.cos (Real.pi * x 3) ^ 2 +
      4 * (Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
        Real.cos (Real.pi * x 2) * Real.cos (Real.pi * x 3)) = 0 := by
    constructor <;> intro h <;> linarith
  rw [heq0, four_cos_eq_zero_iff _ _ _ _
    (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)]
  constructor
  · rintro (⟨hc0, hc1, hc2, hc3⟩ | ⟨h0', h1', h2', h3', hprod⟩)
    · have hall_half : ∀ i : Fin 4, ∃ z : ℤ, x i = (z : ℝ) + 1 / 2 := by
        intro i
        have hci : Real.cos (Real.pi * x i) = 0 := by
          fin_cases i <;> assumption
        rw [Real.cos_eq_zero_iff] at hci
        obtain ⟨k, hk⟩ := hci
        refine ⟨k, ?_⟩
        have : Real.pi * x i = Real.pi * ((k : ℝ) + 1 / 2) := by linarith
        exact mul_left_cancel₀ Real.pi_ne_zero this
      choose z hz using hall_half
      refine ⟨Or.inr ⟨z, hz⟩, ?_⟩
      rintro ⟨w, hw, _⟩
      have h0' := (hz 0).symm.trans (hw 0)
      have h2' : ((2 * (w 0 - z 0) : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
      have hint : 2 * (w 0 - z 0) = 1 := by exact_mod_cast h2'
      omega
    · have hall_one : ∀ i : Fin 4, |Real.cos (Real.pi * x i)| = 1 := by
        intro i; fin_cases i <;> assumption
      have hall_int : ∀ i : Fin 4, ∃ z : ℤ, x i = (z : ℝ) := by
        intro i
        have hci := hall_one i
        rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hci
        rcases hci with hpos | hneg
        · rw [Real.cos_eq_one_iff] at hpos
          obtain ⟨k, hk⟩ := hpos
          refine ⟨2 * k, ?_⟩
          have : Real.pi * x i = Real.pi * ((2 * k : ℤ) : ℝ) := by push_cast; linarith
          exact mul_left_cancel₀ Real.pi_ne_zero this
        · rw [Real.cos_eq_neg_one_iff] at hneg
          obtain ⟨k, hk⟩ := hneg
          refine ⟨2 * k + 1, ?_⟩
          have : Real.pi * x i = Real.pi * ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
          exact mul_left_cancel₀ Real.pi_ne_zero this
      choose z hz using hall_int
      refine ⟨Or.inl ⟨z, hz⟩, ?_⟩
      rintro ⟨w, hw, heven⟩
      have hzw : z = w := by
        funext i
        have : (z i : ℝ) = (w i : ℝ) := (hz i).symm.trans (hw i)
        exact_mod_cast this
      subst hzw
      have hcos_int : ∀ i : Fin 4, Real.cos (Real.pi * x i) = (-1 : ℝ) ^ (z i) := fun i => by
        rw [hz i, mul_comm, Real.cos_int_mul_pi]
      have hprod_one : Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
          Real.cos (Real.pi * x 2) * Real.cos (Real.pi * x 3) = 1 := by
        rw [hcos_int 0, hcos_int 1, hcos_int 2, hcos_int 3]
        have : (-1 : ℝ) ^ z 0 * (-1 : ℝ) ^ z 1 * (-1 : ℝ) ^ z 2 * (-1 : ℝ) ^ z 3 =
            (-1 : ℝ) ^ (∑ i : Fin 4, z i) := by
          rw [Fin.sum_univ_four]
          repeat rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        rw [this]
        obtain ⟨k, hk⟩ := heven
        rw [hk, ← two_mul, zpow_mul]
        norm_num
      linarith
  · rintro ⟨hdual, hnotD4⟩
    rcases hdual with ⟨z, hz⟩ | ⟨z, hz⟩
    · right
      have hcos_int : ∀ i : Fin 4, Real.cos (Real.pi * x i) = (-1 : ℝ) ^ (z i) := fun i => by
        rw [hz i, mul_comm, Real.cos_int_mul_pi]
      have habs1 : ∀ i : Fin 4, |Real.cos (Real.pi * x i)| = 1 := fun i => by
        rw [hcos_int i, abs_zpow, abs_neg, abs_one, one_zpow]
      have hodd : Odd (∑ i : Fin 4, z i) := by
        rcases Int.even_or_odd (∑ i : Fin 4, z i) with he | ho
        · exact absurd ⟨z, hz, he⟩ hnotD4
        · exact ho
      refine ⟨habs1 0, habs1 1, habs1 2, habs1 3, ?_⟩
      rw [hcos_int 0, hcos_int 1, hcos_int 2, hcos_int 3]
      have : (-1 : ℝ) ^ z 0 * (-1 : ℝ) ^ z 1 * (-1 : ℝ) ^ z 2 * (-1 : ℝ) ^ z 3 =
          (-1 : ℝ) ^ (∑ i : Fin 4, z i) := by
        rw [Fin.sum_univ_four]
        repeat rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      rw [this]
      obtain ⟨k, hk⟩ := hodd
      rw [hk, zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    · left
      have hall0 : ∀ i : Fin 4, Real.cos (Real.pi * x i) = 0 := fun i => by
        rw [hz i, Real.cos_eq_zero_iff]
        refine ⟨z i, ?_⟩
        ring
      exact ⟨hall0 0, hall0 1, hall0 2, hall0 3⟩

/-! ## 3. Uniform Shell Measure, `shellH`, and `symWorstL` -/

private lemma finset_sum_dirac_univ {α : Type*} (s : Finset α) (p : α → E4) :
    (∑ a ∈ s, Measure.dirac (p a)) Set.univ = (s.card : ℝ≥0∞) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, ih, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one, add_comm]

private lemma integral_finset_sum_dirac {α : Type*} (s : Finset α) (p : α → E4) (f : E4 → ℝ) :
    ∫ y, f y ∂(∑ a ∈ s, Measure.dirac (p a)) = ∑ a ∈ s, f (p a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h2 : Integrable f (∑ b ∈ s, Measure.dirac (p b)) := by
      clear ih ha a
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact (integrable_dirac (by simp)).add_measure iht
    have h1 : Integrable f (Measure.dirac (p a)) := integrable_dirac (by simp)
    rw [integral_add_measure h1 h2, integral_dirac, ih]

lemma uniformDilatedShell_isEvenProb (s : ℝ) : IsEvenProb (uniformDilatedShell s) := by
  constructor
  · constructor
    rw [uniformDilatedShell, Measure.smul_apply, finset_sum_dirac_univ, shellU_card, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · rw [uniformDilatedShell]
    have hm : Measurable (fun x : E4 => -x) := measurable_neg
    rw [Measure.map_smul]
    swap
    · exact hm.aemeasurable
    congr 1
    have hmap_sum : ∀ (t : Finset E4),
        (∑ u ∈ t, Measure.dirac (s • u)).map (fun x : E4 => -x) =
          ∑ u ∈ t, Measure.dirac (-(s • u)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        ext S hS
        rw [Measure.map_apply hm hS, Measure.add_apply, Measure.add_apply,
          ← Measure.map_apply hm hS, ← Measure.map_apply hm hS, Measure.map_dirac' hm, ih]
    rw [hmap_sum]
    simp_rw [← smul_neg]
    refine Finset.sum_bij (fun u _ => -u) (fun u hu => neg_mem_shellU hu)
      (fun u _ v _ h => neg_inj.mp h) (fun u hu => ⟨-u, neg_mem_shellU hu, neg_neg u⟩)
      (fun u _ => rfl)

lemma uniformShell_eq_dilated_one : uniformShell = uniformDilatedShell 1 := by
  simp [uniformShell, uniformDilatedShell]

lemma uniformShell_isEvenProb : IsEvenProb uniformShell := by
  rw [uniformShell_eq_dilated_one]
  exact uniformDilatedShell_isEvenProb 1

lemma fourierCos_uniformDilatedShell (s : ℝ) (x : E4) :
    fourierCos (uniformDilatedShell s) x = shellM (s • x) := by
  rw [fourierCos, uniformDilatedShell, integral_smul_measure]
  rw [integral_finset_sum_dirac shellU (fun u => s • u)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, shellM, one_div]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [inner_smul_right, inner_smul_left]
  simp [mul_assoc, mul_left_comm]

lemma fourierCos_uniformShell (x : E4) : fourierCos uniformShell x = shellM x := by
  rw [uniformShell_eq_dilated_one, fourierCos_uniformDilatedShell, one_smul]

theorem shellH_nonneg (x : E4) : 0 ≤ shellH x := by
  rw [shellH]
  linarith [shellM_ge_neg_one_third x]

theorem shellH_admissible : Admissible shellH := by
  refine ⟨shellH_nonneg, uniformShell, uniformShell_isEvenProb, fun ξ => ?_⟩
  rw [shellH, weightOf, fourierCos_uniformShell]

theorem shellH_eq_zero_iff (x : E4) : shellH x = 0 ↔ x ∈ dualMinusD4 := by
  rw [shellH, ← shellM_eq_neg_one_third_iff]
  constructor <;> intro h <;> linarith

/-- Part 1 identity of Theorem 3: `L(r) = H((1 + r) e₁)`. -/
theorem symWorstL_eq_shellH (r : ℝ) : symWorstL r = shellH ((1 + r) • stdBasis 0) := by
  rw [symWorstL, shellH, shellM_product_formula, Fin.sum_univ_four, Fin.prod_univ_four]
  have h0 : ((1 + r) • stdBasis 0) 0 = 1 + r := by simp [stdBasis_apply]
  have h1 : ((1 + r) • stdBasis 0) 1 = 0 := by simp [stdBasis_apply]
  have h2 : ((1 + r) • stdBasis 0) 2 = 0 := by simp [stdBasis_apply]
  have h3 : ((1 + r) • stdBasis 0) 3 = 0 := by simp [stdBasis_apply]
  rw [h0, h1, h2, h3]
  have hpi : Real.pi * (1 + r) = Real.pi * r + Real.pi := by ring
  rw [hpi, Real.cos_add_pi]
  simp only [mul_zero, Real.cos_zero, one_pow, mul_one, neg_sq]
  ring

/-! ## 4. Orthogonal Symmetries of `U` (Signed Permutations & Hadamard) -/

/-- Underlying map of a signed coordinate permutation. -/
def signedPermFun (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) (v : E4) : E4 :=
  WithLp.toLp 2 (fun i => boolSign (s i) * v (σ i))

/-- Signed coordinate permutation `v ↦ (s_i v_{σ i})_i` as a linear isometry equivalence of `ℝ⁴`. -/
def signedPerm (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) : E4 ≃ₗᵢ[ℝ] E4 where
  toFun := signedPermFun σ s
  invFun := signedPermFun σ.symm (fun i => s (σ.symm i))
  left_inv v := by
    ext i
    simp only [signedPermFun, WithLp.ofLp_toLp, Equiv.symm_apply_apply]
    have : boolSign (s (σ.symm i)) * (boolSign (s (σ.symm i)) * v (σ (σ.symm i))) =
        (boolSign (s (σ.symm i)) ^ 2) * v i := by
      rw [Equiv.apply_symm_apply]; ring
    rw [this, boolSign_sq, one_mul]
  right_inv v := by
    ext i
    simp only [signedPermFun, WithLp.ofLp_toLp, Equiv.symm_apply_apply]
    have : boolSign (s i) * (boolSign (s i) * v i) = (boolSign (s i) ^ 2) * v i := by ring
    rw [this, boolSign_sq, one_mul]
  map_add' u v := by ext i; simp [signedPermFun, mul_add]
  map_smul' c v := by ext i; simp [signedPermFun, mul_left_comm]
  norm_map' v := by
    change ‖signedPermFun σ s v‖ = ‖v‖
    have hsq : ‖signedPermFun σ s v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_E4, norm_sq_E4]
      simp only [signedPermFun, WithLp.ofLp_toLp, mul_pow, boolSign_sq, one_mul]
      exact Equiv.sum_comp σ (fun i => (v i) ^ 2)
    nlinarith [norm_nonneg (signedPermFun σ s v), norm_nonneg v]

/-- Underlying map of the normalized order-4 Hadamard matrix `(1/2) H₄`. -/
def hadamard4Fun (v : E4) : E4 :=
  WithLp.toLp 2 ![
    (v 0 + v 1 + v 2 + v 3) / 2,
    (v 0 - v 1 + v 2 - v 3) / 2,
    (v 0 + v 1 - v 2 - v 3) / 2,
    (v 0 - v 1 - v 2 + v 3) / 2
  ]

/-- Normalized order-4 Hadamard matrix `(1/2) H₄` as a linear isometry equivalence of `ℝ⁴`. -/
def hadamard4 : E4 ≃ₗᵢ[ℝ] E4 where
  toFun := hadamard4Fun
  invFun := hadamard4Fun
  left_inv v := by
    ext i
    fin_cases i <;> simp [hadamard4Fun] <;> ring
  right_inv v := by
    ext i
    fin_cases i <;> simp [hadamard4Fun] <;> ring
  map_add' u v := by
    ext i
    fin_cases i <;> simp [hadamard4Fun] <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [hadamard4Fun] <;> ring
  norm_map' v := by
    change ‖hadamard4Fun v‖ = ‖v‖
    have hsq : ‖hadamard4Fun v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_E4, norm_sq_E4, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [hadamard4Fun, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    nlinarith [norm_nonneg (hadamard4Fun v), norm_nonneg v]

lemma signedPerm_preserves_dualD4 (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) {x : E4}
    (hx : x ∈ dualD4) : signedPerm σ s x ∈ dualD4 := by
  rcases hx with ⟨z, hz⟩ | ⟨z, hz⟩
  · refine Or.inl ⟨fun i => (if s i then 1 else -1) * z (σ i), fun i => ?_⟩
    change boolSign (s i) * x (σ i) = _
    rw [hz]
    cases hsi : s i <;> simp [hsi, boolSign]
  · refine Or.inr ⟨fun i => if s i then z (σ i) else -z (σ i) - 1, fun i => ?_⟩
    change boolSign (s i) * x (σ i) = _
    rw [hz]
    cases hsi : s i <;> simp [hsi, boolSign] <;> push_cast <;> ring

lemma signedPerm_isShellSymmetry (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) :
    IsShellSymmetry (signedPerm σ s) := by
  rw [IsShellSymmetry, shellU_eq_shortestShell]
  ext v
  simp only [Set.mem_image, shortestShell, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨hu_dual, hu_norm⟩, rfl⟩
    exact ⟨signedPerm_preserves_dualD4 σ s hu_dual, by rw [LinearIsometryEquiv.norm_map, hu_norm]⟩
  · rintro ⟨hv_dual, hv_norm⟩
    refine ⟨(signedPerm σ s).symm v, ⟨?_, ?_⟩, LinearIsometryEquiv.apply_symm_apply _ _⟩
    · have hinv : (signedPerm σ s).symm v = signedPerm σ.symm (fun i => s (σ.symm i)) v := rfl
      rw [hinv]
      exact signedPerm_preserves_dualD4 _ _ hv_dual
    · rw [LinearIsometryEquiv.norm_map, hv_norm]

lemma hadamard4_preserves_dualD4 {x : E4} (hx : x ∈ dualD4) : hadamard4 x ∈ dualD4 := by
  rcases hx with ⟨z, hz⟩ | ⟨z, hz⟩
  · by_cases hev : Even (z 0 + z 1 + z 2 + z 3)
    · obtain ⟨k, hk⟩ := hev
      have hk' : (z 0 : ℝ) + z 1 + z 2 + z 3 = 2 * (k : ℝ) := by
        have : (z 0 : ℝ) + z 1 + z 2 + z 3 = (k : ℝ) + (k : ℝ) := by exact_mod_cast hk
        linarith
      refine Or.inl ⟨![k, k - z 1 - z 3, k - z 2 - z 3, k - z 1 - z 2], fun i => ?_⟩
      change (hadamard4Fun x) i = _
      fin_cases i <;>
        simp only [hadamard4Fun, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hz] <;> push_cast <;> linarith
    · have hodd : Odd (z 0 + z 1 + z 2 + z 3) := Int.not_even_iff_odd.mp hev
      obtain ⟨k, hk⟩ := hodd
      have hk' : (z 0 : ℝ) + z 1 + z 2 + z 3 = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
      refine Or.inr ⟨![k, k - z 1 - z 3, k - z 2 - z 3, k - z 1 - z 2], fun i => ?_⟩
      change (hadamard4Fun x) i = _
      fin_cases i <;>
        simp only [hadamard4Fun, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hz] <;> push_cast <;> linarith
  · by_cases hev : Even (z 0 + z 1 + z 2 + z 3)
    · obtain ⟨k, hk⟩ := hev
      have hk' : (z 0 : ℝ) + z 1 + z 2 + z 3 = 2 * (k : ℝ) := by
        have : (z 0 : ℝ) + z 1 + z 2 + z 3 = (k : ℝ) + (k : ℝ) := by exact_mod_cast hk
        linarith
      refine Or.inl ⟨![k + 1, k - z 1 - z 3, k - z 2 - z 3, k - z 1 - z 2], fun i => ?_⟩
      change (hadamard4Fun x) i = _
      fin_cases i <;>
        simp only [hadamard4Fun, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hz] <;> push_cast <;> linarith
    · have hodd : Odd (z 0 + z 1 + z 2 + z 3) := Int.not_even_iff_odd.mp hev
      obtain ⟨k, hk⟩ := hodd
      have hk' : (z 0 : ℝ) + z 1 + z 2 + z 3 = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
      refine Or.inr ⟨![k + 1, k - z 1 - z 3, k - z 2 - z 3, k - z 1 - z 2], fun i => ?_⟩
      change (hadamard4Fun x) i = _
      fin_cases i <;>
        simp only [hadamard4Fun, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hz] <;> push_cast <;> linarith

lemma hadamard4_isShellSymmetry : IsShellSymmetry hadamard4 := by
  rw [IsShellSymmetry, shellU_eq_shortestShell]
  ext v
  simp only [Set.mem_image, shortestShell, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨hu_dual, hu_norm⟩, rfl⟩
    exact ⟨hadamard4_preserves_dualD4 hu_dual, by rw [LinearIsometryEquiv.norm_map, hu_norm]⟩
  · rintro ⟨hv_dual, hv_norm⟩
    refine ⟨hadamard4 v, ⟨hadamard4_preserves_dualD4 hv_dual, ?_⟩, ?_⟩
    · rw [LinearIsometryEquiv.norm_map, hv_norm]
    · exact hadamard4.right_inv v

lemma isShellSymmetry_trans {g₁ g₂ : E4 ≃ₗᵢ[ℝ] E4}
    (h₁ : IsShellSymmetry g₁) (h₂ : IsShellSymmetry g₂) :
    IsShellSymmetry (g₁.trans g₂) := by
  rw [IsShellSymmetry] at h₁ h₂ ⊢
  rw [LinearIsometryEquiv.coe_trans, Set.image_comp, h₁, h₂]

/-- Transitivity of orthogonal symmetries of `U` on `U`. -/
theorem shellU_transitive {u : E4} (hu : u ∈ shellU) :
    ∃ g : E4 ≃ₗᵢ[ℝ] E4, IsShellSymmetry g ∧ g (stdBasis 0) = u := by
  rw [shellU_eq_union, Finset.mem_union] at hu
  rcases hu with h | h
  · rcases Finset.mem_image.mp h with ⟨⟨i, s⟩, _, rfl⟩
    refine ⟨signedPerm (Equiv.swap 0 i) (fun _ => s), signedPerm_isShellSymmetry _ _, ?_⟩
    ext j
    change boolSign s * stdBasis 0 (Equiv.swap 0 i j) = boolSign s * stdBasis i j
    by_cases hji : j = i
    · subst hji; simp [stdBasis_apply]
    · have hne : Equiv.swap 0 i j ≠ 0 := by
        intro heq
        have := congrArg (Equiv.swap 0 i) heq
        simp at this
        exact hji this
      simp [stdBasis_apply, hji, hne]
  · rcases Finset.mem_image.mp h with ⟨ε, _, rfl⟩
    refine ⟨hadamard4.trans (signedPerm (Equiv.refl _) ε),
      isShellSymmetry_trans hadamard4_isShellSymmetry (signedPerm_isShellSymmetry _ _), ?_⟩
    ext j
    change boolSign (ε j) * (hadamard4Fun (stdBasis 0)) j = boolSign (ε j) / 2
    fin_cases j <;>
      simp [hadamard4Fun, stdBasis_apply] <;> ring

lemma shellM_comp_sym {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsShellSymmetry g) (x : E4) :
    shellM (g x) = shellM x := by
  rw [shellM, shellM]
  congr 1
  have hbij : ∀ u ∈ shellU, g.symm u ∈ shellU := by
    intro u hu
    have hu' : u ∈ g '' (shellU : Set E4) := by rw [hg]; exact hu
    rcases hu' with ⟨v, hv, rfl⟩
    simpa using hv
  refine Finset.sum_bij (fun u _ => g.symm u) hbij (fun _ _ _ _ h => g.symm.injective h)
    (fun v hv => ⟨g v, by
      have : g v ∈ g '' (shellU : Set E4) := ⟨v, hv, rfl⟩
      rw [hg] at this; exact this, g.symm_apply_apply v⟩) ?_
  intro u _
  have hinner : ⟪g x, u⟫_ℝ = ⟪x, g.symm u⟫_ℝ := by
    calc ⟪g x, u⟫_ℝ = ⟪g x, g (g.symm u)⟫_ℝ := by rw [g.apply_symm_apply]
      _ = ⟪x, g.symm u⟫_ℝ := g.inner_map_map x (g.symm u)
  rw [hinner]

lemma shellH_comp_sym {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsShellSymmetry g) (x : E4) :
    shellH (g x) = shellH x := by
  simp [shellH, shellM_comp_sym hg]

lemma shellM_periodic {v : E4} (hv : v ∈ D4) (x : E4) : shellM (x + v) = shellM x := by
  rcases hv with ⟨z, hz, heven⟩
  rw [shellM_product_formula, shellM_product_formula, Fin.sum_univ_four, Fin.sum_univ_four,
    Fin.prod_univ_four, Fin.prod_univ_four]
  have hcos : ∀ i : Fin 4, Real.cos (Real.pi * (x + v) i) = (-1 : ℝ) ^ (z i) * Real.cos (Real.pi * x i) := by
    intro i
    change Real.cos (Real.pi * (x i + v i)) = _
    rw [hz i, mul_add, mul_comm Real.pi (z i : ℝ), Real.cos_add_int_mul_pi]
  have hsq : ∀ i : Fin 4, Real.cos (Real.pi * (x + v) i) ^ 2 = Real.cos (Real.pi * x i) ^ 2 := by
    intro i
    rw [hcos i, mul_pow]
    have : ((-1 : ℝ) ^ (z i)) ^ 2 = 1 := by
      rcases Int.even_or_odd (z i) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, ← two_mul, zpow_mul]; norm_num
      · rw [hk, zpow_add₀ (by norm_num), zpow_mul]; norm_num
    rw [this, one_mul]
  have hprod : Real.cos (Real.pi * (x + v) 0) * Real.cos (Real.pi * (x + v) 1) *
      Real.cos (Real.pi * (x + v) 2) * Real.cos (Real.pi * (x + v) 3) =
      Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
      Real.cos (Real.pi * x 2) * Real.cos (Real.pi * x 3) := by
    rw [hcos 0, hcos 1, hcos 2, hcos 3]
    have hsign : (-1 : ℝ) ^ (z 0) * (-1 : ℝ) ^ (z 1) * (-1 : ℝ) ^ (z 2) * (-1 : ℝ) ^ (z 3) = 1 := by
      have : (-1 : ℝ) ^ (z 0) * (-1 : ℝ) ^ (z 1) * (-1 : ℝ) ^ (z 2) * (-1 : ℝ) ^ (z 3) =
          (-1 : ℝ) ^ (∑ i : Fin 4, z i) := by
        rw [Fin.sum_univ_four]
        repeat rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      rw [this]
      obtain ⟨k, hk⟩ := heven
      rw [hk, ← two_mul, zpow_mul]
      norm_num
    calc _ = ((-1 : ℝ) ^ z 0 * (-1 : ℝ) ^ z 1 * (-1 : ℝ) ^ z 2 * (-1 : ℝ) ^ z 3) *
            (Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) *
             Real.cos (Real.pi * x 2) * Real.cos (Real.pi * x 3)) := by ring
      _ = _ := by rw [hsign, one_mul]
  rw [hsq 0, hsq 1, hsq 2, hsq 3, hprod]

lemma shellH_periodic {v : E4} (hv : v ∈ D4) (x : E4) : shellH (x + v) = shellH x := by
  simp [shellH, shellM_periodic hv]

/-! ## 5. General Properties of Admissible Weights and `costI` / `worstCost` -/

lemma fourierCos_abs_le_one {μ : Measure E4} [IsProbabilityMeasure μ] (ξ : E4) :
    |fourierCos μ ξ| ≤ 1 := by
  rw [fourierCos]
  calc |∫ x, Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) ∂μ|
      ≤ ∫ x, |Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _x, (1 : ℝ) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (integrable_const 1) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
    _ = 1 := by simp

lemma weightOf_le_one {μ : Measure E4} [IsProbabilityMeasure μ] (ξ : E4) :
    weightOf μ ξ ≤ 1 := by
  rw [weightOf]
  have := (abs_le.mp (fourierCos_abs_le_one (μ := μ) ξ)).2
  linarith

lemma admissible_le_one {h : E4 → ℝ} (hh : Admissible h) (ξ : E4) : h ξ ≤ 1 := by
  rcases hh with ⟨_, lam, ⟨hprob, _⟩, hlam⟩
  rw [hlam ξ]
  exact weightOf_le_one ξ

lemma fourierCos_continuous {μ : Measure E4} [IsFiniteMeasure μ] :
    Continuous (fourierCos μ) := by
  refine continuous_of_dominated
    (fun ξ => (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable)
    (fun ξ => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _)
    (integrable_const 1)
    (ae_of_all _ fun x =>
      Real.continuous_cos.comp
        (continuous_const.mul (continuous_id.inner continuous_const)))

lemma admissible_continuous {h : E4 → ℝ} (hh : Admissible h) : Continuous h := by
  rcases hh with ⟨_, lam, ⟨hprob, _⟩, hlam⟩
  have heq : h = fun ξ => (1 + 3 * fourierCos lam ξ) / 4 := funext hlam
  rw [heq]
  exact (continuous_const.add (continuous_const.mul fourierCos_continuous)).div_const 4

lemma admissible_rescale {h : E4 → ℝ} (hh : Admissible h) (c : ℝ) :
    Admissible (fun ξ => h (c • ξ)) := by
  rcases hh with ⟨hnn, lam, ⟨hprob, heven⟩, hlam⟩
  have hm : Measurable (fun x : E4 => c • x) := measurable_const_smul c
  have hprob_map : IsProbabilityMeasure (lam.map (fun x => c • x)) := by
    constructor
    rw [Measure.map_apply hm MeasurableSet.univ]
    simp
  refine ⟨fun ξ => hnn (c • ξ), lam.map (fun x => c • x), ⟨hprob_map, ?_⟩, fun ξ => ?_⟩
  · rw [Measure.map_map measurable_neg hm]
    have hcomm : (fun x : E4 => -x) ∘ (fun x : E4 => c • x) =
        (fun x : E4 => c • x) ∘ (fun x : E4 => -x) := funext fun x => by simp
    rw [hcomm, ← Measure.map_map hm measurable_neg, heven]
  · dsimp only
    rw [hlam (c • ξ), weightOf, weightOf, fourierCos, fourierCos]
    have hcont : Continuous (fun y : E4 => Real.cos (2 * Real.pi * ⟪ξ, y⟫_ℝ)) :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))
    have hmap_int :
        (∫ y, Real.cos (2 * Real.pi * ⟪ξ, y⟫_ℝ) ∂lam.map (fun x : E4 => c • x)) =
          ∫ x, Real.cos (2 * Real.pi * ⟪ξ, c • x⟫_ℝ) ∂lam :=
      integral_map hm.aemeasurable hcont.aestronglyMeasurable
    have heq_int :
        (∫ x, Real.cos (2 * Real.pi * ⟪c • ξ, x⟫_ℝ) ∂lam) =
          ∫ x, Real.cos (2 * Real.pi * ⟪ξ, c • x⟫_ℝ) ∂lam := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      have hin : ⟪c • ξ, x⟫_ℝ = ⟪ξ, c • x⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right]
      rw [hin]
    rw [hmap_int, heq_int]

lemma admissible_convex_comb {h₁ h₂ : E4 → ℝ} (hh₁ : Admissible h₁) (hh₂ : Admissible h₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Admissible (fun ξ => (1 - t) * h₁ ξ + t * h₂ ξ) := by
  rcases hh₁ with ⟨hnn₁, lam₁, ⟨hp₁, he₁⟩, hl₁⟩
  rcases hh₂ with ⟨hnn₂, lam₂, ⟨hp₂, he₂⟩, hl₂⟩
  let lam : Measure E4 := ENNReal.ofReal (1 - t) • lam₁ + ENNReal.ofReal t • lam₂
  have hprob : IsProbabilityMeasure lam := by
    constructor
    simp only [lam, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0]
    simp
  refine ⟨fun ξ => by nlinarith [hnn₁ ξ, hnn₂ ξ], lam, ⟨hprob, ?_⟩, fun ξ => ?_⟩
  · ext S hS
    have hm : Measurable (fun x : E4 => -x) := measurable_neg
    simp only [lam]
    rw [Measure.map_apply hm hS, Measure.add_apply, Measure.add_apply,
      Measure.smul_apply, Measure.smul_apply, Measure.smul_apply, Measure.smul_apply,
      ← Measure.map_apply hm hS, ← Measure.map_apply hm hS, he₁, he₂]
  · dsimp only
    rw [hl₁ ξ, hl₂ ξ, weightOf, weightOf, weightOf, fourierCos, fourierCos, fourierCos]
    have hcont : Continuous (fun x : E4 => Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ)) :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))
    have hint₁ : Integrable (fun x => Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ)) (ENNReal.ofReal (1 - t) • lam₁) :=
      (Integrable.of_bound hcont.aestronglyMeasurable 1
        (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).smul_measure ENNReal.ofReal_ne_top
    have hint₂ : Integrable (fun x => Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ)) (ENNReal.ofReal t • lam₂) :=
      (Integrable.of_bound hcont.aestronglyMeasurable 1
        (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).smul_measure ENNReal.ofReal_ne_top
    simp only [lam]
    rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht0, smul_eq_mul, smul_eq_mul]
    ring

lemma costI_le_of_admissible (κ : Measure E4) [IsFiniteMeasure κ]
    {h : E4 → ℝ} (hh : Admissible h) :
    costI κ ≤ ∫ ξ, h ξ ∂κ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨h', hh', rfl⟩
    exact integral_nonneg hh'.1
  · exact ⟨h, hh, rfl⟩

lemma worstCost_le_of_admissible (r : ℝ) {h : E4 → ℝ} (hh : Admissible h) :
    worstCost r ≤ sSup (h '' shellNeighborhood r) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨h', hh', rfl⟩
    by_cases hne : (shellNeighborhood r).Nonempty
    · obtain ⟨ξ, hξ⟩ := hne
      have hbdd : BddAbove (h' '' shellNeighborhood r) :=
        ⟨1, by rintro _ ⟨x, _, rfl⟩; exact admissible_le_one hh' x⟩
      exact (hh'.1 ξ).trans (le_csSup hbdd ⟨ξ, hξ, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
  · exact ⟨h, hh, rfl⟩

lemma costI_le_worstCost (κ : Measure E4) [IsProbabilityMeasure κ] (r : ℝ)
    (hsupp : κ (shellNeighborhood r)ᶜ = 0) :
    costI κ ≤ worstCost r := by
  have hne : {v : ℝ | ∃ h : E4 → ℝ, Admissible h ∧ v = sSup (h '' shellNeighborhood r)}.Nonempty :=
    ⟨sSup (shellH '' shellNeighborhood r), shellH, shellH_admissible, rfl⟩
  apply le_csInf hne
  rintro v ⟨h, hh, rfl⟩
  refine (costI_le_of_admissible κ hh).trans ?_
  have hbdd : BddAbove (h '' shellNeighborhood r) :=
    ⟨1, by rintro _ ⟨x, _, rfl⟩; exact admissible_le_one hh x⟩
  have hae : ∀ᵐ ξ ∂κ, h ξ ≤ sSup (h '' shellNeighborhood r) := by
    filter_upwards [ae_iff.mpr hsupp] with ξ hξ
    exact le_csSup hbdd ⟨ξ, by simpa using hξ, rfl⟩
  have hint : Integrable h κ :=
    Integrable.of_bound (admissible_continuous hh).aestronglyMeasurable 1
      (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hh.1 ξ)]
        exact admissible_le_one hh ξ)
  calc ∫ ξ, h ξ ∂κ ≤ ∫ _ξ, sSup (h '' shellNeighborhood r) ∂κ :=
        integral_mono_ae hint (integrable_const _) hae
    _ = sSup (h '' shellNeighborhood r) := by simp

end CheckerboardWeights
