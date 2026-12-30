-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Weights
public import Annular.GramBump
public import Mathlib.Analysis.Matrix.Order

/-!
# Finite interpolation of Gram data

Translate a positive definite bump by the differences of the finite configuration.
Schur multiplication and a change of variables in the quadratic form preserve
positive semidefiniteness. Disjointness controls the lower bound and makes every
prescribed sample exact, including samples outside the difference set.
-/

@[expose] public section
noncomputable section

namespace Annular
namespace GramInterpolation

open Filter
open scoped Classical Topology

/-- At any point, only translates with the same center may have nonzero values. -/
def DisjointTranslates (S : Finset V) (b : V → ℝ) : Prop :=
  ∀ {x y z : V}, x ∈ S → y ∈ S → b (z - x) ≠ 0 → b (z - y) ≠ 0 → x = y

/-- For finitely many centers one radius works for all pairs of distinct centers. -/
theorem exists_disjoint_bump (S : Finset V) :
    ∃ (r : ℝ) (b : V → ℝ), IsBump r b ∧ DisjointTranslates S b := by
  have hsep : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x y : S, dist (x : V) (y : V) < r + r → x = y := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases he : x = y
    · exact Eventually.of_forall fun _ _ => he
    have hd : 0 < dist (x : V) (y : V) := dist_pos.mpr (Subtype.coe_injective.ne he)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hd))] with r hr h
    change r < dist (x : V) (y : V) / 2 at hr
    linarith
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hs⟩ := (hpos.and hsep).exists
  obtain ⟨b, hb⟩ := exists_bump hr
  refine ⟨r, b, hb, ?_⟩
  intro x y z hx hy hbx hby
  refine congrArg Subtype.val (hs ⟨x, hx⟩ ⟨y, hy⟩ ?_)
  exact (dist_triangle_left x y z).trans_lt (by
    simpa only [dist_eq_norm] using add_lt_add (hb.small _ hbx) (hb.small _ hby))

/-- Sum each block of a positive semidefinite matrix, by repeating test coefficients
across the first index. -/
theorem block_sum_psd {κ ι : Type} [Fintype κ] [Fintype ι]
    {K : Matrix (κ × ι) (κ × ι) ℝ} (hK : K.PosSemidef) :
    (Matrix.of fun i j => ∑ u, ∑ v, K (u, i) (v, j)).PosSemidef := by
  let C : Matrix (κ × ι) ι ℝ := Matrix.of fun a i => if a.2 = i then 1 else 0
  have he : (Matrix.of fun i j => ∑ u, ∑ v, K (u, i) (v, j)) =
      C.conjTranspose * K * C := by
    ext i j
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, C, Fintype.sum_prod_type, mul_ite, ite_mul]
  rw [he]
  exact hK.conjTranspose_mul_mul_same C

variable {B : Finset V} {M : Matrix B B ℝ} {b : V → ℝ} {r : ℝ}

/-- The unnormalized linear combination of translates, keeping all ordered pairs. -/
def translatedSum (M : Matrix B B ℝ) (b : V → ℝ) (x : V) : ℝ :=
  ∑ i : B, ∑ j : B, M i j * b (x - ((i : V) - (j : V)))

/-- A finite kernel test is the block sum of the Schur product of the repeated
Gram matrix and a bump test on translated points. -/
theorem translatedSum_pd (hM : M.PosSemidef) (hb : PositiveKernel b) :
    PositiveKernel (translatedSum M b) := by
  intro ι _ p
  have h := (hM.submatrix (Prod.fst : B × ι → B)).hadamard
    (hb (B × ι) (fun a => p a.2 - (a.1 : V)))
  have he (i j : ι) (u v : B) :
      p i - (u : V) - (p j - (v : V)) = p i - p j - ((u : V) - (v : V)) := by abel
  simpa only [translatedSum, Matrix.hadamard_apply, Matrix.submatrix_apply,
    Matrix.of_apply, he] using block_sum_psd h

theorem translatedSum_continuous (M : Matrix B B ℝ) (hb : Continuous b) :
    Continuous (translatedSum M b) := by
  unfold translatedSum
  fun_prop

variable {S : Finset V}

/-- At a listed center exactly the pairs realizing that difference contribute. -/
theorem translatedSum_sample (M : Matrix B B ℝ) (hb : IsBump r b)
    (hd : DisjointTranslates S b) (hS : ∀ i j : B, (i : V) - (j : V) ∈ S)
    {x : V} (hx : x ∈ S) :
    translatedSum M b x = ∑ ij ∈ pairs B x, M ij.1 ij.2 := by
  unfold pairs
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : (i : V) - (j : V) = x
  · simp [he, hb.zero]
  have hz : b (x - ((i : V) - (j : V))) = 0 := by
    by_contra hn
    exact he (hd (hS i j) hx hn (by simp [hb.zero]))
  simp [he, hz]

/-- Only diagonal terms survive at the origin. -/
theorem translatedSum_zero (hM : Feasible M) (hb : IsBump r b)
    (hd : DisjointTranslates S b) (hS : ∀ i j : B, (i : V) - (j : V) ∈ S)
    (h0 : (0 : V) ∈ S) : translatedSum M b 0 = B.card := by
  rw [translatedSum_sample M hb hd hS h0, pairs, Finset.sum_filter, Fintype.sum_prod_type]
  simp [sub_eq_zero, hM.diag]

/-- For fixed first index at most one summand is nonzero. This retains the
Gram lower bound in each row, even away from the prescribed sample points. -/
theorem translatedSum_lower (hM : Feasible M) (hb : IsBump r b)
    (hd : DisjointTranslates S b) (hS : ∀ i j : B, (i : V) - (j : V) ∈ S) (x : V) :
    (B.card : ℝ) * -(1 / 3 : ℝ) ≤ translatedSum M b x := by
  calc
    _ = ∑ _i : B, -(1 / 3 : ℝ) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : ∃ j : B, b (x - ((i : V) - (j : V))) ≠ 0
      · obtain ⟨j, hj⟩ := h
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
        · refine le_trans ?_ (mul_le_mul_of_nonneg_right (hM.lower i j) (hb.nonneg _))
          have hu := kernel_le_origin hb.pd (x - ((i : V) - (j : V)))
          rw [hb.zero] at hu
          linarith
        · intro k _ hk
          have hz : b (x - ((i : V) - (k : V))) = 0 := by
            by_contra hn
            have he := hd (hS i k) (hS i j) hn hj
            exact hk (Subtype.ext (by simpa using he))
          rw [hz, mul_zero]
      · push Not at h
        simp [h]

/-- Convert a normalized positive definite kernel with the Gram lower bound
to a weight. The upper bound follows from the two-point test. -/
theorem admissible_of_kernel {k : V → ℝ} (hc : Continuous k) (hp : PositiveKernel k)
    (hz : k 0 = 1) (hl : ∀ x, -(1 / 3 : ℝ) ≤ k x) :
    Admissible (fun x => (1 + 3 * k x) / 4) := by
  refine ⟨by fun_prop, by norm_num [hz], fun x => by rw [kernel_even hp], ?_, ?_⟩
  · intro x
    have hu := kernel_le_origin hp x
    rw [hz] at hu
    constructor <;> linarith [hl x]
  · have he : kernel (fun x => (1 + 3 * k x) / 4) = k := by
      funext x
      unfold kernel
      ring
    rwa [he]

/-- Split the affine expression into the missing overlap and the paired terms. -/
theorem sample_formula (M : Matrix B B ℝ) (x : V) :
    (1 + 3 * ((∑ ij ∈ pairs B x, M ij.1 ij.2) / (B.card : ℝ))) / 4 =
      (1 - overlap B x) / 4 + contribution M x := by
  unfold overlap contribution
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring

end GramInterpolation

open GramInterpolation

/-- Interpolate a feasible finite Gram matrix on any prescribed finite set of shifts.
The origin and all differences are included among the separation centers. -/
theorem interpolate : Interpolation := by
  classical
  intro A B hB M hM
  let D := Finset.univ.image (fun ij : B × B => (ij.1 : V) - (ij.2 : V))
  let S := insert (0 : V) (A ∪ D)
  have hS (i j : B) : (i : V) - (j : V) ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ <|
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have h0 : (0 : V) ∈ S := Finset.mem_insert_self _ _
  have hcard : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  obtain ⟨r, b, hb, hd⟩ := exists_disjoint_bump S
  let k (x : V) := translatedSum M b x / (B.card : ℝ)
  have hc : Continuous k := (translatedSum_continuous M hb.cont).div_const _
  have hp : PositiveKernel k := kernel_div (translatedSum_pd hM.psd hb.pd) hcard.le
  have hz : k 0 = 1 := by
    unfold k
    rw [translatedSum_zero hM hb hd hS h0, div_self hcard.ne']
  have hl (x : V) : -(1 / 3 : ℝ) ≤ k x := by
    apply (le_div_iff₀ hcard).mpr
    rw [mul_comm]
    exact translatedSum_lower hM hb hd hS x
  refine ⟨_, admissible_of_kernel hc hp hz hl, ?_⟩
  intro x hx
  have hxS : x ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  unfold k
  rw [translatedSum_sample M hb hd hS hxS]
  exact sample_formula M x

end Annular
