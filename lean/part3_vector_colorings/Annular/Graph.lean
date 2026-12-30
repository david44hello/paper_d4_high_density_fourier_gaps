-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs

public import Annular.Weights

/-!
# A cyclic graph in an open annulus

The graph on thirteen residues with steps ±1, ±2, ±4 has no independent
four-set. We realize its edges by rational points and count incidences
with independent sets to obstruct fractional four-colorings.
-/

@[expose] public section
noncomputable section

namespace Annular
namespace Cyclic

open scoped Classical ENNReal

/-- The strict radial bounds and the open intervals on the first coordinate. -/
def shifts : Set V :=
  {x | 1 < ‖x‖ ∧ ‖x‖ < Real.sqrt 2 ∧
    ∃ z : ℤ, z % 13 ∈ ([1, 2, 4, 9, 11, 12] : List ℤ) ∧
      |1300 * x 0 - (z : ℝ)| < 1 / 100}

/-! ## Cyclic gaps -/

private theorem gap {i j : Fin 13} (hlt : i < j) (hne : ¬ Adj j i) :
    i.val + 3 ≤ j.val ∧ i.val + 4 ≠ j.val ∧
    i.val + 9 ≠ j.val ∧ j.val ≤ i.val + 10 := by
  unfold Adj at hne
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hne
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hne
  omega

/-- In cyclic order each gap is at least three and none can be four.
Four such gaps cannot sum to thirteen. -/
theorem independent_card_le (t : Finset (Fin 13)) (ht : Independent Adj (t : Set (Fin 13))) :
    t.card ≤ 3 := by
  by_contra! h
  let f : Fin 4 ↪o Fin 13 := t.orderEmbOfCardLe h
  have hm (i : Fin 4) : f i ∈ t := t.orderEmbOfCardLe_mem h i
  have hg (i j : Fin 4) (hij : i < j) :=
    gap (f.strictMono hij) (ht (hm j) (hm i))
  have hab := hg 0 1 (by decide)
  have hbc := hg 1 2 (by decide)
  have hcd := hg 2 3 (by decide)
  have had := hg 0 3 (by decide)
  omega

/-- An independent set can contain at most three of the indicated vertices,
even if the ambient graph has additional edges. -/
theorem independent_preimage_card_le {X : Type*} {E : X → X → Prop}
    {p : Fin 13 → X} (he : ∀ i j, Adj i j → E (p i) (p j))
    {s : Set X} (hs : Independent E s) :
    (Finset.univ.filter fun i => p i ∈ s).card ≤ 3 := by
  apply independent_card_le
  intro i j hi hj hij
  exact hs (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (he i j hij)

/-- Double counting on the thirteen vertices, allowing any index type for the
cover. Extended nonnegative weights also allow infinite total mass. -/
theorem tsum_mass_lower_bound {X ι : Type*} {E : X → X → Prop}
    {p : Fin 13 → X} (he : ∀ i j, Adj i j → E (p i) (p j))
    {s : ι → Set X} {w : ι → ℝ≥0∞} (hs : ∀ k, Independent E (s k))
    (hc : ∀ i, 1 ≤ ∑' k, if p i ∈ s k then w k else 0) :
    13 / 3 ≤ ∑' k, w k := by
  rw [ENNReal.div_le_iff (by norm_num) (by simp), mul_comm]
  calc
    (13 : ℝ≥0∞) = ∑' _i : Fin 13, (1 : ℝ≥0∞) := by simp [tsum_fintype]
    _ ≤ ∑' i : Fin 13, ∑' k, if p i ∈ s k then w k else 0 := tsum_le_tsum hc
    _ = ∑' k, ∑' i : Fin 13, if p i ∈ s k then w k else 0 := tsum_comm
    _ ≤ 3 * ∑' k, w k := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k => ?_
      rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast independent_preimage_card_le he (hs k)) zero_le

/-- The real-valued finite-cover bound for any graph containing the edges.
Only the vertices of the copy need to be covered. -/
theorem mass_lower_bound {X ι : Type*} [Fintype ι] {E : X → X → Prop}
    {p : Fin 13 → X} (he : ∀ i j, Adj i j → E (p i) (p j))
    {B : Set X} (hp : Set.range p ⊆ B) {s : ι → Set X} {w : ι → ℝ}
    (hc : Cover E B s w) : 13 / 3 ≤ ∑ k, w k := by
  have hcov (i : Fin 13) :
      1 ≤ ∑' k, if p i ∈ s k then ENNReal.ofReal (w k) else 0 := by
    have h := ENNReal.ofReal_le_ofReal (hc.covers (p i) (hp ⟨i, rfl⟩))
    rw [ENNReal.ofReal_sum_of_nonneg (by
      intro k _
      split
      · exact hc.nonneg k
      · exact le_rfl)] at h
    simpa [tsum_fintype, apply_ite ENNReal.ofReal] using h
  have hw : 0 ≤ ∑ k, w k := Finset.sum_nonneg fun k _ => hc.nonneg k
  apply (ENNReal.ofReal_le_ofReal_iff hw).mp
  rw [ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun k _ => hc.nonneg k)]
  simpa [tsum_fintype] using
    tsum_mass_lower_bound he (w := fun k => ENNReal.ofReal (w k)) hc.independent hcov

/-- The image itself is a finite witness to the failure of fractional four-coloring. -/
theorem not_fractionalFour {A : Set V} {p : Fin 13 → V}
    (he : ∀ i j, Adj i j → Edge A (p i) (p j)) : ¬ FractionalFour A := by
  intro h
  obtain ⟨ι, inst, s, w, hc, hw⟩ := h (Finset.univ.image p)
  have hp : Set.range p ⊆ (↑(Finset.univ.image p) : Set V) := by simp
  have := mass_lower_bound he hp hc
  linarith

/-! ## Rational coordinates and squared distances -/

/-- Rounded abscissas of a regular polygon of radius 982, visiting every
fourth vertex. The proof uses only the resulting integer inequalities. -/
def polygonX : Fin 13 → ℤ :=
  ![982, -348, -735, 870, 118, -953, 558, 558, -953, 118, 870, -735, -348]

/-- Corresponding rounded ordinates. -/
def polygonY : Fin 13 → ℤ :=
  ![0, 918, -651, -456, 975, -235, -808, 808, 235, -975, 456, 651, -918]

/-- Use a separate coordinate to encode the residue exactly. Translate the
polygon in the other two coordinates so that vertex zero is the origin. -/
def point (i : Fin 13) : V :=
  !₂[(i.val : ℝ) / 1300, ((polygonX i : ℝ) - 982) / 1300, (polygonY i : ℝ) / 1300, 0]

theorem point_first (i : Fin 13) : 1300 * point i 0 = (i.val : ℝ) := by
  change 1300 * ((i.val : ℝ) / 1300) = _
  ring

theorem point_injective : Function.Injective point := by
  intro i j hij
  have he : (i.val : ℝ) = (j.val : ℝ) := by rw [← point_first, hij, point_first]
  exact Fin.ext (by exact_mod_cast he)

private def squared (i j : Fin 13) : ℤ :=
  ((i.val : ℤ) - j.val) ^ 2 + (polygonX i - polygonX j) ^ 2 + (polygonY i - polygonY j) ^ 2

private theorem squared_bounds : ∀ i j : Fin 13, Adj i j →
    1300 ^ 2 < squared i j ∧ squared i j < 2 * 1300 ^ 2 := by
  unfold Adj
  decide +kernel

private theorem norm_sq (i j : Fin 13) :
    1300 ^ 2 * ‖point i - point j‖ ^ 2 = (squared i j : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ, point, squared]
  ring

/-- Both radial bounds are strict on every cyclic edge. -/
theorem edge_norm (i j : Fin 13) (hij : Adj i j) :
    1 < ‖point i - point j‖ ∧ ‖point i - point j‖ < Real.sqrt 2 := by
  have h : (1300 : ℝ) ^ 2 < (squared i j : ℝ) ∧
      (squared i j : ℝ) < 2 * 1300 ^ 2 := by
    exact_mod_cast squared_bounds i j hij
  rw [← norm_sq] at h
  constructor
  · apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg _)).mp
    linarith
  · apply Real.lt_sqrt_of_sq_lt
    linarith

/-! ## The open set and the obstruction -/

theorem shifts_isOpen : IsOpen shifts := by
  simp only [shifts, Set.ofPred_and, Set.ofPred_exists]
  refine (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter (isOpen_iUnion fun z => ?_))
  exact isOpen_const.inter (isOpen_lt (by fun_prop) continuous_const)

private theorem neg_mem_shifts {x : V} (hx : x ∈ shifts) : -x ∈ shifts := by
  obtain ⟨h₁, h₂, z, hz, ht⟩ := hx
  refine ⟨by simpa using h₁, by simpa using h₂, -z, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    omega
  · rw [PiLp.neg_apply, Int.cast_neg, mul_neg, neg_sub_neg, abs_sub_comm]
    exact ht

theorem shifts_symmetric (x : V) : -x ∈ shifts ↔ x ∈ shifts :=
  ⟨fun hx => by simpa using neg_mem_shifts hx, neg_mem_shifts⟩

theorem shifts_annulus (x : V) (hx : x ∈ shifts) :
    1 < ‖x‖ ∧ ‖x‖ < Real.sqrt 2 := ⟨hx.1, hx.2.1⟩

theorem edge_mem (i j : Fin 13) (hij : Adj i j) : point i - point j ∈ shifts := by
  obtain ⟨h₁, h₂⟩ := edge_norm i j hij
  refine ⟨h₁, h₂, (i.val : ℤ) - j.val, hij, ?_⟩
  rw [PiLp.sub_apply, mul_sub, point_first, point_first]
  norm_num

theorem shifts_nonempty : shifts.Nonempty :=
  ⟨_, edge_mem 1 0 (by unfold Adj; decide)⟩

theorem edge (i j : Fin 13) (hij : Adj i j) : Edge shifts (point i) (point j) :=
  Or.inl (edge_mem i j hij)

/-- On the given points the graph is induced. The residue read from a
coordinate difference cannot land in a band around a different integer. -/
theorem edge_iff (i j : Fin 13) : Edge shifts (point i) (point j) ↔ Adj i j := by
  refine ⟨fun he => ?_, edge i j⟩
  have hm : point i - point j ∈ shifts := by
    rcases he with h | h
    · exact h
    · simpa using neg_mem_shifts h
  obtain ⟨_, _, z, hz, ht⟩ := hm
  rw [PiLp.sub_apply, mul_sub, point_first, point_first] at ht
  have hlt : |((i.val : ℤ) - j.val) - z| < 1 := by
    exact_mod_cast ht.trans (by norm_num : (1 : ℝ) / 100 < 1)
  unfold Adj
  rw [sub_eq_zero.mp (Int.abs_lt_one_iff.mp hlt)]
  exact hz

/-- Consecutive vertices are joined, starting at the origin, so the finite
witness lies in the subgroup generated by the shifts as well. -/
theorem point_mem_closure (i : Fin 13) : point i ∈ AddSubgroup.closure shifts := by
  induction i using Fin.induction with
  | zero =>
    have h : point 0 = 0 := by
      ext j
      fin_cases j <;> norm_num [point, polygonX, polygonY]
    rw [h]
    exact zero_mem _
  | succ i ih =>
    have hadj : Adj i.succ i.castSucc := by simp [Adj]
    have hm : point i.succ - point i.castSucc ∈ AddSubgroup.closure shifts :=
      AddSubgroup.subset_closure (edge_mem _ _ hadj)
    simpa using add_mem hm ih

/-- The open intervals of zeros of the weight contain all our shifts. -/
theorem vanishes_on_shifts {h : V → ℝ}
    (hz : ∀ z : ℤ, z % 13 ∈ ([1, 2, 4, 9, 11, 12] : List ℤ) →
      ∀ x : V, |1300 * x 0 - (z : ℝ)| < 1 / 100 → h x = 0) :
    ∀ x ∈ shifts, h x = 0 := by
  rintro x ⟨_, _, z, hs, ht⟩
  exact hz z hs x ht

/-- An admissible weight with the stated intervals of zeros separates its
open shift set from fractional four-colorability. -/
theorem separation {h : V → ℝ} (ha : Admissible h)
    (hz : ∀ z : ℤ, z % 13 ∈ ([1, 2, 4, 9, 11, 12] : List ℤ) →
      ∀ x : V, |1300 * x 0 - (z : ℝ)| < 1 / 100 → h x = 0) :
    Separation h shifts point where
  admissible := ha
  isOpen := shifts_isOpen
  nonempty := shifts_nonempty
  symmetric := shifts_symmetric
  annulus := shifts_annulus
  vanishes := vanishes_on_shifts hz
  injective := point_injective
  edges := edge_mem
  mass := fun _ _ _ _ hc => mass_lower_bound edge Set.Subset.rfl hc
  no_four := not_fractionalFour edge

end Cyclic
end Annular
