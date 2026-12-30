-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Weights
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# A continuous vector assignment from a single admissible weight

Use the kernel as a semi-inner product on finitely supported real coefficients.
Completion identifies vectors at distance zero. The image of the point masses is
continuous, so its closed linear span is separable.
-/

@[expose] public section
noncomputable section

namespace Annular

open UniformSpace TopologicalSpace
open scoped InnerProductSpace

/-- Formal real linear combinations of the vertices, with the prescribed pairings. -/
@[instance_reducible]
private def gramCore {X : Type} {K : Matrix X X ℝ} (hK : K.PosSemidef) :
    PreInnerProductSpace.Core ℝ (X →₀ ℝ) where
  inner f g := f.sum fun x a => g.sum fun y b => a * K x y * b
  conj_inner_symm f g := by
    rw [Finsupp.sum_comm]
    simp only [RCLike.conj_to_real, Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have he : K y x = K x y := by simpa using hK.isHermitian.apply x y
    rw [he]
    ring
  re_inner_nonneg f := by simpa using hK.2 f
  add_left _ _ _ := by
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add, add_mul]
  smul_left _ _ _ := by
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, ← mul_assoc]

private theorem hilbert_of_gram {X : Type} {K : Matrix X X ℝ} (hK : K.PosSemidef) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (u : X → H), ∀ x y, ⟪u x, u y⟫_ℝ = K x y := by
  let _ := gramCore hK
  let _ : SeminormedAddCommGroup (X →₀ ℝ) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ (X →₀ ℝ) := .ofCore (gramCore hK)
  let δ (x : X) : X →₀ ℝ := Finsupp.single x 1
  refine ⟨Completion (X →₀ ℝ), inferInstance, inferInstance, inferInstance,
    fun x => (δ x : Completion (X →₀ ℝ)), fun x y => ?_⟩
  rw [Completion.inner_coe]
  change ((δ x).sum fun i a => (δ y).sum fun j b => a * K i j * b) = K x y
  simp [δ]

private theorem continuous_of_kernel {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h : V → ℝ} (hh : Admissible h) {u : V → H}
    (hu : ∀ x y, ⟪u x, u y⟫_ℝ = kernel h (x - y)) : Continuous u := by
  have hn (x : V) : ‖u x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hu, sub_self, kernel, hh.zero]
    norm_num
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  have hd (y : V) : dist (u y) (u x) = Real.sqrt (2 - 2 * kernel h (y - x)) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, hn, hn, hu]
    ring_nf
  simp only [hd]
  have hc : Continuous (fun y => Real.sqrt (2 - 2 * kernel h (y - x))) := by
    unfold kernel
    have := hh.cont
    fun_prop
  have ht := hc.tendsto x
  norm_num [kernel, hh.zero] at ht
  exact ht

/-- The kernel of an admissible weight is the Gram kernel of a continuous
unit vector assignment in a separable real Hilbert space. -/
theorem Admissible.continuous_vectors {h : V → ℝ} (hh : Admissible h) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : SeparableSpace H) (u : V → H), Continuous u ∧
      (∀ x, ‖u x‖ = 1) ∧ (∀ x y, ⟪u x, u y⟫_ℝ = kernel h (x - y)) := by
  let K := Matrix.of fun x y => kernel h (x - y)
  have hK : K.PosSemidef :=
    Matrix.posSemidef_iff_submatrix_finset.mpr fun s => hh.pd s Subtype.val
  obtain ⟨H, _, _, _, u, hu⟩ := hilbert_of_gram hK
  have hc := continuous_of_kernel hh (u := u) hu
  let S := Submodule.span ℝ (Set.range u)
  let v (x : V) : S.topologicalClosure :=
    ⟨u x, S.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self x))⟩
  have hs : IsSeparable (S.topologicalClosure : Set H) :=
    ((isSeparable_range hc).span (R := ℝ)).closure
  refine ⟨S.topologicalClosure, inferInstance, inferInstance,
    S.isClosed_topologicalClosure.completeSpace_coe, hs.separableSpace, v,
    hc.subtype_mk _, ?_, hu⟩
  intro x
  change ‖u x‖ = 1
  have hx : ‖u x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hu]
    norm_num [K, kernel, hh.zero]
  nlinarith [norm_nonneg (u x)]

/-- Vanishing on the shifts forces equality at every edge, in either orientation. -/
theorem vectors_of_admissible {h : V → ℝ} {A : Set V} (hh : Admissible h)
    (hz : ∀ x ∈ A, h x = 0) : Vectors A := by
  obtain ⟨H, _, _, _, _, u, hc, hn, hu⟩ := hh.continuous_vectors
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, u, ?_, hn, ?_, ?_⟩
  · exact hc.aestronglyMeasurable
  · intro x y
    rw [hu, kernel]
    linarith [(hh.bounds (x - y)).1]
  · intro x y he
    have hxy : h (x - y) = 0 := by
      rcases he with hxy | hyx
      · exact hz _ hxy
      · rw [← hh.even, neg_sub]
        exact hz _ hyx
    rw [hu, kernel, hxy]
    norm_num

end Annular
