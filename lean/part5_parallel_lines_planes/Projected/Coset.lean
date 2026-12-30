-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Planar
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Bravais fibers from ternary closure
Version 1.00. Local finiteness and full affine span give a lattice in the horizontal plane.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace Topology

set_option autoImplicit false

variable {X : Config} {S : Set X.Site} {a : Pair} {H : Submodule ℝ E4}

/-- Intersect the translated fiber with finite open windows about zero. -/
private theorem fiber_discrete (p : E4) (d : S → H)
    (hd : ∀ i, (d i : E4) = X.pos i.val - p) :
    IsDiscrete (Set.range d) := by
  have hfin (r : ℝ) : (Metric.ball (0 : H) r ∩ Set.range d).Finite := by
    have hf : {i : X.Site | ‖X.pos i - p‖ < r}.Finite := by
      simp only [sub_eq_add_neg]
      exact (X.translate (-p)).finite r
    apply ((hf.preimage (f := fun i : S => i.val) Subtype.val_injective.injOn).image d).subset
    rintro _ ⟨hx, i, rfl⟩
    refine ⟨i, ?_, rfl⟩
    change ‖X.pos i.val - p‖ < r
    rw [← hd i]
    change ‖d i‖ < r
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  apply isDiscrete_iff_nhdsWithin.mpr
  intro x hx
  have hx' : x ∈ Metric.ball (0 : H) (‖x‖ + 1) := by
    simpa only [Metric.mem_ball, dist_zero_right] using lt_add_one ‖x‖
  rw [← nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hx'))]
  exact (hfin _).isDiscrete.nhdsWithin _ ⟨hx', hx⟩

/-- A vector orthogonal to the translated fiber annihilates all site differences. -/
private theorem fiber_span (p : E4) (d : S → H)
    (hd : ∀ i, (d i : E4) = X.pos i.val - p)
    (hh : ∀ v : H, horizontal a v) (hfull : FullFiber X S a) :
    Submodule.span ℝ (Set.range d) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  by_contra hv0
  obtain ⟨i, j, hij⟩ := hfull v (hh v) (fun he => hv0 (Subtype.ext he))
  apply hij
  have hdiff : X.pos i.val - X.pos j.val = ((d i - d j : H) : E4) := by
    rw [Submodule.coe_sub, hd, hd]
    abel
  rw [hdiff]
  change ⟪v, d i - d j⟫_ℝ = 0
  exact Submodule.inner_left_of_mem_orthogonal (Submodule.sub_mem _
    (Submodule.subset_span (Set.mem_range_self i))
    (Submodule.subset_span (Set.mem_range_self j))) hv

/-- Use the same basis for real linear independence and integer coordinates. -/
private theorem lattice_labels (hH : Module.finrank ℝ H = 2)
    (L : Submodule ℤ H) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (b : Pair) (e : Label ≃ L), LinearIndependent ℝ b ∧
      (∀ k, b k ∈ H) ∧ ∀ z, ((e z : H) : E4) = shift₂ b z := by
  let B := Module.finBasisOfFinrankEq ℤ L ((ZLattice.rank ℝ L).trans hH)
  let b : Pair := fun k => ((B k : H) : E4)
  let e : Label ≃ L := (finTwoArrowEquiv ℤ).symm.trans B.equivFun.symm.toEquiv
  refine ⟨b, e, ?_, fun k => (B k : H).property, ?_⟩
  · have h := (B.ofZLatticeBasis ℝ L).linearIndependent.map' H.subtype H.ker_subtype
    simpa only [Function.comp_def, Module.Basis.ofZLatticeBasis_apply,
      Submodule.subtype_apply] using h
  · intro z
    change (((B.equivFun.symm ((finTwoArrowEquiv ℤ).symm z)) : H) : E4) = shift₂ b z
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, shift₂, Int.cast_smul_eq_zsmul]
    rfl

private theorem horizontal_iff_orthogonal (v : E4) :
    horizontal a v ↔ v ∈ (Submodule.span ℝ (Set.range a)).orthogonal := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hv u hu
    have hle : Submodule.span ℝ (Set.range a) ≤
        (Submodule.span ℝ ({v} : Set E4)).orthogonal := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hv i)
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hu)
  · exact fun h i => h _ (Submodule.subset_span (Set.mem_range_self i))

/-- A nonempty, simple, full horizontal fiber closed under `x - y + z` is Bravais. -/
theorem bravais_of_ternary (hne : S.Nonempty) (ha : LinearIndependent ℝ a)
    (hinj : Set.InjOn X.pos S)
    (hor : ∀ i j : S, horizontal a (X.pos i.val - X.pos j.val))
    (hfull : FullFiber X S a)
    (htern : ∀ i j k : S, ∃ l : S, X.pos l.val = X.pos i.val - X.pos j.val + X.pos k.val) :
    Bravais X S a := by
  let o : S := ⟨hne.some, hne.some_mem⟩
  let H := (Submodule.span ℝ (Set.range a)).orthogonal
  have hH : Module.finrank ℝ H = 2 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    rw [finrank_span_eq_card ha, Fintype.card_fin, finrank_euclideanSpace_fin]
  let d : S → H := fun i => ⟨_, (horizontal_iff_orthogonal _).mp (hor i o)⟩
  have hd (i : S) : (d i : E4) = X.pos i.val - X.pos o.val := rfl
  have hsub : ∀ x ∈ Set.range d, ∀ y ∈ Set.range d, x + -y ∈ Set.range d := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨l, hl⟩ := htern i j o
    refine ⟨l, Subtype.ext ?_⟩
    rw [Submodule.coe_add, Submodule.coe_neg, hd, hd, hd, hl]
    abel
  let L := (AddSubgroup.ofSub (Set.range d) ⟨_, Set.mem_range_self o⟩ hsub).toIntSubmodule
  have : DiscreteTopology L :=
    SetLike.isDiscrete_iff_discreteTopology.mp (fiber_discrete _ d hd)
  have : IsZLattice ℝ L :=
    ⟨fiber_span _ d hd (fun v => (horizontal_iff_orthogonal _).mpr v.property) hfull⟩
  have hi : Function.Injective d := by
    intro i j hij
    apply Subtype.ext
    apply hinj i.property j.property
    exact sub_left_inj.mp (congrArg (fun v : H => (v : E4)) hij)
  let f : S ≃ L := Equiv.ofInjective d hi
  have hf (i : S) : (f i : H) = d i := rfl
  obtain ⟨b, e, hb, hhor, he⟩ := lattice_labels hH L
  refine ⟨b, hb, fun k => (horizontal_iff_orthogonal _).mpr (hhor k),
    X.pos o.val, e.trans f.symm, fun z => ?_⟩
  calc
    X.pos ((e.trans f.symm) z).val =
        X.pos o.val + ((f (f.symm (e z)) : H) : E4) := by
          rw [Equiv.trans_apply, hf, hd]
          abel
    _ = X.pos o.val + shift₂ b z := by rw [f.apply_symm_apply, he]

end Projected
