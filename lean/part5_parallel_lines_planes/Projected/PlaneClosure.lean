-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.PlaneTransport
public import Projected.Coset
public import Projected.Comparison
public import Projected.FullLines

/-!
# Limits of arbitrary Bravais layers
Version 1.00. An initially empty or degenerating fiber cannot spoil the limiting planar description.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps Filter
open scoped InnerProductSpace Matrix Topology

def PlaneSystem (Z : Config) : Prop :=
  ∃ (a : Pair) (p : E4) (f : Z.Site → Label),
    LinearIndependent ℝ a ∧ area a ≤ 1 ∧ PlanePair.Reduced a ∧ ‖a 0‖^2 ≤ ‖a 1‖^2 ∧
    Coordinates Z a p f ∧ ∀ z, Bravais Z {i | f i = z} a

theorem planeSystem_sort {Z : Config} {a : Pair} {p : E4} {f : Z.Site → Label}
    (hi : LinearIndependent ℝ a) (ha : area a ≤ 1) (hr : PlanePair.Reduced a)
    (hf : Coordinates Z a p f) (hb : ∀ z, Bravais Z {i | f i = z} a) : PlaneSystem Z := by
  rcases le_total (‖a 0‖^2) (‖a 1‖^2) with h|h
  · exact ⟨a,p,f,hi,ha,hr,h,hf,hb⟩
  let b : Pair := ![a 1,a 0]
  have he : area b = area a := by
    simp [area,b,real_inner_comm (a 0) (a 1),mul_comm]
  have hi' := area_pos_iff.mp (he.symm ▸ area_pos_iff.mpr hi : 0 < area b)
  refine ⟨b,p,fun i => (f i).swap,hi',he.trans_le ha,?_,h,?_,?_⟩
  · intro j
    change |⟪a 1,a 0⟫_ℝ| ≤ _
    rw [real_inner_comm]
    fin_cases j
    · exact hr 1
    · exact hr 0
  · exact fun i => ⟨(hf i).2,(hf i).1⟩
  · intro z
    have heq : {i | (f i).swap = z} = {i | f i = z.swap} := by
      ext i
      exact ⟨fun h => by simpa using congrArg Prod.swap (show (f i).swap = z from h),
        fun h => by simpa using congrArg Prod.swap (show f i = z.swap from h)⟩
    rw [heq]
    obtain ⟨d,hd,ho,hs⟩ := hb z.swap
    refine ⟨d,hd,fun i k => ?_,hs⟩
    fin_cases k
    · exact ho i 1
    · exact ho i 0

/-- The limit statement before the spectral comparison of distinct fibers. -/
theorem plane_closure : Limiting (fun n => Planes false (step n)) PlaneSystem := by
  intro n X t Z hn hx hv _ hg
  choose a hi hu hint hb using fun k => initial_planes (hx k).2
  obtain ⟨s,b,A,h⟩ := planeGrid_limit_basis hn hi hu hint hv hg
  have hvs := hv.comp h.strictMono.tendsto_atTop
  let Y (k : ℕ) := (X (s k)).translate (t (s k))
  have hy (k i) : IntegralOn (Y k) (b k i) := (h.integral k i).translate _
  have hB (k) : BravaisFibers (Y k) (b k) := (hb (s k)).transport _ (h.range_eq k)
  have hinj := injective_of_bravais_limit (X := Y) hvs h.tendsto hy hB
  obtain ⟨j⟩ := gap_site hg
  obtain ⟨f,hf⟩ := coordinates_of_integral h.limit_integral j
  refine planeSystem_sort h.limit_independent h.area_le h.limit_reduced hf ?_
  intro z
  obtain ⟨hfull,⟨i⟩⟩ := limiting_full hg h.limit_independent h.area_le hf z
  have he : {i | f i = z} = fiberAt Z A (Z.pos i.val) := by
    rw [← hf.fiber_eq, i.property]
  rw [he] at hfull ⊢
  have hne : (fiberAt Z A (Z.pos i.val)).Nonempty := ⟨i.val,sameFiber.refl _ _⟩
  exact bravais_of_ternary hne h.limit_independent hinj.injOn fiberAt_horizontal hfull
    (fiber_sub_add_of_bravais_limit (X := Y) hvs h.tendsto hy hB _)

/-- The remaining exact planar classification, separated from the proved
compactness, displacement and uniformity statements. -/
def PlaneClassification : Prop :=
  ∀ Z : Config, Z.TranslationBounded → Z.UnitGap → PlaneSystem Z → Single Z

theorem planes_of_classification (hp : PlaneClassification) : PlaneStep :=
  fun n X t Z hn hx hv ht hg => hp Z ht hg (plane_closure n X t Z hn hx hv ht hg)

theorem comparison_one_of_classification (hp : PlaneClassification) : MainOne :=
  comparison_one_of_steps full_line_step (planes_of_classification hp)

end Projected
