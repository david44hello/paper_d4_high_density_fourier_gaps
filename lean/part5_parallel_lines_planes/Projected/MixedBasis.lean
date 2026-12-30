-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.MixedClose
public import Projected.PlaneClosure
public import Projected.SharpDisk

/-!
# A reduced transverse basis for mixed planar limits
Version 1.00. Transport all three fiber types through reduction and translation,
then order and orient the limiting pair before assigning its integer labels.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality Filter
open scoped InnerProductSpace Matrix Topology

set_option autoImplicit false

def MixedSystem (Z : Config) : Prop :=
  ∃ (a : Pair) (p : E4) (f : Z.Site → Label),
    LinearIndependent ℝ a ∧ area a ≤ 1 ∧ PlanePair.Reduced a ∧ ‖a 0‖ ^ 2 ≤ ‖a 1‖ ^ 2 ∧
    0 ≤ ⟪a 0, a 1⟫_ℝ ∧ Coordinates Z a p f ∧ ∀ z, FiberAllowed Z {i | f i = z} a true 0

variable {X : Config} {a b : Pair} {σ : ℝ}

private theorem initial_mixed (h : Planes true σ X) :
    ∃ a : Pair, LinearIndependent ℝ a ∧ area a ≤ 1 + σ ∧
      (∀ k, IntegralOn X (a k)) ∧ ∀ y, FiberAllowed X (fiberAt X a y) a true σ := by
  obtain ⟨a, p, f, hi, hu, hf, hb⟩ := h
  refine ⟨a, hi, hu, integralOn_of_plane_coords hf, ?_⟩
  intro y
  rcases (fiberAt X a y).eq_empty_or_nonempty with he | ⟨j, hj⟩
  · exact Or.inl he
  change sameFiber a (X.pos j) y at hj
  have he : fiberAt X a y = {i | f i = f j} := by
    ext i
    change sameFiber a (X.pos i) y ↔ f i = f j
    rw [← Coordinates.same hf]
    refine ⟨fun h => h.sub hj, fun h => ?_⟩
    simpa only [sub_add_cancel] using h.sub_add hj
  rw [he]
  exact hb (f j)

private theorem horizontal_eq_of_range (hr : Set.range (shift₂ b) = Set.range (shift₂ a)) :
    horizontal b = horizontal a :=
  funext fun _ => propext ⟨horizontal_of_range hr.symm.subset, horizontal_of_range hr.subset⟩

private theorem allowed_eq_of_horizontal (hh : horizontal b = horizontal a) (S : Set X.Site) :
    FiberAllowed X S b true σ = FiberAllowed X S a true σ := by
  unfold FiberAllowed Bravais Coset ShortPeriod OnGrid
  rw [hh]

/-- Translation moves the coset origin and the grid offset. The period and
the grid normal are horizontal for either basis of the reciprocal lattice. -/
private theorem transport_mixed (h : ∀ y, FiberAllowed X (fiberAt X a y) a true σ)
    (s : E4) (hr : Set.range (shift₂ b) = Set.range (shift₂ a)) (y : E4) :
    FiberAllowed (X.translate s) (fiberAt (X.translate s) b y) b true σ := by
  have hh := horizontal_eq_of_range hr
  have he : fiberAt (X.translate s) b y = fiberAt X a (y - s) := by
    ext i
    change horizontal b (X.pos i + s - y) ↔ horizontal a (X.pos i - (y - s))
    rw [hh, show X.pos i + s - y = X.pos i - (y - s) by abel]
  rw [allowed_eq_of_horizontal hh, he]
  rcases h (y - s) with hz | ⟨d, hi, ho, z, e, hz⟩ | ⟨_, hp | hg⟩
  · exact Or.inl hz
  · refine Or.inr (Or.inl ⟨d, hi, ho, z + s, e, fun w => ?_⟩)
    change X.pos (e w).val + s = _
    rw [hz, add_right_comm]
  · obtain ⟨v, hv, hn, hb, e, hper⟩ := hp
    refine Or.inr (Or.inr ⟨rfl, Or.inl ⟨v, hv, hn, hb, e, fun i => ?_⟩⟩)
    exact (congrArg (· + s) (hper i)).trans (add_right_comm _ _ _)
  · obtain ⟨v, hv, hn, hb, t, ht⟩ := hg
    refine Or.inr (Or.inr ⟨rfl, Or.inr ⟨v, hv, hn, hb, t + ⟪v, s⟫_ℝ, fun i => ?_⟩⟩)
    obtain ⟨m, hm⟩ := ht i
    refine ⟨m, ?_⟩
    change ⟪v, X.pos i.val + s⟫_ℝ = _
    rw [inner_add_right, hm, add_right_comm]

private theorem orient_reduced (hr : PlanePair.Reduced a) :
    ∃ b : Pair, area b = area a ∧ Set.range (shift₂ b) = Set.range (shift₂ a) ∧
      PlanePair.Reduced b ∧ ‖b 0‖ ^ 2 ≤ ‖b 1‖ ^ 2 ∧ 0 ≤ ⟪b 0, b 1⟫_ℝ := by
  obtain ⟨c, ha, hc, hred, hle⟩ : ∃ c : Pair, area c = area a ∧
      Set.range (shift₂ c) = Set.range (shift₂ a) ∧ PlanePair.Reduced c ∧
      ‖c 0‖ ^ 2 ≤ ‖c 1‖ ^ 2 := by
    rcases le_total (‖a 0‖ ^ 2) (‖a 1‖ ^ 2) with h | h
    · exact ⟨a, rfl, rfl, hr, h⟩
    refine ⟨![a 1, a 0], ?_, ?_, ?_, h⟩
    · simp [area, real_inner_comm (a 0) (a 1), mul_comm]
    · apply Set.Subset.antisymm <;> rintro _ ⟨⟨m, n⟩, rfl⟩ <;>
        exact ⟨(n, m), by simp [shift₂, add_comm]⟩
    · intro i
      change |⟪a 1, a 0⟫_ℝ| ≤ _
      rw [real_inner_comm]
      fin_cases i
      · exact hr 1
      · exact hr 0
  rcases le_total 0 ⟪c 0, c 1⟫_ℝ with h | h
  · exact ⟨c, ha, hc, hred, hle, h⟩
  refine ⟨![c 0, -c 1], ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ha]
    simp [area, inner_neg_right]
  · rw [← hc]
    apply Set.Subset.antisymm <;> rintro _ ⟨⟨m, n⟩, rfl⟩ <;>
      exact ⟨(m, -n), by simp [shift₂]⟩
  · intro i
    fin_cases i
    · simpa [inner_neg_right] using hred 0
    · simpa [inner_neg_right] using hred 1
  · simpa using hle
  · simpa [inner_neg_right] using h

/-- Each label is occupied and spans its horizontal plane by the unit gap.
The single-fiber closure theorem may then take a separate subsequence for it. -/
theorem mixed_closure : Limiting (fun n => Planes true (step n)) MixedSystem := by
  intro n X t Z hn hx hv _ hg
  choose a hi hu hint hb using fun k => initial_mixed (hx k).2
  obtain ⟨s, b, A, h⟩ := planeGrid_limit_basis hn hi hu hint hv hg
  let Y (k : ℕ) := (X (s k)).translate (t (s k))
  have hy (k i) : IntegralOn (Y k) (b k i) := (h.integral k i).translate _
  have hallowed (k y) : FiberAllowed (Y k) (fiberAt (Y k) (b k) y) (b k) true (step (n (s k))) :=
    transport_mixed (hb (s k)) _ (h.range_eq k) y
  obtain ⟨B, he, hr, hred, hle, hdot⟩ := orient_reduced h.limit_reduced
  have hI : LinearIndependent ℝ B := area_pos_iff.mp (he.symm ▸ area_pos_iff.mpr h.limit_independent)
  have hB (i) : IntegralOn Z (B i) := by
    obtain ⟨m, hm⟩ := hr.subset (mem_range_shift₂ B i)
    rw [← hm]
    exact IntegralOn.shift₂ h.limit_integral m
  obtain ⟨j⟩ := gap_site hg
  obtain ⟨f, hf⟩ := coordinates_of_integral hB j
  refine ⟨B, Z.pos j, f, hI, he.trans_le h.area_le, hred, hle, hdot, hf, ?_⟩
  intro z
  obtain ⟨hfull, ⟨⟨i, hiz⟩⟩⟩ := limiting_full hg hI (he.trans_le h.area_le) hf z
  have hh := horizontal_eq_of_range hr
  have hs : {j | f j = z} = fiberAt Z A (Z.pos i) := by
    rw [← hiz, hf.fiber_eq]
    unfold fiberAt sameFiber
    rw [hh]
  rw [hs] at hfull ⊢
  rw [allowed_eq_of_horizontal hh]
  unfold FullFiber at hfull
  rw [hh] at hfull
  exact mixed_fiber_limit (Y := Y) (hv.comp h.strictMono.tendsto_atTop) h.tendsto
    h.limit_independent (step_zero.comp (hn.comp h.strictMono.tendsto_atTop)) hy hallowed i hfull

end Projected
