-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.VariableGrid
public import Projected.Coset
import all Projected.CosetLimit

/-!
# Bravais fibers in the limit of variable row grids
Version 1.00. Part III, §7. Stabilization of the row and column labels
preserves simplicity and ternary closure under vague convergence.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality Filter

set_option autoImplicit false

namespace VariableGrid.Converges

variable {Y : ℕ → Config} {Z : Config} {g : ℕ → VariableGrid} {G : VariableGrid}
  {l : ∀ n, (Y n).Site → Label} {f : Z.Site → Label}

/-- Two sites approaching the same position eventually share a fiber.
Their short difference would generate too many sites in a fixed window. -/
private theorem injective_pos (hv : Config.Vague Y Z) (hg : Converges g G)
    (hY : ∀ n, (g n).Coordinates (Y n) (l n))
    (hB : ∀ n, BravaisFibers (Y n) (g n).a) : Function.Injective Z.pos := by
  intro i j heq
  by_contra hne
  obtain ⟨s, u, v, hs, huv, hu, hw⟩ := collision_subsequence hv hne heq
  let x (n : ℕ) := (Y (s n)).pos (u n)
  let y (n : ℕ) := (Y (s n)).pos (v n)
  have hf : ∀ᶠ n in atTop, sameFiber (g (s n)).a (y n) (x n) :=
    (hg.comp hs).eventually_sameFiber (Y := Y ∘ s) (l := fun n => l (s n))
      (fun n => hY (s n)) hw hu (Eventually.of_forall fun n => ⟨v n, rfl⟩)
      (Eventually.of_forall fun n => ⟨u n, rfl⟩) (sameFiber.refl _ _)
  obtain ⟨C, _, hC⟩ := vague_window_bound hv (‖Z.pos i‖ + 1)
  obtain ⟨M, hM⟩ := exists_nat_gt C
  have hsmall : ∀ᶠ n in atTop, ∀ m : Fin M,
      ‖x n + (m.val : ℝ) • (y n - x n)‖ < ‖Z.pos i‖ + 1 := by
    refine Filter.eventually_all.mpr fun m => ?_
    have hl := (hu.add ((hw.sub hu).const_smul (m.val : ℝ))).norm
    rw [sub_self, smul_zero, add_zero] at hl
    exact hl.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨n, hn, hmn, hcount⟩ := (hf.and (hsmall.and (hs.eventually hC))).exists
  have hcard := bravais_window_card ((hB (s n)).at_site (u n))
    ⟨u n, sameFiber.refl _ _⟩ ⟨v n, hn⟩ (huv n) hmn
  exact (hcount.trans hM).not_ge (Nat.cast_le.mpr hcard)

/-- Approximate three occurrences in one fiber and pass their ternary
combination to the limit in that same fiber. -/
private theorem fiber_sub_add (hv : Config.Vague Y Z) (hg : Converges g G)
    (hY : ∀ n, (g n).Coordinates (Y n) (l n))
    (hB : ∀ n, BravaisFibers (Y n) (g n).a) (p : E4) (i j k : fiberAt Z G.a p) :
    ∃ r : fiberAt Z G.a p, Z.pos r.val = Z.pos i.val - Z.pos j.val + Z.pos k.val := by
  have hij : sameFiber G.a (Z.pos i.val) (Z.pos j.val) := fiberAt_horizontal i j
  have hkj : sameFiber G.a (Z.pos k.val) (Z.pos j.val) := fiberAt_horizontal k j
  obtain ⟨x, hx, hs⟩ := exists_site_tendsto hv i.val
  obtain ⟨y, hy, ht⟩ := exists_site_tendsto hv j.val
  obtain ⟨w, hw, hu⟩ := exists_site_tendsto hv k.val
  have hmem : Z.pos i.val - Z.pos j.val + Z.pos k.val ∈ Set.range Z.pos := by
    apply site_of_tendsto hv ((hx.sub hy).add hw)
    filter_upwards [hs, ht, hu, hg.eventually_sameFiber hY hx hy hs ht hij,
      hg.eventually_sameFiber hY hw hy hu ht hkj] with n hn hm hl hxy hwy
    exact (hB n).sub_add hn hm hl hxy hwy
  obtain ⟨r, hr⟩ := hmem
  refine ⟨⟨r, ?_⟩, hr⟩
  change sameFiber G.a (Z.pos r) p
  rw [hr]
  exact hij.sub_add k.property

/-- Every nonempty full fiber of the limiting variable grid is Bravais. -/
theorem bravais_of_full (hv : Config.Vague Y Z) (hg : Converges g G)
    (hY : ∀ n, (g n).Coordinates (Y n) (l n))
    (hB : ∀ n, BravaisFibers (Y n) (g n).a) (hf : G.Coordinates Z f)
    (full : ∀ z, FullFiber Z {i | f i = z} G.a ∧ Nonempty {i // f i = z}) :
    ∀ z, Bravais Z {i | f i = z} G.a := by
  have hinj := injective_pos hv hg hY hB
  intro z
  obtain ⟨hfull, ⟨i⟩⟩ := full z
  have he : {j | f j = z} = fiberAt Z G.a (Z.pos i.val) := by
    rw [← hf.fiber_eq, i.property]
  rw [he] at hfull ⊢
  exact bravais_of_ternary ⟨i.val, sameFiber.refl _ _⟩ G.orthonormal.linearIndependent
    hinj.injOn fiberAt_horizontal hfull (fiber_sub_add hv hg hY hB _)

end VariableGrid.Converges
end Projected
