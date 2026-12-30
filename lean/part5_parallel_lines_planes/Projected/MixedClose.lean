-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.FiberVague
public import Projected.PeriodClosure
public import Projected.CosetLimit
public import Projected.Coset

/-!
# Closure of the three alternatives on a single plane
Version 1.00. Follow one occupied fiber and choose its subsequence independently
of the other fibers. The limiting bounds include both endpoints.
-/

@[expose] public section
namespace Projected
open FourierGaps D4GaussianOptimality Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false

/-- In the restriction to a single plane, any occupied fiber contains all
occurrences. The original labeling therefore serves for each such fiber. -/
private theorem bravais_restrict {X : Config} {a : Pair} {p : E4}
    (hb : Bravais X (fiberAt X a p) a) :
    BravaisFibers (restrictConfig X (fiberAt X a p)) a := by
  intro q
  rcases (fiberAt (restrictConfig X (fiberAt X a p)) a q).eq_empty_or_nonempty with h | ⟨j, hj⟩
  · exact Or.inl h
  right
  change fiberAt X a p at j
  change sameFiber a (X.pos j.val) q at hj
  have hall (i : fiberAt X a p) : sameFiber a (X.pos i.val) q := by
    simpa only [sub_add_cancel] using sameFiber.sub_add (fiberAt_horizontal i j) hj
  obtain ⟨b, hi, hh, c, e, he⟩ := hb
  exact ⟨b, hi, hh, c, e.trans (Equiv.subtypeUnivEquiv hall).symm, he⟩

/-- Eliminate the arbitrary offset before passing the normal to a limit. -/
private theorem grid_integral {X : Config} {S : Set X.Site} {a : Pair} {B : ℝ}
    (hg : OnGrid X S a B) :
    ∃ v : E4, horizontal a v ∧ v ≠ 0 ∧ ‖v‖ ≤ B ∧ IntegralOn (restrictConfig X S) v := by
  obtain ⟨v, hh, hn, hb, t, ht⟩ := hg
  refine ⟨v, hh, hn, hb, ?_⟩
  intro i j
  obtain ⟨m, hm⟩ := ht i
  obtain ⟨n, hn⟩ := ht j
  refine ⟨m - n, ?_⟩
  rw [inner_sub_right, Int.cast_sub]
  exact (congrArg₂ (· - ·) hm hn).trans (add_sub_add_left_eq_sub _ _ _)

/-- Follow the fiber through a limiting site. Initial configurations may be
empty, and no common choice of alternative is required across planes. -/
theorem mixed_fiber_limit {Y : ℕ → Config} {Z : Config} {a : ℕ → Pair} {A : Pair}
    {r : ℕ → ℝ} (hv : Config.Vague Y Z) (ha : Tendsto a atTop (𝓝 A))
    (hi : LinearIndependent ℝ A) (hr : Tendsto r atTop (𝓝 0))
    (hint : ∀ n k, IntegralOn (Y n) (a n k))
    (hallowed : ∀ n x, FiberAllowed (Y n) (fiberAt (Y n) (a n) x) (a n) true (r n))
    (i : Z.Site) (hf : FullFiber Z (fiberAt Z A (Z.pos i)) A) :
    FiberAllowed Z (fiberAt Z A (Z.pos i)) A true 0 := by
  obtain ⟨p, hp, hs⟩ := exists_site_tendsto hv i
  let S (n : ℕ) := fiberAt (Y n) (a n) (p n)
  let T := fiberAt Z A (Z.pos i)
  let U (n : ℕ) := restrictConfig (Y n) (S n)
  have hu : Config.Vague U (restrictConfig Z T) :=
    vague_fiberAt hv ha hint hp hs ⟨i, rfl⟩
  have htypes : ∀ᶠ n in atTop, Bravais (Y n) (S n) (a n) ∨
      ShortPeriod (Y n) (S n) (a n) (4 + r n) ∨
      OnGrid (Y n) (S n) (a n) (threshold + r n) := by
    filter_upwards [hs] with n hn
    obtain ⟨j, hj⟩ := hn
    have hne : (S n).Nonempty := by
      refine ⟨j, show sameFiber (a n) ((Y n).pos j) (p n) from ?_⟩
      rw [hj]
      exact sameFiber.refl _ _
    exact ((hallowed n (p n)).resolve_left hne.ne_empty).imp_right And.right
  have hfreq := htypes.frequently
  rw [frequently_or_distrib, frequently_or_distrib] at hfreq
  let o : T := ⟨i, sameFiber.refl _ _⟩
  right
  rcases hfreq with hb | hp | hg
  · obtain ⟨s, hs, hB⟩ := extraction_of_frequently_atTop hb
    have hI (n k) : IntegralOn (U (s n)) (a (s n) k) :=
      fun x y => hint (s n) k x.val y.val
    have hBr (n) : BravaisFibers (U (s n)) (a (s n)) := bravais_restrict (hB n)
    have huv := hu.comp hs.tendsto_atTop
    have has := ha.comp hs.tendsto_atTop
    have hinj := injective_of_bravais_limit huv has hI hBr
    left
    refine bravais_of_ternary ⟨i, o.property⟩ hi ?_ fiberAt_horizontal hf ?_
    · intro x hx y hy he
      exact congrArg Subtype.val (hinj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) he)
    · intro x y z
      exact sub_add_mem_of_bravais_limit huv has hI hBr ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩
        (fiberAt_horizontal x y) (fiberAt_horizontal z y)
  · obtain ⟨s, hs, hP⟩ := extraction_of_frequently_atTop hp
    choose v hh hn hb hper using hP
    obtain ⟨_, w, _, _, hw, hne, hle, hwp⟩ :=
      horizontal_period_limit (hu.comp hs.tendsto_atTop) ⟨o⟩
        (ha.comp hs.tendsto_atTop) (hr.comp hs.tendsto_atTop) hn hb hh hper
    exact Or.inr ⟨rfl, Or.inl ⟨w, hw, hne, by simpa using hle, hwp⟩⟩
  · obtain ⟨s, hs, hG⟩ := extraction_of_frequently_atTop hg
    choose v hh hn hb hI using fun n => grid_integral (hG n)
    have hfull : FullFiber (restrictConfig Z T) Set.univ A := by
      intro u hu hne
      obtain ⟨x, y, hxy⟩ := hf u hu hne
      exact ⟨⟨x, Set.mem_univ _⟩, ⟨y, Set.mem_univ _⟩, hxy⟩
    obtain ⟨_, w, _, _, hw, hne, hle, hwi⟩ :=
      grid_normal_limit (hu.comp hs.tendsto_atTop) hfull
        (ha.comp hs.tendsto_atTop) (hr.comp hs.tendsto_atTop) hn hb hh hI
    refine Or.inr ⟨rfl, Or.inr ⟨w, hw, hne, by simpa using hle, ⟪w, Z.pos i⟫_ℝ, ?_⟩⟩
    intro j
    obtain ⟨m, hm⟩ := hwi j o
    rw [inner_sub_right] at hm
    exact ⟨m, sub_eq_iff_eq_add'.mp hm⟩

end Projected
