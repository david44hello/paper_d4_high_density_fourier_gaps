-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.PlaneGap
public import Projected.Label2
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Limits of horizontal tests
Version 1.00. Part II, Section 3. Compact transverse supports stay inside the
varying open gap eventually, and the Fourier samples dominate the label sums.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps Filter
open scoped Topology

set_option autoImplicit false

variable {Aₙ : ℕ → Label → ℂ} {A : Label → ℂ}

/-- A pointwise limit of uniformly bounded coefficients inherits the open
gap at the limiting squared radius. -/
theorem BoxGap₂.limit {a b : E4} {Rₙ : ℕ → ℝ} {R : ℝ}
    (hgap : ∀ n, BoxGap₂ (Aₙ n) a b (Rₙ n)) (hR : Tendsto Rₙ atTop (𝓝 R))
    (hb : ∀ n z, ‖Aₙ n z‖ ≤ 1)
    (hA : ∀ z, Tendsto (fun n => Aₙ n z) atTop (𝓝 (A z))) :
    BoxGap₂ A a b R := by
  intro l r hl hr hnear
  have ho : IsOpen {p : ℝ × ℝ × ℝ | Near₂ a b p.1 p.2.1 p.2.2} := by
    rw [isOpen_iff_forall_mem_open]
    rintro p ⟨i, j, hij⟩
    refine ⟨{q : ℝ × ℝ × ℝ | ‖(q.2.1 - i) • a + (q.2.2 - j) • b‖ ^ 2 < q.1},
      fun _ hq => ⟨i, j, hq⟩, isOpen_lt (by fun_prop) continuous_fst, hij⟩
  have hsub : ({R} : Set ℝ) ×ˢ (tsupport l ×ˢ tsupport r) ⊆
      {p : ℝ × ℝ × ℝ | Near₂ a b p.1 p.2.1 p.2.2} := by
    rintro ⟨s, x, y⟩ ⟨hs, hx, hy⟩
    change s = R at hs
    subst s
    exact hnear x hx y hy
  obtain ⟨U, V, hU, _, hRU, hV, hUV⟩ := generalized_tube_lemma
    isCompact_singleton (hl.isCompact.prod hr.isCompact) ho hsub
  let w (z : Label) := atInt l z.1 * atInt r z.2
  have hzero : Tendsto (fun n => ∑' z, Aₙ n z * w z) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hR.eventually (hU.mem_nhds (hRU (Set.mem_singleton R)))] with n hn
    exact (hgap n l r hl hr fun x hx y hy =>
      @hUV (Rₙ n, x, y) ⟨hn, hV ⟨hx, hy⟩⟩).tsum_eq.symm
  have hs : Summable (fun z => ‖w z‖) :=
    (label_atInt_summable l).norm.mul_norm (label_atInt_summable r).norm
  have hdom (n z) : ‖Aₙ n z * w z‖ ≤ ‖w z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n z)
  have ht (z) : Tendsto (fun n => Aₙ n z * w z) atTop (𝓝 (A z * w z)) :=
    (hA z).mul tendsto_const_nhds
  have hsum : Summable (fun z => A z * w z) :=
    hs.of_norm_bounded fun z =>
      le_of_tendsto (ht z).norm (Eventually.of_forall fun n => hdom n z)
  have hlim : Tendsto (fun n => ∑' z, Aₙ n z * w z) atTop (𝓝 (∑' z, A z * w z)) :=
    tendsto_tsum_of_dominated_convergence hs ht (Eventually.of_forall hdom)
  exact (tendsto_nhds_unique hlim hzero) ▸ hsum.hasSum

/-- Horizontal tests vanishing at the origin extract a transverse gap from
the pointwise limits of their normalized fiber sums. -/
theorem test_box_gap_limit {X : Config} {a u : Pair} {t : E4} {f : X.Site → Label}
    (hg : X.UnitGap) (ha : LinearIndependent ℝ a) (hf : Coordinates X a t f)
    (hu : Axes a u) (p : E4) (g h : ℕ → Test)
    (hc : ∀ n, HasCompactSupport (g n)) (hd : ∀ n, HasCompactSupport (h n))
    {S : ℝ} {Sₙ : ℕ → ℝ} (hS : Tendsto Sₙ atTop (𝓝 S))
    (hD : ∀ n, InDisk (g n) (h n) (Sₙ n)) (h0 : ∀ n, g n 0 * h n 0 = 0)
    {q : ℂ} (hq : q ≠ 0)
    (hsum : ∀ n z, HasSum (fun i : {i // f i = z} =>
      planarValue u (g n) (h n) (X.pos i.val - p)) (q * Aₙ n z))
    (hb : ∀ n z, ‖Aₙ n z‖ ≤ 1)
    (hA : ∀ z, Tendsto (fun n => Aₙ n z) atTop (𝓝 (A z))) :
    BoxGap₂ A (a 0) (a 1) (1 - S) := by
  refine BoxGap₂.limit (Rₙ := fun n => 1 - Sₙ n) ?_ (tendsto_const_nhds.sub hS) hb hA
  intro n
  exact test_box_gap hg ha hf hu p (hc n) (hd n) (hD n) (h0 n) hq (hsum n)

end Projected
