-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Planar
public import Projected.Site
public import FourierGaps.Vague

/-!
# Vague limits of planar Bravais fibers
Version 1.00. Integral transverse coordinates identify nearby fibers. Counting
multiples of a short difference rules out collisions of their occurrences.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false

/-- Equality of transverse coordinates, independent of the choice of origin. -/
def sameFiber (a : Pair) (x y : E4) : Prop := horizontal a (x - y)

/-- Fibers are sets of occurrences, even before we know that positions are simple. -/
def fiberAt (X : Config) (a : Pair) (p : E4) : Set X.Site :=
  {i | sameFiber a (X.pos i) p}

/-- Each occupied fiber is a Bravais coset with multiplicities counted. -/
def BravaisFibers (X : Config) (a : Pair) : Prop :=
  ∀ p : E4, fiberAt X a p = ∅ ∨ Bravais X (fiberAt X a p) a

theorem sameFiber.refl (a : Pair) (x : E4) : sameFiber a x x := by
  intro k
  simp

theorem sameFiber.sub {a : Pair} {x y p : E4} (hx : sameFiber a x p)
    (hy : sameFiber a y p) : sameFiber a x y := by
  intro k
  rw [← sub_sub_sub_cancel_right x y p, inner_sub_right, hx k, hy k, sub_zero]

theorem sameFiber.sub_add {a : Pair} {x y z p : E4} (h : sameFiber a x y)
    (hz : sameFiber a z p) : sameFiber a (x - y + z) p := by
  intro k
  rw [add_sub_assoc, inner_add_right, h k, hz k, add_zero]

private theorem bump_summable (X : Config) {x : E4} (b : ContDiffBump x) :
    Summable (fun i : X.Site => b (X.pos i)) := by
  apply summable_of_hasFiniteSupport
  refine ((X.translate (-x)).finite b.rOut).subset fun i hi => ?_
  change ‖X.pos i + -x‖ < b.rOut
  rw [← sub_eq_add_neg, ← dist_eq_norm]
  exact lt_of_not_ge fun h => hi (b.zero_of_le_dist h)

/-- Converse to `exists_site_tendsto`. A converging sequence of positions
cannot disappear in the vague limit of counting measures. -/
theorem site_of_tendsto {X : ℕ → Config} {Z : Config} (hv : Config.Vague X Z)
    {x : ℕ → E4} {p : E4} (hx : Tendsto x atTop (𝓝 p))
    (hs : ∀ᶠ n in atTop, x n ∈ Set.range (X n).pos) : p ∈ Set.range Z.pos := by
  by_contra hp
  have hf : {i : Z.Site | dist (Z.pos i) p < 1}.Finite := by
    simp only [dist_eq_norm, sub_eq_add_neg]
    exact (Z.translate (-p)).finite 1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hf.image Z.pos).isClosed.isOpen_compl p
    (fun ⟨i, _, hi⟩ => hp ⟨i, hi⟩)
  have hd := lt_min zero_lt_one hr
  let b : ContDiffBump p := ⟨_, _, half_pos hd, half_lt_self hd⟩
  have hzero (i : Z.Site) : b (Z.pos i) = 0 := by
    apply b.zero_of_le_dist
    apply le_of_not_gt
    intro hi
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (show dist (Z.pos i) p < min 1 r from hi)
    exact hball (Metric.mem_ball.mpr h₂) ⟨i, h₁, rfl⟩
  have hlim := hv b b.continuous b.hasCompactSupport
  simp only [hzero, tsum_zero] at hlim
  have hpos : (1 : ℝ) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hs, Metric.tendsto_nhds.mp hx _ b.rIn_pos] with n hn hn'
    obtain ⟨i, hi⟩ := hn
    have he : b ((X n).pos i) = 1 :=
      b.one_of_mem_closedBall (Metric.mem_closedBall.mpr (hi ▸ hn'.le))
    exact he.symm.trans_le ((bump_summable (X n) b).le_tsum i (fun _ _ => b.nonneg))
  exact one_pos.not_ge hpos

/-- Once the limiting coordinates agree, the integral pairings of the
approximating sites are eventually exactly zero in both coordinates. -/
theorem eventually_sameFiber {X : ℕ → Config} {a : ℕ → Pair} {A : Pair}
    (ha : Tendsto a atTop (𝓝 A)) (hint : ∀ n k, IntegralOn (X n) (a n k))
    {x y : ℕ → E4} {p q : E4} (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 q))
    (hs : ∀ᶠ n in atTop, x n ∈ Set.range (X n).pos)
    (ht : ∀ᶠ n in atTop, y n ∈ Set.range (X n).pos) (h : sameFiber A p q) :
    ∀ᶠ n in atTop, sameFiber (a n) (x n) (y n) := by
  unfold sameFiber horizontal
  refine Filter.eventually_all.mpr fun k => ?_
  have hl := (tendsto_pi_nhds.mp ha k).inner (𝕜 := ℝ) (hx.sub hy)
  rw [h k] at hl
  filter_upwards [hs, ht, hl.eventually (Ioo_mem_nhds neg_one_lt_zero zero_lt_one)]
    with n hn hm hb
  obtain ⟨i, hi⟩ := hn
  obtain ⟨j, hj⟩ := hm
  obtain ⟨m, he⟩ := hint n k i j
  rw [hi, hj] at he
  change (-1 : ℝ) < ⟪a n k, x n - y n⟫_ℝ ∧ ⟪a n k, x n - y n⟫_ℝ < 1 at hb
  rw [he] at hb ⊢
  have hm' : -1 < m ∧ m < 1 := by exact_mod_cast hb
  rw [show m = 0 by omega, Int.cast_zero]

theorem Bravais.injOn_pos {X : Config} {S : Set X.Site} {a : Pair}
    (h : Bravais X S a) : Set.InjOn X.pos S := by
  obtain ⟨b, hi, _, p, e, he⟩ := h
  intro i hiS j hjS hij
  obtain ⟨m, hm⟩ := e.surjective ⟨i, hiS⟩
  obtain ⟨n, hn⟩ := e.surjective ⟨j, hjS⟩
  have heq : X.pos (e m).val = X.pos (e n).val := by rw [hm, hn]; exact hij
  rw [he, he] at heq
  have hmn : m = n := by
    by_contra hne
    apply shift₂_ne_zero hi (sub_ne_zero.mpr hne)
    calc
      shift₂ b (m - n) = shift₂ b m - shift₂ b n := by
        simp only [shift₂, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, sub_smul]
        abel
      _ = 0 := sub_eq_zero.mpr (add_left_cancel heq)
  exact congrArg Subtype.val (hm.symm.trans ((congrArg e hmn).trans hn))

theorem Bravais.sub_add {X : Config} {S : Set X.Site} {a : Pair} (h : Bravais X S a)
    (i j k : S) : ∃ l : S, X.pos l.val = X.pos i.val - X.pos j.val + X.pos k.val := by
  obtain ⟨b, _, _, p, e, he⟩ := h
  obtain ⟨u, rfl⟩ := e.surjective i
  obtain ⟨v, rfl⟩ := e.surjective j
  obtain ⟨w, rfl⟩ := e.surjective k
  refine ⟨e (u - v + w), ?_⟩
  simp only [he, shift₂, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Int.cast_add, Int.cast_sub, add_smul, sub_smul]
  abel

theorem BravaisFibers.at_site {X : Config} {a : Pair} (h : BravaisFibers X a)
    (i : X.Site) : Bravais X (fiberAt X a (X.pos i)) a := by
  have hn : (fiberAt X a (X.pos i)).Nonempty := ⟨i, sameFiber.refl _ _⟩
  exact (h (X.pos i)).resolve_left hn.ne_empty

theorem BravaisFibers.sub_add {X : Config} {a : Pair} (h : BravaisFibers X a)
    {x y z : E4} (hx : x ∈ Set.range X.pos) (hy : y ∈ Set.range X.pos)
    (hz : z ∈ Set.range X.pos) (hxy : sameFiber a x y) (hzy : sameFiber a z y) :
    x - y + z ∈ Set.range X.pos := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := hz
  obtain ⟨l, hl⟩ := (h.at_site j).sub_add ⟨i, hxy⟩ ⟨j, sameFiber.refl _ _⟩ ⟨k, hzy⟩
  exact ⟨l.val, hl⟩

/-- Ternary closure of the limiting support, stated solely on positions. -/
theorem sub_add_mem_of_bravais_limit {X : ℕ → Config} {Z : Config}
    {a : ℕ → Pair} {A : Pair} (hv : Config.Vague X Z) (ha : Tendsto a atTop (𝓝 A))
    (hint : ∀ n k, IntegralOn (X n) (a n k)) (hb : ∀ n, BravaisFibers (X n) (a n))
    {x y z : E4} (hx : x ∈ Set.range Z.pos) (hy : y ∈ Set.range Z.pos)
    (hz : z ∈ Set.range Z.pos) (hxy : sameFiber A x y) (hzy : sameFiber A z y) :
    x - y + z ∈ Set.range Z.pos := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := hz
  obtain ⟨u, hu, hsu⟩ := exists_site_tendsto hv i
  obtain ⟨v, hv', hsv⟩ := exists_site_tendsto hv j
  obtain ⟨w, hw, hsw⟩ := exists_site_tendsto hv k
  apply site_of_tendsto hv ((hu.sub hv').add hw)
  filter_upwards [hsu, hsv, hsw, eventually_sameFiber ha hint hu hv' hsu hsv hxy,
    eventually_sameFiber ha hint hw hv' hsw hsv hzy] with n hn hm hl huv hwv
  exact (hb n).sub_add hn hm hl huv hwv

/-- The resulting site is an occurrence in the specified limiting fiber. -/
theorem fiber_sub_add_of_bravais_limit {X : ℕ → Config} {Z : Config}
    {a : ℕ → Pair} {A : Pair} (hv : Config.Vague X Z) (ha : Tendsto a atTop (𝓝 A))
    (hint : ∀ n k, IntegralOn (X n) (a n k)) (hb : ∀ n, BravaisFibers (X n) (a n))
    (p : E4) (i j k : fiberAt Z A p) :
    ∃ l : fiberAt Z A p, Z.pos l.val = Z.pos i.val - Z.pos j.val + Z.pos k.val := by
  have hi : sameFiber A (Z.pos i.val) p := i.property
  have hj : sameFiber A (Z.pos j.val) p := j.property
  have hk : sameFiber A (Z.pos k.val) p := k.property
  obtain ⟨l, hl⟩ := sub_add_mem_of_bravais_limit hv ha hint hb
    ⟨i.val, rfl⟩ ⟨j.val, rfl⟩ ⟨k.val, rfl⟩ (hi.sub hj) (hk.sub hj)
  exact ⟨⟨l, show sameFiber A (Z.pos l) p by rw [hl]; exact (hi.sub hj).sub_add hk⟩, hl⟩

/-- A repeated atom in the limit forces two *different occurrences* near it,
even if the approximating configurations also have repetitions. -/
theorem eventually_two_sites_near {X : ℕ → Config} {Z : Config} (hv : Config.Vague X Z)
    {i j : Z.Site} (hne : i ≠ j) (heq : Z.pos i = Z.pos j) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∃ u v : (X n).Site, u ≠ v ∧ dist ((X n).pos u) (Z.pos i) < r ∧
      dist ((X n).pos v) (Z.pos i) < r := by
  classical
  let b : ContDiffBump (Z.pos i) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have ho : b (Z.pos i) = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hmass : 1 < ∑' k : Z.Site, b (Z.pos k) := by
    refine lt_of_lt_of_le ?_ ((bump_summable Z b).sum_le_tsum {i, j} (fun _ _ => b.nonneg))
    rw [Finset.sum_pair hne, ← heq, ho]
    exact lt_add_one _
  filter_upwards [eventually_site_near hv i hr,
    (hv b b.continuous b.hasCompactSupport).eventually (lt_mem_nhds hmass)] with n hn hm
  obtain ⟨u, hu⟩ := hn
  by_contra h
  have hz (v : (X n).Site) (hne' : v ≠ u) : b ((X n).pos v) = 0 :=
    b.zero_of_le_dist (le_of_not_gt fun hh => h ⟨u, v, hne'.symm, hu, hh⟩)
  rw [tsum_eq_single u hz] at hm
  exact hm.not_ge b.le_one

/-- Select the two occurrences on a common subsequence with shrinking radii. -/
private theorem collision_subsequence {X : ℕ → Config} {Z : Config}
    (hv : Config.Vague X Z) {i j : Z.Site} (hne : i ≠ j) (heq : Z.pos i = Z.pos j) :
    ∃ (s : ℕ → ℕ) (u v : ∀ n, (X (s n)).Site), Tendsto s atTop atTop ∧
      (∀ n, u n ≠ v n) ∧ Tendsto (fun n => (X (s n)).pos (u n)) atTop (𝓝 (Z.pos i)) ∧
        Tendsto (fun n => (X (s n)).pos (v n)) atTop (𝓝 (Z.pos i)) := by
  choose s hs using fun n => ((eventually_ge_atTop n).and
    (eventually_two_sites_near hv hne heq (step_pos n))).exists
  choose u v huv hu hv' using fun n => (hs n).2
  refine ⟨s, u, v, tendsto_atTop_mono (fun n => (hs n).1) tendsto_id, huv, ?_, ?_⟩
  · exact Metric.tendsto_nhds.mpr fun ε hε =>
      (step_zero.eventually (gt_mem_nhds hε)).mono fun n hn => (hu n).trans hn
  · exact Metric.tendsto_nhds.mpr fun ε hε =>
      (step_zero.eventually (gt_mem_nhds hε)).mono fun n hn => (hv' n).trans hn

/-- Every nonnegative multiple of a difference can be added to the base site. -/
private theorem bravais_progression {X : Config} {S : Set X.Site} {a : Pair}
    (h : Bravais X S a) (i j : S) (m : ℕ) :
    X.pos i.val + (m : ℝ) • (X.pos j.val - X.pos i.val) ∈ Set.range X.pos := by
  suffices ∃ k : S, X.pos k.val = X.pos i.val + (m : ℝ) • (X.pos j.val - X.pos i.val) by
    obtain ⟨k, hk⟩ := this
    exact ⟨k.val, hk⟩
  induction m with
  | zero => exact ⟨i, by simp⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨l, hl⟩ := h.sub_add j i k
    refine ⟨l, ?_⟩
    rw [hl, hk, Nat.cast_succ, add_smul, one_smul]
    abel

private theorem bravais_window_card {X : Config} {S : Set X.Site} {a : Pair}
    (h : Bravais X S a) (i j : S) (hne : i.val ≠ j.val) {M : ℕ} {r : ℝ}
    (hsmall : ∀ m : Fin M, ‖X.pos i.val + (m.val : ℝ) • (X.pos j.val - X.pos i.val)‖ < r) :
    M ≤ (X.window r).card := by
  have hd : X.pos j.val - X.pos i.val ≠ 0 :=
    sub_ne_zero.mpr fun he => hne (h.injOn_pos i.property j.property he.symm)
  choose f hf using fun m : Fin M => bravais_progression h i j m.val
  have hi : Function.Injective f := by
    intro m n hmn
    have he := congrArg X.pos hmn
    rw [hf, hf] at he
    have he' := smul_left_injective ℝ hd (add_left_cancel he)
    exact Fin.ext (by exact_mod_cast he')
  rw [← Fintype.card_fin M, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f ?_ hi.injOn
  intro m _
  apply Config.mem_window.mpr
  rw [hf]
  exact hsmall m

/-- A collision would put arbitrarily long progressions in a fixed window.
This proves simplicity of the entire limit without a global separation hypothesis. -/
theorem injective_of_bravais_limit {X : ℕ → Config} {Z : Config}
    {a : ℕ → Pair} {A : Pair} (hv : Config.Vague X Z) (ha : Tendsto a atTop (𝓝 A))
    (hint : ∀ n k, IntegralOn (X n) (a n k)) (hb : ∀ n, BravaisFibers (X n) (a n)) :
    Function.Injective Z.pos := by
  intro i j heq
  by_contra hne
  obtain ⟨s, u, v, hs, huv, hu, hw⟩ := collision_subsequence hv hne heq
  let x (n : ℕ) := (X (s n)).pos (u n)
  let y (n : ℕ) := (X (s n)).pos (v n)
  have hf : ∀ᶠ n in atTop, sameFiber (a (s n)) (y n) (x n) :=
    eventually_sameFiber (X := X ∘ s) (ha.comp hs) (fun n => hint (s n)) hw hu
      (Eventually.of_forall fun n => ⟨v n, rfl⟩)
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
  have hcard := bravais_window_card ((hb (s n)).at_site (u n))
    ⟨u n, sameFiber.refl _ _⟩ ⟨v n, hn⟩ (huv n) hmn
  exact (hcount.trans hM).not_ge (Nat.cast_le.mpr hcard)

theorem fiber_injective_of_bravais_limit {X : ℕ → Config} {Z : Config}
    {a : ℕ → Pair} {A : Pair} (hv : Config.Vague X Z) (ha : Tendsto a atTop (𝓝 A))
    (hint : ∀ n k, IntegralOn (X n) (a n k)) (hb : ∀ n, BravaisFibers (X n) (a n))
    (p : E4) : Function.Injective (fun i : fiberAt Z A p => Z.pos i.val) :=
  (injective_of_bravais_limit hv ha hint hb).comp Subtype.val_injective

theorem fiberAt_horizontal {X : Config} {a : Pair} {p : E4} (i j : fiberAt X a p) :
    horizontal a (X.pos i.val - X.pos j.val) :=
  sameFiber.sub (p := p) i.property j.property

end Projected
