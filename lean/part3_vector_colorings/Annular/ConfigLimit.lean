-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement

/-!
# Compactness of locally bounded configurations

Assign each occurrence a slot in the shell determined by the integer part of
its norm. The compact space for a slot allows either a vacancy or a position
in the closed shell. Slots on opposite sides of a shell boundary remain
distinct even if their limiting positions coincide.
-/

@[expose] public section
noncomputable section

namespace Annular

open FourierGaps Filter Metric
open scoped Classical Topology

/-- Every finite set of limit occurrences eventually has an injective matching
with arbitrarily small displacement. -/
def FiniteMatching (X : ℕ → Config) (Y : Config) : Prop :=
  ∀ (s : Finset Y.Site) (ε : ℝ), 0 < ε → ∀ᶠ j in atTop,
    ∃ e : ↥s ↪ (X j).Site, ∀ i : ↥s, dist ((X j).pos (e i)) (Y.pos i.val) < ε

namespace ConfigLimit

private abbrev Slot (N : ℕ → ℕ) := Σ k, Fin (N k)

private def shell (k : ℕ) : Set (Bool × V) :=
  {(false, 0)} ∪ ({true} ×ˢ (closedBall (0 : V) ((k : ℝ) + 1) \ ball 0 k))

private def space (N : ℕ → ℕ) : Set (Slot N → Bool × V) :=
  Set.univ.pi fun s => shell s.1

private theorem compact_space (N : ℕ → ℕ) : IsCompact (space N) :=
  isCompact_univ_pi fun _ => isCompact_singleton.union
    (isCompact_singleton.prod ((isCompact_closedBall _ _).diff isOpen_ball))

variable {N : ℕ → ℕ}

private def occupied (d : Slot N → Bool × V) : Set (Slot N) := {s | (d s).1 = true}

/-- A common bound for each window gives enough slots in each shell.
Only sites in the half-open shell use slots from that window. -/
private theorem encode (X : Config) (h : ∀ k : ℕ, (X.window ((k : ℝ) + 1)).card ≤ N k) :
    ∃ d ∈ space N, ∃ e : ↥(occupied d) ≃ X.Site,
      ∀ i : ↥(occupied d), X.pos (e i) = (d i.val).2 := by
  have hw (k : ℕ) : Nonempty (↥(X.window ((k : ℝ) + 1)) ↪ Fin (N k)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_fin]
    exact h k
  let w (k : ℕ) := (hw k).some
  let tag : X.Site → Σ k : ℕ, ↥(X.window ((k : ℝ) + 1)) :=
    fun i => ⟨⌊‖X.pos i‖⌋₊, i, Config.mem_window.mpr (Nat.lt_floor_add_one _)⟩
  have ht : Function.Injective tag := by
    intro i j hij
    exact congrArg (fun z : Σ k : ℕ, ↥(X.window ((k : ℝ) + 1)) => z.2.val) hij
  let a : X.Site → Slot N := Sigma.map id (fun k => w k) ∘ tag
  have ha : Function.Injective a :=
    (Function.injective_id.sigma_map (fun k => (w k).injective)).comp ht
  let d := Function.extend a (fun i => (true, X.pos i)) (fun _ => (false, (0 : V)))
  have hd (i : X.Site) : d (a i) = (true, X.pos i) := ha.extend_apply _ _ i
  have hempty (s : Slot N) (hs : s ∉ Set.range a) : d s = (false, 0) :=
    Function.extend_apply' _ _ _ hs
  have hspace : d ∈ space N := by
    intro s _
    by_cases hs : s ∈ Set.range a
    · obtain ⟨i, rfl⟩ := hs
      rw [hd]
      refine Or.inr ⟨rfl, ?_, ?_⟩
      · rw [mem_closedBall, dist_zero_right]
        exact (Nat.lt_floor_add_one ‖X.pos i‖).le
      · rw [mem_ball, dist_zero_right]
        exact not_lt.mpr (Nat.floor_le (norm_nonneg (X.pos i)))
    · rw [hempty s hs]
      exact Or.inl rfl
  let b : X.Site → ↥(occupied d) := fun i => ⟨a i, by
    change (d (a i)).1 = true
    rw [hd]⟩
  have hb : Function.Bijective b := by
    refine ⟨fun _ _ he => ha (congrArg Subtype.val he), ?_⟩
    intro s
    have hs : s.val ∈ Set.range a := by
      by_contra hn
      have hocc : (d s.val).1 = true := s.property
      rw [hempty s.val hn] at hocc
      contradiction
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, Subtype.ext hi⟩
  let e := Equiv.ofBijective b hb
  refine ⟨d, hspace, e.symm, fun i => ?_⟩
  have hi : a (e.symm i) = i.val := congrArg Subtype.val (e.apply_symm_apply i)
  rw [← hi, hd]

private def prefixSlots (N : ℕ → ℕ) (m : ℕ) : Finset (Slot N) :=
  (Finset.range m).sigma fun k => (Finset.univ : Finset (Fin (N k)))

private theorem mem_prefixSlots {d : Slot N → Bool × V} (hd : d ∈ space N)
    {s : Slot N} (hs : s ∈ occupied d) {m : ℕ} (hm : ‖(d s).2‖ < (m : ℝ)) :
    s ∈ prefixSlots N m := by
  have hlo : (s.1 : ℝ) ≤ ‖(d s).2‖ := by
    rcases hd s (Set.mem_univ _) with hempty | hfull
    · change d s = (false, 0) at hempty
      change (d s).1 = true at hs
      rw [hempty] at hs
      contradiction
    · have h := hfull.2.2
      rw [mem_ball, dist_zero_right] at h
      exact le_of_not_gt h
  exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.cast_lt.mp (hlo.trans_lt hm)),
    Finset.mem_univ _⟩

/-- The occupied slots form a configuration, since a bounded window uses
only finitely many shells. -/
private def config (d : Slot N → Bool × V) (hd : d ∈ space N) : Config where
  Site := ↥(occupied d)
  pos i := (d i.val).2
  finite r := by
    obtain ⟨m, hm⟩ := exists_nat_gt r
    refine ((prefixSlots N m).finite_toSet.preimage
      (f := (Subtype.val : ↥(occupied d) → Slot N)) Subtype.val_injective.injOn).subset ?_
    intro i hi
    exact mem_prefixSlots hd i.property (lt_trans hi hm)

private theorem sum_slots (X : Config) {d : Slot N → Bool × V} (hd : d ∈ space N)
    (e : ↥(occupied d) ≃ X.Site) (he : ∀ i : ↥(occupied d), X.pos (e i) = (d i.val).2)
    (f : V → ℝ) {m : ℕ} (hm : tsupport f ⊆ ball (0 : V) m) :
    (∑' i : X.Site, f (X.pos i)) =
      ∑ s ∈ prefixSlots N m, (occupied d).indicator (fun t => f (d t).2) s := by
  rw [← e.tsum_eq (fun i : X.Site => f (X.pos i))]
  simp_rw [he]
  rw [tsum_subtype (occupied d) (fun t => f (d t).2)]
  refine tsum_eq_sum fun s hs => ?_
  by_cases hs' : s ∈ occupied d
  · rw [Set.indicator_of_mem hs']
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hh := hm h
    rw [mem_ball, dist_zero_right] at hh
    exact hs (mem_prefixSlots hd hs' hh)
  · exact Set.indicator_of_notMem hs' _

private theorem occupancy_stable {u : ℕ → Slot N → Bool × V} {d : Slot N → Bool × V}
    (hu : Tendsto u atTop (𝓝 d)) (s : Slot N) :
    ∀ᶠ j in atTop, s ∈ occupied (u j) ↔ s ∈ occupied d := by
  have h := (tendsto_pi_nhds.mp hu s).fst_nhds
  rw [nhds_discrete, tendsto_pure] at h
  filter_upwards [h] with j hj
  exact iff_of_eq (congrArg (fun b => b = true) hj)

private theorem vague {u : ℕ → Slot N → Bool × V} {d : Slot N → Bool × V}
    (X : ℕ → Config) (hd : d ∈ space N)
    (hspace : ∀ j, u j ∈ space N) (hu : Tendsto u atTop (𝓝 d))
    (e : ∀ j, ↥(occupied (u j)) ≃ (X j).Site)
    (he : ∀ j (i : ↥(occupied (u j))), (X j).pos (e j i) = (u j i.val).2) :
    Config.Vague X (config d hd) := by
  intro f hf hc
  obtain ⟨r, hr⟩ := hc.isBounded.subset_ball (0 : V)
  obtain ⟨m, hm⟩ := exists_nat_gt r
  have hs : tsupport f ⊆ ball (0 : V) m := hr.trans (ball_subset_ball hm.le)
  rw [sum_slots (config d hd) hd (Equiv.refl _) (fun _ => rfl) f hs]
  simp_rw [fun j => sum_slots (X j) (hspace j) (e j) (he j) f hs]
  refine tendsto_finsetSum _ fun s _ => ?_
  by_cases h : s ∈ occupied d
  · rw [Set.indicator_of_mem h]
    refine ((hf.tendsto _).comp (tendsto_pi_nhds.mp hu s).snd_nhds).congr' ?_
    filter_upwards [occupancy_stable hu s] with j hj
    exact (Set.indicator_of_mem (hj.mpr h) (fun t => f (u j t).2)).symm
  · rw [Set.indicator_of_notMem h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [occupancy_stable hu s] with j hj
    exact (Set.indicator_of_notMem (mt hj.mp h) (fun t => f (u j t).2)).symm

private theorem matching {u : ℕ → Slot N → Bool × V} {d : Slot N → Bool × V}
    (X : ℕ → Config) (hd : d ∈ space N)
    (hu : Tendsto u atTop (𝓝 d)) (e : ∀ j, ↥(occupied (u j)) ≃ (X j).Site)
    (he : ∀ j (i : ↥(occupied (u j))), (X j).pos (e j i) = (u j i.val).2) :
    FiniteMatching X (config d hd) := by
  intro s ε hε
  let a : ↥s → Slot N := fun i => i.val.val
  have ha : Function.Injective a := Subtype.val_injective.comp Subtype.val_injective
  have hev : ∀ᶠ j in atTop, ∀ i : ↥s, a i ∈ occupied (u j) ∧
      dist (u j (a i)).2 (d (a i)).2 < ε := by
    refine Filter.eventually_all.mpr fun i => ?_
    have h := Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp hu (a i)).snd_nhds ε hε
    filter_upwards [occupancy_stable hu (a i), h] with j hj hj'
    exact ⟨hj.mpr i.val.property, hj'⟩
  filter_upwards [hev] with j hj
  let b : ↥s ↪ ↥(occupied (u j)) :=
    ⟨fun i => ⟨a i, (hj i).1⟩, fun _ _ h =>
      ha (congrArg (Subtype.val : ↥(occupied (u j)) → Slot N) h)⟩
  refine ⟨b.trans (e j).toEmbedding, fun i => ?_⟩
  change dist ((X j).pos (e j (b i))) (d (a i)).2 < ε
  rw [he]
  exact (hj i).2

end ConfigLimit

open ConfigLimit in
/-- Uniform counts in each fixed centered ball suffice for subsequential
vague convergence with persistence of every finite list of occurrences.
No restriction is imposed on the growth of these bounds with radius. -/
theorem exists_configLimit_subseq (X : ℕ → Config)
    (hX : ∀ R : ℝ, ∃ N : ℕ, ∀ j, ((X j).window R).card ≤ N) :
    ∃ (n : ℕ → ℕ) (Y : Config), StrictMono n ∧
      Config.Vague (fun j => X (n j)) Y ∧ FiniteMatching (fun j => X (n j)) Y := by
  choose N hN using fun k : ℕ => hX ((k : ℝ) + 1)
  choose u hu hrep using fun j => encode (N := N) (X j) (fun k => hN k j)
  choose e he using hrep
  obtain ⟨d, hd, n, hn, hlim⟩ := (compact_space N).tendsto_subseq hu
  exact ⟨n, config d hd, hn,
    vague _ hd (fun j => hu (n j)) hlim (fun j => e (n j)) (fun j => he (n j)),
    matching _ hd hlim (fun j => e (n j)) (fun j => he (n j))⟩

/-- Counts in unit balls may have a different uniform bound at each center.
A finite cover then gives the hypothesis of `exists_configLimit_subseq`. -/
theorem uniform_window_bound_of_unit (X : ℕ → Config)
    (hX : ∀ t : V, ∃ N : ℕ, ∀ j, (((X j).translate t).window 1).card ≤ N)
    (R : ℝ) : ∃ N : ℕ, ∀ j, ((X j).window R).card ≤ N := by
  choose N hN using hX
  obtain ⟨S, _, hS⟩ := (isCompact_closedBall (0 : V) R).elim_nhds_subcover
    (fun y => ball y 1) (fun y _ => ball_mem_nhds y one_pos)
  refine ⟨∑ y ∈ S, N (-y), fun j => ?_⟩
  let W (y : V) : Finset (X j).Site := ((X j).translate (-y)).window 1
  have hsub : (X j).window R ⊆ S.biUnion W := by
    intro i hi
    have h : (X j).pos i ∈ closedBall (0 : V) R := by
      rw [mem_closedBall, dist_zero_right]
      exact (Config.mem_window.mp hi).le
    obtain ⟨y, hy, hiy⟩ := Set.mem_iUnion₂.mp (hS h)
    refine Finset.mem_biUnion.mpr ⟨y, hy, ?_⟩
    apply (Config.mem_window (X := (X j).translate (-y)) (i := i) (r := 1)).mpr
    rw [mem_ball, dist_eq_norm, sub_eq_add_neg] at hiy
    exact hiy
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun y _ => hN (-y) j))

variable {X : ℕ → Config} {Y : Config}

/-- An open ball retains any eventual upper bound on its count, with the
same center and radius. The comparison is eventual for each fixed ball. -/
theorem FiniteMatching.eventually_card_le (h : FiniteMatching X Y) (t : V) (R : ℝ) :
    ∀ᶠ j in atTop, ((Y.translate t).window R).card ≤ (((X j).translate t).window R).card := by
  let s : Finset Y.Site := (Y.translate t).window R
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hmargin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : ↥s, ε < R - ‖Y.pos i.val + t‖ := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hi : ‖Y.pos i.val + t‖ < R :=
      (Config.mem_window (X := Y.translate t) (r := R) (i := i.val)).mp i.property
    exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hi))
  obtain ⟨ε, hε, hm⟩ := (hpos.and hmargin).exists
  filter_upwards [h s ε hε] with j hj
  obtain ⟨e, he⟩ := hj
  have hmem (i : ↥s) : e i ∈ ((X j).translate t).window R := by
    apply (Config.mem_window (X := (X j).translate t) (i := e i) (r := R)).mpr
    have hd := dist_triangle ((X j).pos (e i) + t) (Y.pos i.val + t) (0 : V)
    rw [dist_zero_right, dist_zero_right, dist_add_right] at hd
    exact hd.trans_lt (lt_sub_iff_add_lt.mp ((he i).trans (hm i)))
  let b : ↥s → ↥(((X j).translate t).window R) := fun i => ⟨e i, hmem i⟩
  have hb : Function.Injective b := fun _ _ heq => e.injective (congrArg Subtype.val heq)
  have hcard := Fintype.card_le_of_injective b hb
  rw [Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard

/-- A pair of distinct labels persists in every neighborhood of its two
positions, including when those positions coincide. -/
theorem FiniteMatching.eventually_pair (h : FiniteMatching X Y) {i k : Y.Site} (hik : i ≠ k)
    {U : Set (V × V)} (hU : U ∈ 𝓝 (Y.pos i, Y.pos k)) :
    ∀ᶠ j in atTop, ∃ p q : (X j).Site, p ≠ q ∧ ((X j).pos p, (X j).pos q) ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let s : Finset Y.Site := {i, k}
  let a : ↥s := ⟨i, by simp [s]⟩
  let b : ↥s := ⟨k, by simp [s]⟩
  filter_upwards [h s ε hε] with j hj
  obtain ⟨e, he⟩ := hj
  refine ⟨e a, e b, fun heq => hik (congrArg Subtype.val (e.injective heq)), hball ?_⟩
  rw [mem_ball, Prod.dist_eq]
  exact max_lt (he a) (he b)

end Annular
