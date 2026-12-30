-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.CosetLimit

/-!
# Compactness of grids with independent row steps
Version 1.00. Part III, §7. Reduce the height and each row shift modulo its
period, then follow both integer labels along one common subsequence.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false

/-- Nominal positions, including positions whose fibers may be empty. -/
structure VariableGrid where
  a : Pair
  p : E4
  t : ℤ → ℝ
  q : ℤ → ℝ
  orthonormal : Orthonormal ℝ a
  bounds : ∀ j, 24 / 25 ≤ q j ∧ q j ≤ 1

namespace VariableGrid

def AtLabel (G : VariableGrid) (x : E4) (z : Label) : Prop :=
  ⟪G.a 0, x - G.p⟫_ℝ = (z.1 : ℝ) / G.q z.2 + G.t z.2 ∧
  ⟪G.a 1, x - G.p⟫_ℝ = (z.2 : ℝ)

def Coordinates (G : VariableGrid) (X : Config) (f : X.Site → Label) : Prop :=
  ∀ i, G.AtLabel (X.pos i) (f i)

variable {G : VariableGrid} {X : Config} {f : X.Site → Label}

theorem q_pos (G : VariableGrid) (j : ℤ) : 0 < G.q j :=
  lt_of_lt_of_le (by norm_num) (G.bounds j).1

theorem AtLabel.same_iff {x y : E4} {z w : Label} (hx : G.AtLabel x z)
    (hy : G.AtLabel y w) : sameFiber G.a x y ↔ z = w := by
  have he (k : Fin 2) : ⟪G.a k, x - y⟫_ℝ =
      ⟪G.a k, x - G.p⟫_ℝ - ⟪G.a k, y - G.p⟫_ℝ := by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  constructor
  · intro h
    have h₁ := h 1
    rw [he, hx.2, hy.2, sub_eq_zero] at h₁
    have hj : z.2 = w.2 := Int.cast_injective (α := ℝ) h₁
    have h₀ := h 0
    rw [he, hx.1, hy.1, hj, sub_eq_zero, add_left_inj,
      div_left_inj₀ (G.q_pos _).ne'] at h₀
    exact Prod.ext (Int.cast_injective (α := ℝ) h₀) hj
  · rintro rfl k
    rw [he]
    fin_cases k
    · exact sub_eq_zero.mpr (hx.1.trans hy.1.symm)
    · exact sub_eq_zero.mpr (hx.2.trans hy.2.symm)

theorem Coordinates.fiber_eq (h : G.Coordinates X f) (i : X.Site) :
    {j | f j = f i} = fiberAt X G.a (X.pos i) :=
  Set.ext fun j => ((h j).same_iff (h i)).symm

theorem Coordinates.bravaisFibers (h : G.Coordinates X f)
    (hb : ∀ z, {i | f i = z} = ∅ ∨ Bravais X {i | f i = z} G.a) :
    BravaisFibers X G.a := by
  intro y
  rcases (fiberAt X G.a y).eq_empty_or_nonempty with he | ⟨i, hi⟩
  · exact Or.inl he
  have heq : fiberAt X G.a y = fiberAt X G.a (X.pos i) := by
    ext j
    change sameFiber G.a (X.pos j) y ↔ sameFiber G.a (X.pos j) (X.pos i)
    constructor
    · exact fun hj => hj.sub hi
    · intro hj k
      change sameFiber G.a (X.pos i) y at hi
      rw [← sub_add_sub_cancel (X.pos j) (X.pos i) y, inner_add_right, hj k, hi k, add_zero]
  rw [heq, ← h.fiber_eq]
  exact hb (f i)

/-- Subtract whole steps from a row shift and transfer them to its column indices. -/
private theorem shift_bounds {q : ℝ} (hq : 24 / 25 ≤ q) (u : ℝ) :
    u - (⌊u * q⌋ : ℝ) / q ∈ Set.Icc (0 : ℝ) (25 / 24) := by
  have hp : 0 < q := by linarith
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (Int.floor_le _))
  · rw [sub_le_comm, le_div_iff₀ hp]
    linarith [Int.lt_floor_add_one (u * q)]

/-- Absorb any translation into a bounded origin and bounded shifts, even
when the configuration is empty. The entire family of rows is reindexed. -/
private theorem normalize (h : G.Coordinates X f) :
    ∃ (D : VariableGrid) (l : X.Site → Label), D.Coordinates X l ∧ D.a = G.a ∧
      ‖D.p‖ ≤ 1 ∧ ∀ j, D.t j ∈ Set.Icc (0 : ℝ) (25 / 24) := by
  let v := ⟪G.a 1, G.p⟫_ℝ
  let m := ⌊v⌋
  let p := Int.fract v • G.a 1
  let q (j : ℤ) := G.q (j - m)
  let u (j : ℤ) := G.t (j - m) + ⟪G.a 0, G.p⟫_ℝ
  let c (j : ℤ) := ⌊u j * q j⌋
  let t (j : ℤ) := u j - (c j : ℝ) / q j
  let D : VariableGrid := ⟨G.a, p, t, q, G.orthonormal, fun j => G.bounds (j - m)⟩
  let l (i : X.Site) : Label := ((f i).1 + c ((f i).2 + m), (f i).2 + m)
  refine ⟨D, l, ?_, rfl, ?_, fun j => shift_bounds (D.bounds j).1 (u j)⟩
  · intro i
    obtain ⟨hx, hy⟩ := h i
    rw [inner_sub_right] at hx hy
    constructor
    · change ⟪G.a 0, X.pos i - p⟫_ℝ =
        (((f i).1 + c ((f i).2 + m) : ℤ) : ℝ) / q ((f i).2 + m) + t ((f i).2 + m)
      have hzero : ⟪G.a 0, p⟫_ℝ = 0 := by
        simp [p, real_inner_smul_right, G.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]
      rw [inner_sub_right, hzero, sub_zero, Int.cast_add, add_div]
      simp only [t, q, u, add_sub_cancel_right]
      linarith
    · change ⟪G.a 1, X.pos i - p⟫_ℝ = (((f i).2 + m : ℤ) : ℝ)
      have hone : ⟪G.a 1, p⟫_ℝ = Int.fract v := by
        simp [p, real_inner_smul_right, G.orthonormal.norm_eq_one]
      rw [inner_sub_right, hone, Int.cast_add]
      change ⟪G.a 1, X.pos i⟫_ℝ - v = _ at hy
      rw [Int.fract]
      dsimp only [m]
      linarith
  · change ‖Int.fract v • G.a 1‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _), G.orthonormal.norm_eq_one, mul_one]
    exact (Int.fract_lt_one v).le

/-- Translation preserves the lattice in every occupied fiber. Normalizing
the grid then changes only the naming of these fibers. -/
private theorem translated (hx : VariableRows X) (u : E4) :
    ∃ (D : VariableGrid) (l : (X.translate u).Site → Label),
      D.Coordinates (X.translate u) l ∧ BravaisFibers (X.translate u) D.a ∧
      ‖D.p‖ ≤ 1 ∧ ∀ j, D.t j ∈ Set.Icc (0 : ℝ) (25 / 24) := by
  obtain ⟨a, p, t, q, f, ha, hq, hf, hb⟩ := hx
  let G : VariableGrid := ⟨a, p + u, t, q, ha, hq⟩
  have hc : G.Coordinates (X.translate u) f := by
    intro i
    change ⟪a 0, X.pos i + u - (p + u)⟫_ℝ = _ ∧ ⟪a 1, X.pos i + u - (p + u)⟫_ℝ = _
    rw [add_sub_add_right_eq_sub]
    exact hf i
  obtain ⟨D, l, hl, he, hp, ht⟩ := normalize hc
  refine ⟨D, l, hl, ?_, hp, ht⟩
  rw [he]
  apply hc.bravaisFibers
  intro z
  rcases hb z with h | ⟨b, hi, ho, r, e, hr⟩
  · exact Or.inl h
  right
  refine ⟨b, hi, ho, r + u, e, fun w => ?_⟩
  change X.pos (e w).val + u = _
  rw [hr, add_right_comm]

/-- The same subsequence controls the parameters of every row. -/
structure Converges (g : ℕ → VariableGrid) (G : VariableGrid) : Prop where
  axes : Tendsto (fun n => (g n).a) atTop (𝓝 G.a)
  origin : Tendsto (fun n => (g n).p) atTop (𝓝 G.p)
  shifts : Tendsto (fun n => (g n).t) atTop (𝓝 G.t)
  steps : Tendsto (fun n => (g n).q) atTop (𝓝 G.q)

variable {g : ℕ → VariableGrid}

theorem Converges.comp (h : Converges g G) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    Converges (g ∘ s) G :=
  ⟨h.axes.comp hs, h.origin.comp hs, h.shifts.comp hs, h.steps.comp hs⟩

private theorem compact (g : ℕ → VariableGrid) (hp : ∀ n, ‖(g n).p‖ ≤ 1)
    (ht : ∀ n j, (g n).t j ∈ Set.Icc (0 : ℝ) (25 / 24)) :
    ∃ (s : ℕ → ℕ) (G : VariableGrid), StrictMono s ∧ Converges (g ∘ s) G ∧
      ‖G.p‖ ≤ 1 ∧ ∀ j, G.t j ∈ Set.Icc (0 : ℝ) (25 / 24) := by
  have K (u v : ℝ) : IsCompact {r : ℤ → ℝ | ∀ j, r j ∈ Set.Icc u v} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hc := (isCompact_closedBall (0 : Pair) 1).prod
    ((isCompact_closedBall (0 : E4) 1).prod ((K 0 (25 / 24)).prod (K (24 / 25) 1)))
  let x (n : ℕ) := ((g n).a, (g n).p, (g n).t, (g n).q)
  have ha (n : ℕ) : ‖(g n).a‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ((g n).orthonormal.norm_eq_one i).le
  obtain ⟨⟨a, p, t, q⟩, ⟨_, hp', ht', hq'⟩, s, hs, hx⟩ :=
    hc.tendsto_subseq (x := x) (fun n => ⟨by simpa [Metric.mem_closedBall, x] using ha n,
      by simpa [Metric.mem_closedBall, x] using hp n, ht n, (g n).bounds⟩)
  have ha' : Orthonormal ℝ a := by
    have hlim (i : Fin 2) : Tendsto (fun n => (g (s n)).a i) atTop (𝓝 (a i)) :=
      tendsto_pi_nhds.mp hx.fst_nhds i
    refine ⟨fun i => tendsto_nhds_unique_of_eventuallyEq (hlim i).norm tendsto_const_nhds
      (Eventually.of_forall fun n => (g (s n)).orthonormal.norm_eq_one i), ?_⟩
    intro i j hij
    exact tendsto_nhds_unique_of_eventuallyEq ((hlim i).inner (𝕜 := ℝ) (hlim j))
      tendsto_const_nhds (Eventually.of_forall fun n => (g (s n)).orthonormal.inner_eq_zero hij)
  refine ⟨s, ⟨a, p, t, q, ha', hq'⟩, hs, ⟨hx.fst_nhds, hx.snd_nhds.fst_nhds,
    hx.snd_nhds.snd_nhds.fst_nhds, hx.snd_nhds.snd_nhds.snd_nhds⟩, ?_, ht'⟩
  simpa [Metric.mem_closedBall] using hp'

private theorem integer_limit {u : ℕ → ℝ} {v : ℝ} (hu : Tendsto u atTop (𝓝 v))
    (hi : ∀ᶠ n in atTop, u n ∈ Set.range ((↑) : ℤ → ℝ)) :
    ∃ j : ℤ, v = (j : ℝ) ∧ ∀ᶠ n in atTop, u n = (j : ℝ) := by
  obtain ⟨j, rfl⟩ := Real.isClosed_range_intCast.mem_of_tendsto hu hi
  refine ⟨j, rfl, ?_⟩
  have hz := hu.sub (tendsto_const_nhds (x := (j : ℝ)))
  rw [sub_self] at hz
  filter_upwards [hi, hz.eventually (Ioo_mem_nhds neg_one_lt_zero zero_lt_one)] with n hn hb
  obtain ⟨i, he⟩ := hn
  change (-1 : ℝ) < u n - j ∧ u n - j < 1 at hb
  rw [← he] at hb ⊢
  have hb' : -1 < i - j ∧ i - j < 1 := by exact_mod_cast hb
  rw [show i = j by omega]

private theorem column_iff (G : VariableGrid) (x : E4) (i j : ℤ) :
    ⟪G.a 0, x - G.p⟫_ℝ = (i : ℝ) / G.q j + G.t j ↔
      (⟪G.a 0, x - G.p⟫_ℝ - G.t j) * G.q j = (i : ℝ) := by
  rw [← sub_eq_iff_eq_add, eq_div_iff (G.q_pos j).ne']

/-- For any converging sequence of occupied positions, first the row label
stabilizes, then the integer column in that row stabilizes. -/
theorem Converges.label (h : Converges g G) {x : ℕ → E4} {y : E4}
    (hx : Tendsto x atTop (𝓝 y)) (hs : ∀ᶠ n in atTop, ∃ z, (g n).AtLabel (x n) z) :
    ∃ z, G.AtLabel y z ∧ ∀ᶠ n in atTop, (g n).AtLabel (x n) z := by
  have hc (k : Fin 2) := (tendsto_pi_nhds.mp h.axes k).inner (𝕜 := ℝ) (hx.sub h.origin)
  obtain ⟨j, hj, hrow⟩ := integer_limit (hc 1) (by
    filter_upwards [hs] with n hn
    obtain ⟨z, hz⟩ := hn
    exact ⟨z.2, hz.2.symm⟩)
  have hlim := ((hc 0).sub (tendsto_pi_nhds.mp h.shifts j)).mul
    (tendsto_pi_nhds.mp h.steps j)
  obtain ⟨i, hi, hcol⟩ := integer_limit hlim (by
    filter_upwards [hs, hrow] with n hn hr
    obtain ⟨z, hz⟩ := hn
    have he : z.2 = j := Int.cast_injective (α := ℝ) (hz.2.symm.trans hr)
    have he' := hz.1
    rw [he] at he'
    exact ⟨z.1, ((column_iff (g n) (x n) z.1 j).mp he').symm⟩)
  refine ⟨(i, j), ⟨(column_iff G y i j).mpr hi, hj⟩, ?_⟩
  filter_upwards [hcol, hrow] with n hn hr
  exact ⟨(column_iff (g n) (x n) i j).mpr hn, hr⟩

variable {Y : ℕ → Config} {l : ∀ n, (Y n).Site → Label}

private theorem occupied (hl : ∀ n, (g n).Coordinates (Y n) (l n)) {x : ℕ → E4}
    (hs : ∀ᶠ n in atTop, x n ∈ Set.range (Y n).pos) :
    ∀ᶠ n in atTop, ∃ z, (g n).AtLabel (x n) z := by
  filter_upwards [hs] with n hn
  obtain ⟨i, hi⟩ := hn
  rw [← hi]
  exact ⟨l n i, hl n i⟩

/-- Any choice of approximating occurrences eventually has the specified label. -/
theorem Converges.eventually_label (h : Converges g G)
    (hl : ∀ n, (g n).Coordinates (Y n) (l n)) {x : ℕ → E4} {p : E4} {z : Label}
    (hx : Tendsto x atTop (𝓝 p)) (hs : ∀ᶠ n in atTop, x n ∈ Set.range (Y n).pos)
    (hz : G.AtLabel p z) :
    ∀ᶠ n in atTop, ∀ i : (Y n).Site, (Y n).pos i = x n → l n i = z := by
  obtain ⟨w, hw, he⟩ := h.label hx (occupied hl hs)
  have hwz : w = z := (hw.same_iff hz).mp (sameFiber.refl _ _)
  filter_upwards [he] with n hn
  intro i hi
  rw [← hi] at hn
  exact (((hl n i).same_iff hn).mp (sameFiber.refl _ _)).trans hwz

/-- Two sequences of positions in the same limiting fiber eventually lie
in the same approximating fiber. This also applies after further extraction. -/
theorem Converges.eventually_sameFiber (h : Converges g G)
    (hl : ∀ n, (g n).Coordinates (Y n) (l n)) {x y : ℕ → E4} {p q : E4}
    (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 q))
    (hs : ∀ᶠ n in atTop, x n ∈ Set.range (Y n).pos)
    (ht : ∀ᶠ n in atTop, y n ∈ Set.range (Y n).pos) (he : sameFiber G.a p q) :
    ∀ᶠ n in atTop, sameFiber (g n).a (x n) (y n) := by
  obtain ⟨z, hz, hz'⟩ := h.label hx (occupied hl hs)
  obtain ⟨w, hw, hw'⟩ := h.label hy (occupied hl ht)
  filter_upwards [hz', hw'] with n hn hm
  exact (hn.same_iff hm).mpr ((hz.same_iff hw).mp he)

theorem Converges.coordinates {Z : Config} (h : Converges g G)
    (hl : ∀ n, (g n).Coordinates (Y n) (l n)) (hv : Config.Vague Y Z) :
    ∃ f, G.Coordinates Z f := by
  have hsite (i : Z.Site) : ∃ z, G.AtLabel (Z.pos i) z := by
    obtain ⟨x, hx, hs⟩ := exists_site_tendsto hv i
    obtain ⟨z, hz, _⟩ := h.label hx (occupied hl hs)
    exact ⟨z, hz⟩
  choose f hf using hsite
  exact ⟨f, hf⟩

end VariableGrid

/-- Keep the relabeled configurations, the approximating Bravais fibers and
the common subsequence for subsequent arguments on individual fibers. -/
theorem variableGrid_limit_subseq {X : ℕ → Config} {t : ℕ → E4} {Z : Config}
    (hx : ∀ n, VariableRows (X n)) (hv : Config.Vague (fun n => (X n).translate (t n)) Z) :
    ∃ (s : ℕ → ℕ) (g : ℕ → VariableGrid) (G : VariableGrid)
      (l : ∀ n, ((X (s n)).translate (t (s n))).Site → Label) (f : Z.Site → Label),
      StrictMono s ∧ VariableGrid.Converges g G ∧
      (∀ n, (g n).Coordinates ((X (s n)).translate (t (s n))) (l n)) ∧
      (∀ n, BravaisFibers ((X (s n)).translate (t (s n))) (g n).a) ∧
      G.Coordinates Z f ∧ ‖G.p‖ ≤ 1 ∧ ∀ j, G.t j ∈ Set.Icc (0 : ℝ) (25 / 24) := by
  choose g l hl hb hp ht using fun n => VariableGrid.translated (hx n) (t n)
  obtain ⟨s, G, hs, h, hp', ht'⟩ := VariableGrid.compact g hp ht
  have hvs := hv.comp hs.tendsto_atTop
  obtain ⟨f, hf⟩ := h.coordinates (l := fun n => l (s n)) (fun n => hl (s n)) hvs
  exact ⟨s, g ∘ s, G, fun n => l (s n), f, hs, h, fun n => hl (s n),
    fun n => hb (s n), hf, hp', ht'⟩

/-- Part III, §7. The nominal grid persists under vague convergence of
arbitrary translates. No spectral gap or nonemptiness is needed here. -/
theorem variableGrid_limit {X : ℕ → Config} {t : ℕ → E4} {Z : Config}
    (hx : ∀ n, VariableRows (X n)) (hv : Config.Vague (fun n => (X n).translate (t n)) Z) :
    ∃ (a : Pair) (p : E4) (t' q : ℤ → ℝ) (f : Z.Site → Label),
      Orthonormal ℝ a ∧ (∀ j, 24 / 25 ≤ q j ∧ q j ≤ 1) ∧
      ∀ i, ⟪a 0, Z.pos i - p⟫_ℝ = ((f i).1 : ℝ) / q (f i).2 + t' (f i).2 ∧
           ⟪a 1, Z.pos i - p⟫_ℝ = ((f i).2 : ℝ) := by
  obtain ⟨_, _, G, _, f, _, _, _, _, hf, _⟩ := variableGrid_limit_subseq hx hv
  exact ⟨G.a, G.p, G.t, G.q, f, G.orthonormal, G.bounds, hf⟩

end Projected
