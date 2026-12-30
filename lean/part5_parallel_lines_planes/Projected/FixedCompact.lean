-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.LineLimit
public import Projected.PlaneCompact
public import FourierGaps.GapWitness
public import FourierGaps.Vague

/-!
# Compactness of the parameters for rows with a common step
Version 1.00. A local count bound controls both the horizontal minimum and the row step.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false

/-- The witnesses of `FixedRows`, keeping the index of each row occurrence. -/
structure RawRows (X : Config) where
  C : ℝ
  η : ℝ
  a : Pair
  p : E4
  δ : ℝ
  d : ℝ
  I : Type
  countable : Countable I
  t : I → ℝ
  h : I → ℝ
  f : X.Site → I × ℤ
  ortho : Orthonormal ℝ a
  δpos : 0 < δ
  δle : δ ≤ 1
  prodpos : 0 < δ * d
  prodle : δ * d ≤ 2 - η
  first : ∀ i, ⟪a 0, X.pos i - p⟫_ℝ = d * ((f i).2 : ℝ) + t (f i).1
  second : ∀ i, ⟪a 1, X.pos i - p⟫_ℝ = h (f i).1
  fibers : ∀ z, ∃ b, Coset X {i | f i = z} a b ∧ area b = 2 * δ ∧ Covers a b C

variable {X : Config} {C η : ℝ}

theorem RawRows.fixedRows (R : RawRows X) : FixedRows R.C R.η X :=
  ⟨R.a, R.p, R.δ, R.d, R.I, R.countable, R.t, R.h, R.f, R.ortho, R.δpos, R.δle,
    R.prodpos, R.prodle, fun i => ⟨R.first i, R.second i⟩, R.fibers⟩

theorem fixedRows_iff_rawRows :
    FixedRows C η X ↔ ∃ R : RawRows X, R.C = C ∧ R.η = η := by
  constructor
  · rintro ⟨a, p, δ, d, I, hc, t, h, f, ho, hp, hl, hpd, hle, hcoord, hf⟩
    exact ⟨⟨C, η, a, p, δ, d, I, hc, t, h, f, ho, hp, hl, hpd, hle,
      fun i => (hcoord i).1, fun i => (hcoord i).2, hf⟩, rfl, rfl⟩
  · rintro ⟨R, rfl, rfl⟩
    exact R.fixedRows

namespace RawRows
variable (R : RawRows X)

theorem dpos : 0 < R.d := pos_of_mul_pos_right R.prodpos R.δpos.le

/-- Translate the origin and all cosets without changing labels or parameters. -/
def translate (u : E4) : RawRows (X.translate u) where
  C := R.C
  η := R.η
  a := R.a
  p := R.p + u
  δ := R.δ
  d := R.d
  I := R.I
  countable := R.countable
  t := R.t
  h := R.h
  f := R.f
  ortho := R.ortho
  δpos := R.δpos
  δle := R.δle
  prodpos := R.prodpos
  prodle := R.prodle
  first i := by
    change ⟪R.a 0, X.pos i + u - (R.p + u)⟫_ℝ = _
    rw [add_sub_add_right_eq_sub]
    exact R.first i
  second i := by
    change ⟪R.a 1, X.pos i + u - (R.p + u)⟫_ℝ = _
    rw [add_sub_add_right_eq_sub]
    exact R.second i
  fibers z := by
    obtain ⟨b, ⟨hi, ho, p, e, he⟩, ha, hc⟩ := R.fibers z
    refine ⟨b, ⟨hi, ho, p + u, e, fun m => ?_⟩, ha, hc⟩
    change X.pos (e m).val + u = _
    rw [he, add_right_comm]

/-- Every point on a given transverse fiber lies near a site with that exact
occurrence label, even when several labels describe the same plane. -/
theorem site_near (z : R.I × ℤ) (x : E4)
    (hx : ⟪R.a 0, x - R.p⟫_ℝ = R.d * (z.2 : ℝ) + R.t z.1)
    (hy : ⟪R.a 1, x - R.p⟫_ℝ = R.h z.1) :
    ∃ i, R.f i = z ∧ dist x (X.pos i) ≤ R.C := by
  obtain ⟨b, ⟨_, _, q, e, he⟩, _, hc⟩ := R.fibers z
  have hq : X.pos (e 0).val = q := by simp [he, shift₂]
  have hz : R.f (e 0).val = z := (e 0).property
  have h₀ := R.first (e 0).val
  have h₁ := R.second (e 0).val
  rw [hq, hz] at h₀ h₁
  have hor : horizontal R.a (x - q) := by
    intro k
    rw [← sub_sub_sub_cancel_right x q R.p, inner_sub_right]
    fin_cases k
    · exact sub_eq_zero.mpr (hx.trans h₀.symm)
    · exact sub_eq_zero.mpr (hy.trans h₁.symm)
  obtain ⟨m, hm⟩ := hc _ hor
  refine ⟨(e m).val, (e m).property, ?_⟩
  rw [he, dist_eq_norm, ← sub_sub]
  exact hm

/-- Moving along a row from a site, we can realize each other column
within the covering bound of the corresponding transverse displacement. -/
theorem column_near (i : X.Site) (k : ℕ) :
    ∃ j, R.f j = ((R.f i).1, (R.f i).2 + (k : ℤ)) ∧
      dist (X.pos i + (R.d * (k : ℝ)) • R.a 0) (X.pos j) ≤ R.C := by
  apply R.site_near
  · rw [add_sub_right_comm, inner_add_right, R.first, real_inner_smul_right]
    simp [R.ortho.norm_eq_one]
    ring
  · rw [add_sub_right_comm, inner_add_right, R.second, real_inner_smul_right]
    simp [orthonormal_iff_ite.mp R.ortho]

end RawRows

private theorem window_card_of_injective {M : ℕ} {r : ℝ} (f : Fin M → X.Site)
    (hi : Function.Injective f) (hr : ∀ k, ‖X.pos (f k)‖ < r) :
    M ≤ (X.window r).card := by
  rw [← Fintype.card_fin M, ← Finset.card_univ]
  exact Finset.card_le_card_of_injOn f (fun k _ => Config.mem_window.mpr (hr k)) hi.injOn

private theorem small_multiple {M : ℕ} {d : ℝ} (hd : 0 ≤ d) (hs : d < 1 / (M : ℝ))
    (k : Fin M) : d * (k.val : ℝ) < 1 := by
  have hp : 0 < (M : ℝ) := by exact_mod_cast k.pos
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr k.isLt.le) hd).trans_lt
    ((lt_div_iff₀ hp).mp hs)

/-- A short period gives a progression inside the same counting window. -/
theorem Coset.minimum_of_window {a b : Pair} {S : Set X.Site} (hb : Coset X S a b)
    (i : S) {r : ℝ} {M : ℕ} (hi : ‖X.pos i.val‖ + 1 ≤ r)
    (hcard : (X.window r).card < M) (m : Label) (hm : m ≠ 0) :
    1 / (M : ℝ) ≤ ‖shift₂ b m‖ := by
  by_contra! hs
  obtain ⟨hl, _, q, e, he⟩ := hb
  obtain ⟨w, rfl⟩ := e.surjective i
  let f (k : Fin M) := (e (w.1 + (k.val : ℤ) * m.1, w.2 + (k.val : ℤ) * m.2)).val
  have hf (k : Fin M) :
      X.pos (f k) = X.pos (e w).val + (k.val : ℝ) • shift₂ b m := by
    dsimp only [f]
    rw [he, he]
    simp only [shift₂, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_smul, mul_smul,
      smul_add]
    abel
  refine hcard.not_ge (window_card_of_injective f ?_ ?_)
  · intro k l h
    have hh := congrArg X.pos h
    rw [hf, hf] at hh
    have heq := smul_left_injective ℝ (shift₂_ne_zero hl hm) (add_left_cancel hh)
    exact Fin.ext (by exact_mod_cast heq)
  · intro k
    rw [hf]
    refine (norm_add_le _ _).trans_lt ((add_lt_add_right ?_ _).trans_le hi)
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_comm]
    exact small_multiple (norm_nonneg _) hs k

namespace RawRows
variable (R : RawRows X)

/-- The minimum in a single visible coset controls the common area. -/
theorem delta_lower_of_window (i : X.Site) {r : ℝ} {M : ℕ}
    (hi : ‖X.pos i‖ + 1 ≤ r) (hcard : (X.window r).card < M) :
    (1 / (M : ℝ)) ^ 2 / 4 ≤ R.δ := by
  obtain ⟨b, hb, ha, _⟩ := R.fibers (R.f i)
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hcard)
  have h := area_sq_lower_of_min hb.1 (by positivity : 0 < 1 / (M : ℝ))
    (hb.minimum_of_window ⟨i, rfl⟩ hi hcard)
  rw [ha] at h
  apply (sq_le_sq₀ (by positivity) R.δpos.le).mp
  linarith only [h, sq_nonneg R.δ]

/-- Distinct columns give distinct occurrences in the enlarged window. -/
theorem d_lower_of_window (i : X.Site) {r : ℝ} {M : ℕ}
    (hi : ‖X.pos i‖ + 1 + R.C ≤ r) (hcard : (X.window r).card < M) :
    1 / (M : ℝ) ≤ R.d := by
  by_contra! hs
  choose f hf hd using fun k : Fin M => R.column_near i k.val
  refine hcard.not_ge (window_card_of_injective f ?_ ?_)
  · intro k l h
    have hh := congrArg R.f h
    rw [hf, hf, Prod.mk.injEq] at hh
    have heq := add_left_cancel hh.2
    exact Fin.ext (by exact_mod_cast heq)
  · intro k
    let x := X.pos i + (R.d * (k.val : ℝ)) • R.a 0
    have hx : ‖x‖ < ‖X.pos i‖ + 1 := by
      refine (norm_add_le _ _).trans_lt (add_lt_add_right ?_ _)
      rw [norm_smul, R.ortho.norm_eq_one, mul_one, Real.norm_of_nonneg
        (mul_nonneg R.dpos.le (Nat.cast_nonneg _))]
      exact small_multiple R.dpos.le hs k
    have hdist : dist x (X.pos (f k)) ≤ R.C := hd k
    rw [dist_comm] at hdist
    calc
      ‖X.pos (f k)‖ ≤ ‖x‖ + dist (X.pos (f k)) x := by
        rw [dist_eq_norm, add_comm]
        exact sub_le_iff_le_add.mp (norm_sub_norm_le _ _)
      _ < ‖X.pos i‖ + 1 + R.C := add_lt_add_of_lt_of_le hx hdist
      _ ≤ r := hi

end RawRows

variable {Y : ℕ → Config} {Z : Config}

/-- A single site of the limit fixes a window for both counting arguments.
The estimates apply to any choice of witnesses for the approximants. -/
theorem RawRows.eventually_bounds (R : ∀ n, RawRows (Y n))
    (hC : ∀ n, (R n).C = C) (hη : ∀ n, (R n).η = η)
    (hv : Config.Vague Y Z) (hg : Z.UnitGap) :
    ∃ δ₀ d₀ D : ℝ, 0 < δ₀ ∧ 0 < d₀ ∧
      ∀ᶠ n in atTop, δ₀ ≤ (R n).δ ∧ d₀ ≤ (R n).d ∧ (R n).d ≤ D := by
  obtain ⟨i⟩ := gap_site hg
  let r := ‖Z.pos i‖ + 2 + |C|
  obtain ⟨B, hB, hb⟩ := vague_window_bound hv r
  obtain ⟨M, hM⟩ := exists_nat_gt B
  have hp := hB.trans hM
  let δ₀ := (1 / (M : ℝ)) ^ 2 / 4
  have hδ₀ : 0 < δ₀ := by unfold δ₀; positivity
  refine ⟨δ₀, 1 / (M : ℝ), (2 - η) / δ₀, hδ₀, by positivity, ?_⟩
  filter_upwards [hb, eventually_site_near hv i zero_lt_one] with n hn hs
  obtain ⟨j, hj⟩ := hs
  have hcard : ((Y n).window r).card < M := by exact_mod_cast hn.trans hM
  rw [dist_eq_norm] at hj
  have hj' := (norm_sub_norm_le _ _).trans_lt hj
  have hδ : δ₀ ≤ (R n).δ := (R n).delta_lower_of_window j
    (by unfold r; linarith only [hj', abs_nonneg C]) hcard
  refine ⟨hδ, (R n).d_lower_of_window j ?_ hcard, (le_div_iff₀ hδ₀).mpr ?_⟩
  · rw [hC]
    unfold r
    linarith only [hj', le_abs_self C]
  · rw [mul_comm, ← hη n]
    exact (mul_le_mul_of_nonneg_right hδ (R n).dpos.le).trans (R n).prodle

/-- Restrict first to good indices, then take one subsequence in the product
of the frame ball and two compact intervals. -/
theorem RawRows.subseq (R : ∀ n, RawRows (Y n)) (hη : ∀ n, (R n).η = η)
    {δ₀ d₀ D : ℝ} (hδ₀ : 0 < δ₀) (hd₀ : 0 < d₀)
    (hb : ∀ᶠ n in atTop, δ₀ ≤ (R n).δ ∧ d₀ ≤ (R n).d ∧ (R n).d ≤ D) :
    ∃ (s : ℕ → ℕ) (a : Pair) (δ d : ℝ), StrictMono s ∧
      (∀ n, δ₀ ≤ (R (s n)).δ ∧ d₀ ≤ (R (s n)).d ∧ (R (s n)).d ≤ D) ∧
      Tendsto (fun n => (R (s n)).a) atTop (𝓝 a) ∧
      Tendsto (fun n => (R (s n)).δ) atTop (𝓝 δ) ∧
      Tendsto (fun n => (R (s n)).d) atTop (𝓝 d) ∧
      Orthonormal ℝ a ∧ δ₀ ≤ δ ∧ δ ≤ 1 ∧ d₀ ≤ d ∧ d ≤ D ∧
      0 < δ * d ∧ δ * d ≤ 2 - η := by
  obtain ⟨r, hr, hgood⟩ := extraction_of_frequently_atTop hb.frequently
  let x (n : ℕ) := ((R (r n)).a, (R (r n)).δ, (R (r n)).d)
  have hc := (isCompact_closedBall (0 : Pair) 1).prod
    ((isCompact_Icc (a := δ₀) (b := 1)).prod (isCompact_Icc (a := d₀) (b := D)))
  have ha (n : ℕ) : ‖(R n).a‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ((R n).ortho.norm_eq_one i).le
  obtain ⟨⟨a, δ, d⟩, ⟨_, hδ, hd⟩, u, hu, hx⟩ := hc.tendsto_subseq (x := x) (fun n =>
    ⟨by simpa [Metric.mem_closedBall, x] using ha (r n),
      ⟨(hgood n).1, (R (r n)).δle⟩, (hgood n).2⟩)
  let s := r ∘ u
  have ha' : Tendsto (fun n => (R (s n)).a) atTop (𝓝 a) := hx.fst_nhds
  have hδ' : Tendsto (fun n => (R (s n)).δ) atTop (𝓝 δ) := hx.snd_nhds.fst_nhds
  have hd' : Tendsto (fun n => (R (s n)).d) atTop (𝓝 d) := hx.snd_nhds.snd_nhds
  refine ⟨s, a, δ, d, hr.comp hu, fun n => hgood (u n), ha', hδ', hd', ?_,
    hδ.1, hδ.2, hd.1, hd.2, mul_pos (hδ₀.trans_le hδ.1) (hd₀.trans_le hd.1), ?_⟩
  · have hlim (i : Fin 2) : Tendsto (fun n => (R (s n)).a i) atTop (𝓝 (a i)) :=
      tendsto_pi_nhds.mp ha' i
    refine ⟨fun i => tendsto_nhds_unique_of_eventuallyEq (hlim i).norm tendsto_const_nhds
      (Eventually.of_forall fun n => (R (s n)).ortho.norm_eq_one i), ?_⟩
    intro i j hij
    exact tendsto_nhds_unique_of_eventuallyEq ((hlim i).inner (𝕜 := ℝ) (hlim j))
      tendsto_const_nhds (Eventually.of_forall fun n => (R (s n)).ortho.inner_eq_zero hij)
  · apply le_of_tendsto (hδ'.mul hd')
    refine Eventually.of_forall fun n => ?_
    rw [← hη (s n)]
    exact (R (s n)).prodle

/-- Initial compactness for translated fixed rows. All witnesses are chosen
on the original index set, including any initially empty configurations. -/
theorem fixedRows_compact {X : ℕ → Config} {t : ℕ → E4}
    (hx : ∀ n, FixedRows C η (X n))
    (hv : Config.Vague (fun n => (X n).translate (t n)) Z) (hg : Z.UnitGap) :
    ∃ R : ∀ n, RawRows ((X n).translate (t n)),
      (∀ n, (R n).C = C) ∧ (∀ n, (R n).η = η) ∧
      ∃ δ₀ d₀ D : ℝ, 0 < δ₀ ∧ 0 < d₀ ∧
        (∀ᶠ n in atTop, δ₀ ≤ (R n).δ ∧ d₀ ≤ (R n).d ∧ (R n).d ≤ D) ∧
        ∃ (s : ℕ → ℕ) (a : Pair) (δ d : ℝ), StrictMono s ∧
          (∀ n, δ₀ ≤ (R (s n)).δ ∧ d₀ ≤ (R (s n)).d ∧ (R (s n)).d ≤ D) ∧
          Tendsto (fun n => (R (s n)).a) atTop (𝓝 a) ∧
          Tendsto (fun n => (R (s n)).δ) atTop (𝓝 δ) ∧
          Tendsto (fun n => (R (s n)).d) atTop (𝓝 d) ∧
          Orthonormal ℝ a ∧ δ₀ ≤ δ ∧ δ ≤ 1 ∧ d₀ ≤ d ∧ d ≤ D ∧
          0 < δ * d ∧ δ * d ≤ 2 - η := by
  choose W hC hη using fun n => fixedRows_iff_rawRows.mp (hx n)
  let R (n : ℕ) := (W n).translate (t n)
  obtain ⟨δ₀, d₀, D, hδ₀, hd₀, hb⟩ := RawRows.eventually_bounds R hC hη hv hg
  exact ⟨R, hC, hη, δ₀, d₀, D, hδ₀, hd₀, hb, RawRows.subseq R hη hδ₀ hd₀ hb⟩

end Projected
