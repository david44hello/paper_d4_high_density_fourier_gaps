-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.FixedCompact
public import Projected.Array

/-!
# Normalization and labeling of rows
Version 1.00. A site in the normalized column distinguishes each row occurrence
and bounds its rank uniformly in a window determined by its absolute height.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace

set_option autoImplicit false

private theorem normalize_offset (x : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ r : ℤ, |x + d * (r : ℝ)| ≤ d := by
  refine ⟨-⌊x / d⌋, ?_⟩
  rw [Int.cast_neg, mul_neg, ← sub_eq_add_neg, mul_comm d]
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hd).mp (Int.floor_le _)))]
  linarith only [(div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x / d))]

/-- The point with zero horizontal component gives a small representative
of each fiber, retaining the row and column of the occurrence. -/
theorem RawRows.site_near_origin {X : Config} (R : RawRows X) (i : R.I) (m : ℤ) :
    ∃ s, R.f s = (i, m) ∧ ‖X.pos s‖ ≤ |⟪R.a 1, R.p⟫_ℝ + R.h i| +
      |⟪R.a 0, R.p⟫_ℝ + R.t i + R.d * (m : ℝ)| + |R.C| := by
  let H := ⟪R.a 1, R.p⟫_ℝ + R.h i
  let T := ⟪R.a 0, R.p⟫_ℝ + R.t i + R.d * (m : ℝ)
  let x := H • R.a 1 + T • R.a 0
  have hx : ⟪R.a 0, x - R.p⟫_ℝ = R.d * (m : ℝ) + R.t i := by
    simp [x, T, inner_sub_right, inner_add_right, real_inner_smul_right,
      orthonormal_iff_ite.mp R.ortho, R.ortho.norm_eq_one]
    ring
  have hy : ⟪R.a 1, x - R.p⟫_ℝ = R.h i := by
    simp [x, H, inner_sub_right, inner_add_right, real_inner_smul_right,
      orthonormal_iff_ite.mp R.ortho, R.ortho.norm_eq_one]
  have hn : ‖x‖ ≤ |H| + |T| := by
    refine (norm_add_le _ _).trans ?_
    simp [norm_smul, R.ortho.norm_eq_one]
  obtain ⟨s, hs, hdist⟩ := R.site_near (i, m) x hx hy
  refine ⟨s, hs, ?_⟩
  rw [dist_comm, dist_eq_norm] at hdist
  change ‖X.pos s‖ ≤ |H| + |T| + |R.C|
  linarith only [norm_sub_norm_le (X.pos s) x, hn, hdist, le_abs_self R.C]

/-- Number the chosen occurrences within each window. The first coordinate
determines which finite enumeration decodes the second one. -/
private theorem label_in_windows {I α : Type} (k : I → ℕ) (W : ℕ → Finset α)
    (s : I → α) (hs : Function.Injective s) (hw : ∀ i, s i ∈ W (k i)) :
    ∃ l : I ↪ RowArray.Index, ∀ i, (l i).1 = k i ∧ (l i).2 < (W (k i)).card := by
  let number (j : ℕ) := (W j).equivFin
  have decode (j j' : ℕ) (u : ↥(W j)) (v : ↥(W j'))
      (h : (j, (number j u).val) = (j', (number j' v).val)) : u.val = v.val := by
    have he : j = j' := congrArg Prod.fst h
    subst j'
    exact congrArg Subtype.val ((number j).injective (Fin.ext (congrArg Prod.snd h)))
  let u (i : I) : ↥(W (k i)) := ⟨s i, hw i⟩
  let l (i : I) : RowArray.Index := (k i, (number (k i) (u i)).val)
  have hi : Function.Injective l :=
    fun i j h => hs (decode (k i) (k j) (u i) (u j) h)
  exact ⟨⟨l, hi⟩, fun i => ⟨rfl, (number (k i) (u i)).isLt⟩⟩

/-- Normalize each row shift modulo the common step and label rows by
absolute height and a uniformly bounded rank, including repeated heights. -/
theorem RawRows.labels {Y : ℕ → Config} (R : ∀ n, RawRows (Y n))
    {C D : ℝ} {N : ℕ → ℕ} (hC : ∀ n, (R n).C = C) (hD : ∀ n, (R n).d ≤ D)
    (hN : ∀ n j : ℕ, ((Y n).window (j : ℝ)).card ≤ N j) :
    ∃ M : ℕ → ℕ, ∀ n, ∃ (l : (R n).I ↪ RowArray.Index) (r : (R n).I → ℤ),
      ∀ i, let H := ⟪(R n).a 1, (R n).p⟫_ℝ + (R n).h i
           let T := ⟪(R n).a 0, (R n).p⟫_ℝ + (R n).t i + (R n).d * (r i : ℝ)
           (l i).2 < M (l i).1 ∧ |H| ≤ ((l i).1 : ℝ) ∧
             ((l i).1 : ℝ) ≤ |H| + 1 ∧ |T| ≤ (R n).d := by
  obtain ⟨B, hB⟩ := exists_nat_gt (D + |C|)
  refine ⟨fun j => N (j + B), fun n => ?_⟩
  let H (i : (R n).I) := ⟪(R n).a 1, (R n).p⟫_ℝ + (R n).h i
  let k (i : (R n).I) := ⌊|H i|⌋₊ + 1
  have hk (i) : |H i| ≤ (k i : ℝ) ∧ (k i : ℝ) ≤ |H i| + 1 := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    exact ⟨(Nat.lt_floor_add_one _).le, add_le_add (Nat.floor_le (abs_nonneg _)) le_rfl⟩
  choose r hr using fun i => normalize_offset
    (⟪(R n).a 0, (R n).p⟫_ℝ + (R n).t i) (R n).dpos
  choose s hs hb using fun i => (R n).site_near_origin i (r i)
  have hinj : Function.Injective s := by
    intro i j hij
    have he := congrArg (R n).f hij
    rw [hs, hs] at he
    exact congrArg Prod.fst he
  let W (j : ℕ) := (Y n).window ((j + B : ℕ) : ℝ)
  have hw (i) : s i ∈ W (k i) := by
    apply Config.mem_window.mpr
    rw [Nat.cast_add]
    refine (hb i).trans_lt ?_
    rw [hC n]
    exact (add_le_add (add_le_add (hk i).1 ((hr i).trans (hD n))) le_rfl).trans_lt
      (by rw [add_assoc]; exact add_lt_add_right hB _)
  obtain ⟨l, hl⟩ := label_in_windows k W s hinj hw
  refine ⟨l, r, fun i => ?_⟩
  dsimp only
  rw [(hl i).1]
  exact ⟨(hl i).2.trans_le (hN n _), (hk i).1, (hk i).2, hr i⟩

end Projected
