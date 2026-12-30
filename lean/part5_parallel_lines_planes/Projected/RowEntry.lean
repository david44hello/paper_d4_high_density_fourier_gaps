-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Array
public import Projected.FixedCompact
public import Projected.CosetPoisson

/-!
# Bounded representatives for the fibers of a row
Version 1.00. A window determined by the height bound and column controls the reduced basis.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace

set_option autoImplicit false

variable {X : Config} {S : Set X.Site} {a b c : Pair}

/-- Choose an occurrence near the point of the transverse plane with coordinates
`u,v`. The coordinates are absolute, even when the row origin is translated. -/
private theorem RawRows.near_transverse (R : RawRows X) (z : R.I × ℤ) (u v : ℝ)
    (hu : u - ⟪R.a 0, R.p⟫_ℝ = R.d * (z.2 : ℝ) + R.t z.1)
    (hv : v - ⟪R.a 1, R.p⟫_ℝ = R.h z.1) :
    ∃ x : {x // R.f x = z}, ‖X.pos x.val‖ ≤ |v| + |u| + R.C ∧
      ⟪R.a 0, X.pos x.val⟫_ℝ = u ∧ ⟪R.a 1, X.pos x.val⟫_ℝ = v := by
  let y := v • R.a 1 + u • R.a 0
  have hy₀ : ⟪R.a 0, y⟫_ℝ = u := by
    simp [y, inner_add_right, real_inner_smul_right, orthonormal_iff_ite.mp R.ortho,
      R.ortho.norm_eq_one]
  have hy₁ : ⟪R.a 1, y⟫_ℝ = v := by
    simp [y, inner_add_right, real_inner_smul_right, orthonormal_iff_ite.mp R.ortho,
      R.ortho.norm_eq_one]
  obtain ⟨x, hx, hd⟩ := R.site_near z y
    (by rw [inner_sub_right, hy₀, hu]) (by rw [inner_sub_right, hy₁, hv])
  have h₀ := R.first x
  have h₁ := R.second x
  rw [inner_sub_right, hx] at h₀ h₁
  refine ⟨⟨x, hx⟩, ?_, sub_left_inj.mp (h₀.trans hu.symm), sub_left_inj.mp (h₁.trans hv.symm)⟩
  have hy : ‖y‖ ≤ |v| + |u| := by
    simpa only [norm_smul, Real.norm_eq_abs, R.ortho.norm_eq_one, mul_one] using
      norm_add_le (v • R.a 1) (u • R.a 0)
  rw [dist_comm, dist_eq_norm] at hd
  exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans hd)).trans
    (add_le_add hy le_rfl)

private theorem injective_shift₂ (hb : LinearIndependent ℝ b) :
    Function.Injective (shift₂ b) := by
  intro m n h
  by_contra hne
  apply shift₂_ne_zero hb (sub_ne_zero.mpr hne)
  calc
    shift₂ b (m - n) = shift₂ b m - shift₂ b n := by
      simp only [shift₂, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, sub_smul]
      abel
    _ = 0 := sub_eq_zero.mpr h

/-- Transport the centered occurrence bijection through the common integer span. -/
private theorem Coset.change_basis_at (hb : Coset X S a b) (x : S)
    (hc : LinearIndependent ℝ c) (hr : Set.range (shift₂ c) = Set.range (shift₂ b)) :
    ∃ e : Label ≃ S, ∀ z, X.pos (e z).val = X.pos x.val + shift₂ c z := by
  obtain ⟨e, he⟩ := hb.equiv_at x
  let eb := Equiv.ofInjective (shift₂ b) (injective_shift₂ hb.1)
  let ec := Equiv.ofInjective (shift₂ c) (injective_shift₂ hc)
  let er : Set.range (shift₂ c) ≃ Set.range (shift₂ b) :=
    Equiv.subtypeEquivRight (Set.ext_iff.mp hr)
  let f := (ec.trans er).trans eb.symm
  have hf (z : Label) : shift₂ b (f z) = shift₂ c z :=
    Equiv.apply_ofInjective_symm (injective_shift₂ hb.1) (er (ec z))
  exact ⟨f.trans e, fun z => by rw [Equiv.trans_apply, he, hf]⟩

private def entryBound (M : ℕ) : ℝ :=
  Real.sqrt (2 ^ 2 / (3 / 4 * (1 / (M : ℝ)) ^ 2))

/-- Counts in a window with a unit margin give a uniform lower bound on
nonzero shifts. Reduction then bounds the basis while preserving the fiber. -/
private theorem Coset.bounded_basis_at (hb : Coset X S a b) (x : S) (ha : area b ≤ 2)
    {r : ℝ} {M : ℕ} (hx : ‖X.pos x.val‖ + 1 ≤ r) (hn : (X.window r).card < M) :
    ∃ c : Pair, ‖c‖ ≤ entryBound M ∧ (∀ k, horizontal a (c k)) ∧ area c = area b ∧
      ∃ e : Label ≃ S, ∀ z, X.pos (e z).val = X.pos x.val + shift₂ c z := by
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hn)
  have hmin : 0 < 1 / (M : ℝ) := by positivity
  obtain ⟨c, he, hr, hl, h₀, h₁⟩ :=
    exists_reduced_pair hb.1 hmin (hb.minimum_of_window x hx hn)
  have hred : PlanePair.Reduced c := by
    intro k
    fin_cases k
    · exact h₀
    · exact h₁
  have hc : LinearIndependent ℝ c := area_pos_iff.mp (he.symm ▸ area_pos_iff.mpr hb.1)
  refine ⟨c, hred.norm_le hmin hl (he.trans_le ha), ?_, he, hb.change_basis_at x hc hr⟩
  intro k j
  obtain ⟨m, hm⟩ := hr.subset (mem_range_shift₂ c k)
  rw [← hm]
  simp [shift₂, inner_add_right, real_inner_smul_right, hb.2.1 0 j, hb.2.1 1 j]

/-- After shifting a row by `r` columns, label each fiber from a nearby site.
The bound for the new basis depends only on the array index and the new column,
uniformly over configurations, row occurrences and choices of the shift. -/
theorem RawRows.rowEntry {Y : ℕ → Config} (R : ∀ n, RawRows (Y n)) {C D : ℝ} {N : ℕ → ℕ}
    (hC : ∀ n, (R n).C = C) (hD : ∀ n, (R n).d ≤ D)
    (hN : ∀ n j, ((Y n).window (j : ℕ)).card ≤ N j) :
    ∃ K : RowArray.Index → ℤ → ℝ, (∀ w m, 0 ≤ K w m) ∧
      ∀ n (i : (R n).I) (w : RowArray.Index) (r m : ℤ),
        let H := ⟪(R n).a 1, (R n).p⟫_ℝ + (R n).h i
        let T := ⟪(R n).a 0, (R n).p⟫_ℝ + (R n).t i + (R n).d * (r : ℝ)
        |H| ≤ (w.1 : ℝ) → |T| ≤ (R n).d →
          ∃ (p : E4) (b : Pair),
            ‖p‖ ≤ |H| + (R n).d * |(m : ℝ)| + (R n).d + |C| ∧ ‖b‖ ≤ K w m ∧
            ⟪(R n).a 0, p⟫_ℝ = (R n).d * (m : ℝ) + T ∧ ⟪(R n).a 1, p⟫_ℝ = H ∧
            (∀ k, horizontal (R n).a (b k)) ∧ area b = 2 * (R n).δ ∧
            ∃ e : Label ≃ {x // (R n).f x = (i, m + r)},
              ∀ z, (Y n).pos (e z).val = p + shift₂ b z := by
  let j (w : RowArray.Index) (m : ℤ) := ⌈(w.1 : ℝ) + D * |(m : ℝ)| + D + |C| + 1⌉₊
  refine ⟨fun w m => entryBound (N (j w m) + 1), fun _ _ => Real.sqrt_nonneg _, ?_⟩
  intro n i w r m H T hH hT
  obtain ⟨x, hx, h₀, h₁⟩ := (R n).near_transverse (i, m + r) ((R n).d * (m : ℝ) + T) H
    (by dsimp only [T]; rw [Int.cast_add]; ring) (by dsimp only [H]; ring)
  rw [hC n] at hx
  have hp : ‖(Y n).pos x.val‖ ≤ |H| + (R n).d * |(m : ℝ)| + (R n).d + |C| := by
    have hu := abs_add_le ((R n).d * (m : ℝ)) T
    rw [abs_mul, abs_of_pos (R n).dpos] at hu
    linarith only [hx, hu, hT, le_abs_self C]
  have hw : ‖(Y n).pos x.val‖ + 1 ≤ (j w m : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [hp, hH, hD n, mul_le_mul_of_nonneg_right (hD n) (abs_nonneg (m : ℝ))]
  obtain ⟨b, hb, ha, _⟩ := (R n).fibers (i, m + r)
  have hab : area b ≤ 2 := by linarith only [ha, (R n).δle]
  obtain ⟨c, hc, hor, he, hen⟩ :=
    hb.bounded_basis_at x hab hw (Nat.lt_succ_of_le (hN n (j w m)))
  exact ⟨(Y n).pos x.val, c, hp, hc, h₀, h₁, hor, he.trans ha, hen⟩

end Projected
