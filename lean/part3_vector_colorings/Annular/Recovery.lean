-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs

public import Annular.RecoveryMatching
public import Annular.Foundation.Reference

/-!
# Recovery from a checkerboard in the translation closure

The one-ball theorem of the companion paper is an explicit input. The passage
from vague convergence to its two neighbor bounds uses an enlarged window.
-/

@[expose] public section
noncomputable section

namespace Annular

open D4GaussianOptimality FourierGaps Real Filter
open scoped Topology Classical

theorem regularAt_translate_iff {X : Config} (t : V) (i : X.Site) (ε : ℝ) :
    RegularAt (X.translate t) i ε ↔ RegularAt X i ε := by
  simp only [RegularAt, Config.translate, dist_add_right]
  rfl

/-- A nonzero difference of checkerboard sites has positive even squared norm. -/
private theorem rigid_separation {Y : Config} (hr : Y.Rigid) {i j : Y.Site} (hij : i ≠ j) :
    √2 ≤ dist (Y.pos i) (Y.pos j) := by
  obtain ⟨g, e, he⟩ := hr
  have hne : (e i : V) - (e j : V) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hij (e.injective (Subtype.ext h)))
  obtain ⟨m, hm⟩ := d4_norm_sq_even _ (d4_sub_mem (e i).property (e j).property)
  have hmpos : 0 < (m : ℝ) := by
    linarith only [hm, pow_pos (norm_pos_iff.mpr hne) 2]
  have hmone : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hmpos.ne')
  rw [he, he, g.dist_eq, dist_eq_norm, sqrt_le_iff, hm]
  exact ⟨norm_nonneg _, by linarith only [show (1 : ℝ) ≤ m by exact_mod_cast hmone]⟩

/-- Translate the first shell to the lattice label of the marked site and
transport the resulting twenty-four neighbors through the rigid motion. -/
private theorem rigid_star {Y : Config} (hr : Y.Rigid) (i : Y.Site) :
    ∃ f : Fin 24 ↪ Y.Site, ∀ k, dist (Y.pos i) (Y.pos (f k)) = √2 := by
  obtain ⟨g, e, he⟩ := hr
  let u : Fin 24 ≃ ↥(d4Shell 1) := (Finset.equivFinOfCardEq card_d4Shell_one).symm
  have hu (k : Fin 24) : (u k).val ∈ D4Roots := by
    rw [← coe_d4Shell_one_eq_D4Roots]
    exact (u k).property
  let v : Fin 24 → D4 := fun k => ⟨(e i : V) + (u k).val,
    d4_add_mem (e i).property (hu k).1⟩
  have hv : Function.Injective v := by
    intro k l h
    exact u.injective (Subtype.ext (add_left_cancel (congrArg Subtype.val h)))
  refine ⟨⟨fun k => e.symm (v k), e.symm.injective.comp hv⟩, fun k => ?_⟩
  change dist (Y.pos i) (Y.pos (e.symm (v k))) = √2
  rw [he, he, e.apply_symm_apply, g.dist_eq, dist_comm, dist_eq_norm]
  change ‖(e i : V) + (u k).val - (e i : V)‖ = √2
  rw [add_sub_cancel_left, ← (hu k).2, sqrt_sq (norm_nonneg _)]

/-- Matching both endpoints changes their distance by less than `δ`. -/
private theorem matched_distance {x y x' y' : V} {δ : ℝ}
    (hx : dist x x' < min 1 (δ / 2)) (hy : dist y y' < min 1 (δ / 2)) :
    |dist x y - dist x' y'| < δ := by
  have hx' := hx.trans_le (min_le_right _ _)
  have hy' := hy.trans_le (min_le_right _ _)
  apply abs_sub_lt_iff.mpr
  constructor
  · linarith only [hx', hy', dist_triangle4_right x y x' y']
  · linarith only [hx', hy', dist_triangle4_left x y x' y']

/-- The domain window contains every possible violation of the lower bound.
The range window also contains the full root star of every matched center. -/
private theorem regular_of_window_match {X Y : Config} (hr : Y.Rigid)
    {ε δ r R : ℝ} (hε : 0 < ε)
    (hδ : ∀ ⦃d : ℝ⦄, |d - √2| < δ → |d ^ 2 - 2| < ε)
    (hR : r + 2 ≤ R) (a : ↥(X.window R) ≃ ↥(Y.window (r + 3)))
    (ha : ∀ p, dist (X.pos p.val) (Y.pos (a p).val) < min 1 (δ / 2))
    (i : X.Site) (hi : i ∈ X.window r) : RegularAt X i ε := by
  have hi' := Config.mem_window.mp hi
  let p : ↥(X.window R) := ⟨i, Config.mem_window.mpr (by linarith only [hi', hR])⟩
  have hs : √2 < 2 := sqrt_two_lt_three_halves.trans (by norm_num)
  constructor
  · intro j hji
    by_cases hd : √2 ≤ dist (X.pos i) (X.pos j)
    · exact (sub_le_self _ hε.le).trans (sqrt_le_iff.mp hd).2
    have hj : ‖X.pos j‖ < R := by
      have ht := dist_triangle_left (X.pos j) 0 (X.pos i)
      rw [dist_zero_right, dist_zero_right] at ht
      linarith only [ht, hi', hR, hd, hs]
    let q : ↥(X.window R) := ⟨j, Config.mem_window.mpr hj⟩
    have hne : (a p).val ≠ (a q).val := by
      intro he
      exact hji (congrArg Subtype.val (a.injective (Subtype.ext he))).symm
    have hsep := rigid_separation hr hne
    have herr := abs_lt.mp (matched_distance (ha p) (ha q))
    have hd' : dist (X.pos p.val) (X.pos q.val) < √2 := lt_of_not_ge hd
    have hnear : |dist (X.pos p.val) (X.pos q.val) - √2| < δ := by
      rw [abs_lt]
      constructor <;> linarith only [herr.1, herr.2, hsep, hd']
    change 2 - ε ≤ dist (X.pos p.val) (X.pos q.val) ^ 2
    linarith only [(abs_lt.mp (hδ hnear)).1]
  · obtain ⟨f, hf⟩ := rigid_star hr (a p).val
    have hp : ‖Y.pos (a p).val‖ < r + 1 := by
      have ht := dist_triangle_left (Y.pos (a p).val) 0 (X.pos p.val)
      rw [dist_zero_right, dist_zero_right] at ht
      have hip : ‖X.pos p.val‖ < r := hi'
      linarith only [ht, hip, (ha p).trans_le (min_le_left _ _)]
    have hwin (k : Fin 24) : f k ∈ Y.window (r + 3) := by
      apply Config.mem_window.mpr
      have ht := dist_triangle_left (Y.pos (f k)) 0 (Y.pos (a p).val)
      rw [dist_zero_right, dist_zero_right, hf] at ht
      linarith only [ht, hp, hs]
    let b : Fin 24 → ↥(Y.window (r + 3)) := fun k => ⟨f k, hwin k⟩
    have hinj : Function.Injective b := fun _ _ h => f.injective (congrArg Subtype.val h)
    let u : Fin 24 ↪ X.Site :=
      ⟨fun k => (a.symm (b k)).val, Subtype.val_injective.comp (a.symm.injective.comp hinj)⟩
    refine ⟨u, fun k => ?_⟩
    have hroot : dist (Y.pos (a p).val) (Y.pos (a (a.symm (b k))).val) = √2 := by
      rw [a.apply_symm_apply]
      exact hf k
    constructor
    · intro he
      have he' : a.symm (b k) = p := Subtype.ext he
      rw [he', dist_self] at hroot
      linarith only [hroot, one_lt_sqrt_two]
    · have herr := matched_distance (ha p) (ha (a.symm (b k)))
      rw [hroot] at herr
      exact (sub_lt_iff_lt_add'.mp (abs_lt.mp (hδ herr)).2).le

/-- At any fixed positive tolerance the two squared neighbor bounds eventually
hold throughout any prescribed window of a sequence with a rigid limit. -/
theorem eventually_regular_of_rigid_limit {X : ℕ → Config} {Y : Config}
    (hv : Config.Vague X Y) (hr : Y.Rigid) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i ∈ (X n).window r, RegularAt (X n) i ε := by
  have hc : ContinuousAt (fun d : ℝ => d ^ 2) (√2) := by fun_prop
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  simp only [Real.dist_eq, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hd
  have hθ : 0 < min 1 (δ / 2) := lt_min zero_lt_one (half_pos hδ)
  obtain ⟨R, hR, _, hm⟩ := eventually_window_match hv (injective_of_rigid hr) (r + 3) hθ
  filter_upwards [hm] with n hn
  obtain ⟨a, ha⟩ := hn
  exact regular_of_window_match hr hε hd (by linarith only [hR]) a ha

/-- Recover rigidity from a rigid vague limit of translates. Translating by
`t n` places the tested ball with original center `-t n` at the origin. -/
theorem recover (hb : OneBall) {X Y : Config}
    (hX : X.TranslationBounded) (hg : X.UnitGap) (t : ℕ → V)
    (hv : Config.Vague (fun n => X.translate (t n)) Y) (hr : Y.Rigid) : X.Rigid := by
  obtain ⟨r, _, ε, hε, hball⟩ := hb
  obtain ⟨n, hn⟩ := (eventually_regular_of_rigid_limit hv hr r hε).exists
  refine hball X hX hg ⟨-t n, fun i hi => ?_⟩
  apply (regularAt_translate_iff (t n) i ε).mp
  apply hn i
  rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hi
  exact Config.mem_window.mpr hi

end Annular
