-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Definitions
public import FourierGaps.PeriodOrbits

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

/-- Two occurrences with the same motif label differ by a period. -/
private theorem motif_sub_isPeriod {X : Config} (P : Presentation X)
    (a b : X.Site) (h : (P.label.symm a).1 = (P.label.symm b).1) :
    IsPeriod X (X.pos a - X.pos b) := by
  have hpos (k : X.Site) :
      X.pos k = P.motif (P.label.symm k).1 +
        latticeShift P.basis (P.label.symm k).2 := by
    calc
      X.pos k = X.pos (P.label (P.label.symm k)) := by
        rw [P.label.apply_symm_apply]
      _ = _ := P.sites (P.label.symm k).1 (P.label.symm k).2
  let n := (P.label.symm a).2 - (P.label.symm b).2
  have ht : X.pos a - X.pos b = latticeShift P.basis n := by
    rw [hpos a, hpos b, h, add_sub_add_left_eq_sub]
    simp only [n, latticeShift, Pi.sub_apply, Int.cast_sub, sub_smul,
      Finset.sum_sub_distrib]
  rw [ht]
  let τ : Equiv.Perm (Fin P.size × (Fin 4 → ℤ)) :=
    Equiv.prodCongr (Equiv.refl (Fin P.size)) (Equiv.addRight n)
  refine ⟨(P.label.symm.trans τ).trans P.label, ?_⟩
  intro k
  change X.pos (P.label ((P.label.symm k).1, (P.label.symm k).2 + n)) =
    X.pos k + latticeShift P.basis n
  rw [P.sites, hpos k, add_assoc]
  simp only [latticeShift, Pi.add_apply, Int.cast_add, add_smul,
    Finset.sum_add_distrib]

/-- Among one more occurrence than the number of labels, some label repeats. -/
private theorem motif_repeat {n : ℕ} (f : Fin (n + 1) → Fin n) :
    ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j := by
  by_contra h
  have hinj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i.val j.val with hij | hij | hji
    · exact (h ⟨i, j, hij, he⟩).elim
    · exact Fin.ext hij
    · exact (h ⟨j, i, hji, he.symm⟩).elim
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hc
  exact (Nat.not_succ_le_self n) hc

/-- Parametrize the segment from `z` to `x` by distance from `z`. -/
private theorem motif_segment (x z : E4) (hd : 0 < dist x z) :
    ∃ p : ℝ → E4, ∀ s : ℝ, 0 ≤ s → s ≤ dist x z →
      dist (p s) z = s ∧ dist x (p s) = dist x z - s := by
  let u := (dist x z)⁻¹ • (x - z)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
      ← dist_eq_norm, inv_mul_cancel₀ hd.ne']
  have hx : dist x z • u = x - z := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  refine ⟨fun s => z + s • u, ?_⟩
  intro s hs hsd
  constructor
  · change dist (z + s • u) z = s
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs, hu, mul_one]
  · change dist x (z + s • u) = dist x z - s
    rw [dist_eq_norm, sub_add_eq_sub_sub, ← hx, ← sub_smul, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsd), hu, mul_one]

theorem motif_cover {X : Config} (P : Presentation X) {r : ℝ} (hr : 0 < r)
    (U : E4 → Prop) (hperiod : ∀ x t : E4, IsPeriod X t → U x → U (x+t))
    (hempty : ∀ x, (∀ i : X.Site, r ≤ dist (X.pos i) x) → U x)
    (hne : ∃ x, U x) (z : E4) :
    ∃ x : E4, dist x z ≤ (4*r) * ((P.size : ℝ)+1) ∧ U x := by
  by_contra h
  let R := (4*r) * ((P.size : ℝ)+1)
  have hfar (y : E4) (hy : U y) : R < dist y z := by
    by_contra! hle
    exact h ⟨y, hle, hy⟩
  -- Choose a point of U within r of the infimum distance.
  let S : Set ℝ := {d | ∃ y : E4, U y ∧ d = dist y z}
  have hS : S.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨dist y z, y, hy, rfl⟩
  have hbd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact dist_nonneg
  obtain ⟨_, ⟨x, hx, rfl⟩, hmin⟩ :=
    exists_lt_of_csInf_lt hS (lt_add_of_pos_right (sInf S) hr)
  have hd := hfar x hx
  have h4 : 0 < 4 * r := by positivity
  have hR : 0 < R := by
    unfold R
    positivity
  obtain ⟨p, hp⟩ := motif_segment x z (hR.trans hd)
  -- Every sampled center on the segment has a site within distance r.
  let s (k : Fin (P.size + 1)) : ℝ := 4 * r * (k.val : ℝ)
  have hs (k : Fin (P.size + 1)) : s k ≤ R := by
    have hk : (k.val : ℝ) < (P.size : ℝ) + 1 := by
      exact_mod_cast k.isLt
    exact mul_le_mul_of_nonneg_left hk.le h4.le
  have hseg (k : Fin (P.size + 1)) :
      dist (p (s k)) z = s k ∧ dist x (p (s k)) = dist x z - s k :=
    hp (s k) (mul_nonneg h4.le (Nat.cast_nonneg k.val)) ((hs k).trans hd.le)
  have hnear (k : Fin (P.size + 1)) :
      ∃ a : X.Site, dist (X.pos a) (p (s k)) < r := by
    by_contra! hn
    have hlt := hfar (p (s k)) (hempty _ hn)
    rw [(hseg k).1] at hlt
    exact (not_lt_of_ge (hs k)) hlt
  choose f hf using hnear
  -- A repeated motif label supplies a period pointing back along the segment.
  obtain ⟨i, j, hij, heq⟩ :=
    motif_repeat (n := P.size) (fun k => (P.label.symm (f k)).1)
  have hgap : s i + 4 * r ≤ s j := by
    have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hm := mul_le_mul_of_nonneg_left hle h4.le
    rw [mul_add, mul_one] at hm
    exact hm
  let t := X.pos (f i) - X.pos (f j)
  have ht : IsPeriod X t := motif_sub_isPeriod P (f i) (f j) heq
  have hlow : sInf S ≤ dist (x + t) z :=
    csInf_le hbd ⟨x + t, hperiod x t ht hx, rfl⟩
  have htrans : X.pos (f j) + t = X.pos (f i) := by
    unfold t
    abel
  have htri := dist_triangle (x + t) (X.pos (f j) + t) z
  rw [dist_add_right, htrans] at htri
  have hi := dist_triangle (X.pos (f i)) (p (s i)) z
  have hj := dist_triangle x (p (s j)) (X.pos (f j))
  rw [(hseg i).1] at hi
  rw [(hseg j).2, dist_comm (p (s j)) (X.pos (f j))] at hj
  linarith only [hr, hmin, hlow, hgap, htri, hi, hj, hf i, hf j]

end BallRigidity
