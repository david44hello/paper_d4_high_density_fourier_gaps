-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Definitions

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem regular_transport {X Y : Config} {A : Set X.Site} {B : Set Y.Site}
    {r e ε : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (hp : 0 < ε) (hs : ε ≤ 1 / 4)
    (hA : ∀ i, ‖X.pos i‖ < r + 4 → i ∈ A) (hB : ∀ j, ‖Y.pos j‖ < r + 4 → j ∈ B)
    (f : A ≃ B) (hf : ∀ i : A, dist (X.pos i.val) (Y.pos (f i).val) < ε)
    (i : A) (hi : ‖X.pos i.val‖ < r) (h : RegularAt X e i.val) :
    RegularAt Y (e + 12 * ε) (f i).val := by
  have hnorm (x y : E4) : ‖y‖ ≤ dist x y + ‖x‖ := by
    rw [dist_comm x y]
    simpa only [dist_zero_right] using dist_triangle y x (0 : E4)
  have hmove {x y u v : E4} (hx : dist x u < ε) (hy : dist y v < ε)
      (hd : dist x y ≤ 2) :
      dist u v ^ 2 ≤ dist x y ^ 2 + 12 * ε := by
    rw [dist_comm x u] at hx
    have ht : dist u v ≤ dist x y + 2 * ε := by
      linarith only [dist_triangle u x v, dist_triangle x y v, hx, hy]
    have hb : dist x y + ε ≤ 3 := by
      linarith only [hd, hs]
    refine (pow_le_pow_left₀ dist_nonneg ht 2).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hb hp.le]
  obtain ⟨hlo, F, hcard, hnot, hup⟩ := h
  constructor
  · intro j hj
    rcases lt_or_ge (dist (Y.pos (f i).val) (Y.pos j)) 2 with hd | hd
    · have hjB : j ∈ B := by
        apply hB
        linarith only [hi, hs, hf i, hd,
          hnorm (X.pos i.val) (Y.pos (f i).val),
          hnorm (Y.pos (f i).val) (Y.pos j)]
      obtain ⟨k, hk⟩ := f.surjective ⟨j, hjB⟩
      have hkj : (f k).val = j := congrArg (fun b : B => b.val) hk
      rw [← hkj] at hj hd ⊢
      have hki : k.val ≠ i.val := by
        intro heq
        exact hj (congrArg (fun a : A => (f a).val) (Subtype.ext heq))
      have hi' := hf i
      have hk' := hf k
      rw [dist_comm] at hi' hk'
      linarith only [hlo k.val hki, hmove hi' hk' hd.le]
    · nlinarith only [he, hp, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hd 2]
  · have hnear (j : X.Site) (hj : j ∈ F) : dist (X.pos i.val) (X.pos j) ≤ 2 := by
      nlinarith only [hup j hj, he', sq_nonneg (dist (X.pos i.val) (X.pos j) - 2)]
    have hmem (j : X.Site) (hj : j ∈ F) : j ∈ A := by
      apply hA
      linarith only [hi, hnear j hj, hnorm (X.pos i.val) (X.pos j)]
    let g : {j : X.Site // j ∈ F} ↪ Y.Site :=
      ⟨fun ⟨j, hj⟩ => (f ⟨j, hmem j hj⟩).val, by
        rintro ⟨j, hj⟩ ⟨k, hk⟩ hjk
        have heq : f ⟨j, hmem j hj⟩ = f ⟨k, hmem k hk⟩ := Subtype.ext hjk
        have hval : j = k := congrArg (fun a : A => a.val) (f.injective heq)
        exact Subtype.ext hval⟩
    refine ⟨F.attach.map g, ?_, ?_, ?_⟩
    · rw [Finset.card_map, Finset.card_attach, hcard]
    · intro hiF
      obtain ⟨⟨j, hj⟩, _, hji⟩ := Finset.mem_map.mp hiF
      have heq : f ⟨j, hmem j hj⟩ = f i := Subtype.ext hji
      have hval : j = i.val := congrArg (fun a : A => a.val) (f.injective heq)
      exact hnot (hval ▸ hj)
    · intro j hj
      obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_map.mp hj
      rw [← add_assoc]
      exact (hmove (hf i) (hf ⟨k, hmem k hk⟩) (hnear k hk)).trans
        (add_le_add (hup k hk) le_rfl)

end BallRigidity
