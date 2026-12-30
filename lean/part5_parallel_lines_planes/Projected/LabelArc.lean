-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.ArcPair
public import Projected.Spectrum

/-!
# Rigidity of layer labels
Version 1.00. Part V, Section 1. Center each label's arc separately to
intersect its support with that of the label at the origin.
-/

@[expose] public section
noncomputable section
namespace Projected

set_option autoImplicit false

open FourierGaps FourierGaps.Line
open scoped Classical

/-- After modulation by `-a`, the excluded closed quarter-neighborhoods
leave the open middle half. The endpoint neighborhoods in `MiddleArc.arcAt`
give a uniform margin for this sequence. -/
theorem arcAt_of_shifted_quarter_gap {A : SeqC} {a : ℝ} (hA : BoundedSeq A)
    (hgap : ∀ t, Wave A t → ∀ k : ℤ, 1/4 < |t - a - (k : ℝ)|) :
    ∃ d : ℝ, d < 1/4 ∧ ArcAt (a + 1/2) d A := by
  let B : SeqC := fun n => freq (-a) (n : ℂ) * A n
  have hb : BoundedSeq B := by
    intro n
    simpa [B, norm_freq] using hA n
  have hm : MiddleArc B := by
    refine ⟨⟨1, hb⟩, ?_⟩
    intro x hx
    have hw := wave_mod (r := a) hx
    have he : (fun n : ℤ => freq a (n : ℂ) * B n) = A := funext (mod_center A a)
    rw [he] at hw
    have h := hgap (x + a) hw
    rw [add_sub_cancel_right] at h
    let k := ⌊x⌋
    have hl : (k : ℝ) ≤ x := Int.floor_le x
    have hu : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
    have h₁ := h k
    have h₂ := h (k + 1)
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at h₁
    rw [Int.cast_add, Int.cast_one, abs_of_nonpos (sub_nonpos.mpr hu.le)] at h₂
    exact ⟨k, h₁, by linarith only [h₂]⟩
  obtain ⟨d, hd, harc⟩ := hm.arcAt hb
  refine ⟨d, hd, hA, ?_⟩
  intro t ht hw
  apply harc.2 (t + -a) ?_ (wave_mod (r := -a) hw)
  constructor <;> linarith only [ht.1, ht.2]

section Labels

variable {I : Type*} [DecidableEq I] {L : ℤ → I} {c : SeqC}

-- Only labels that occur need to satisfy the spectral hypothesis.
private theorem label_constant_on_range (hc : ∀ n, ‖c n‖ = 1)
    (harc : ∀ i ∈ Set.range L, ∃ x d : ℝ, d < 1/4 ∧
      ArcAt x d (fun n => if L n = i then c n else 0)) :
    (∀ n, L n = L 0) ∧ Line.pure c := by
  have hne (n : ℤ) : c n ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hs (x : ℝ) (i : I) (n : ℤ) :
      freq (-x) (n : ℂ) * (if L n = i then c n else 0) ≠ 0 ↔ L n = i := by
    by_cases h : L n = i <;> simp [h, freq, hne]
  obtain ⟨x, d, hd, h₀⟩ := harc (L 0) ⟨0, rfl⟩
  have hL (n : ℤ) : L n = L 0 := by
    obtain ⟨y, e, he, hn⟩ := harc (L n) ⟨n, rfl⟩
    obtain ⟨k, hk, hk'⟩ := (ArcAt.center _ _ _ hn).intersection (ArcAt.center _ _ _ h₀)
      (by linarith only [hd, he]) ⟨n, (hs y (L n) n).mpr rfl⟩ ⟨0, (hs x (L 0) 0).mpr rfl⟩
    exact ((hs y (L n) k).mp hk).symm.trans ((hs x (L 0) k).mp hk')
  have heq : (fun n => if L n = L 0 then c n else 0) = c :=
    funext fun n => ite_eq_left (hL n)
  rw [heq] at h₀
  exact ⟨hL, ArcAt.character _ _ _ h₀ hd hc⟩

/-- Disjoint label supports cannot both be nonempty in short arcs,
even when the centers and radii vary with the label. -/
theorem label_constant_of_arcAt {center radius : I → ℝ} (hc : ∀ n, ‖c n‖ = 1)
    (hr : ∀ i, radius i < 1/4)
    (harc : ∀ i, ArcAt (center i) (radius i) (fun n => if L n = i then c n else 0)) :
    (∀ n, L n = L 0) ∧ Line.pure c :=
  label_constant_on_range hc fun i _ => ⟨center i, radius i, hr i, harc i⟩

/-- The shift can be chosen independently for each occurring label. -/
theorem label_constant_of_shifted_quarter_gap (hc : ∀ n, ‖c n‖ = 1)
    (hgap : ∀ i ∈ Set.range L, ∃ a : ℝ, ∀ t,
      Wave (fun n => if L n = i then c n else 0) t → ∀ k : ℤ, 1/4 < |t - a - (k : ℝ)|) :
    (∀ n, L n = L 0) ∧ Line.pure c := by
  apply label_constant_on_range hc
  intro i hi
  obtain ⟨a, ha⟩ := hgap i hi
  have hb : BoundedSeq (fun n => if L n = i then c n else 0) := by
    intro n
    by_cases h : L n = i <;> simp [h, hc]
  exact ⟨a + 1/2, arcAt_of_shifted_quarter_gap hb ha⟩

end Labels

/-- For a fixed first index, the row character has frequency `s n`.
The sequence of values at the row origins supplies the first frequency. -/
theorem Character₂.of_layer_characters {A : Label → ℂ} {s : ℤ → ℝ}
    (hA : ∀ z, ‖A z‖ = 1) (hs : ∀ n, s n ∈ Set.Ico (0 : ℝ) 1)
    (hlayer : ∀ n m : ℤ, A (n,m) = A (n,0) * freq (s n) (m : ℂ))
    (hgap : ∀ u ∈ Set.Ico (0 : ℝ) 1, ∃ a : ℝ, ∀ t,
      Wave (fun n => if s n = u then A (n,0) else 0) t →
        ∀ k : ℤ, 1/4 < |t - a - (k : ℝ)|) :
    Character₂ A := by
  obtain ⟨hL, r, hr⟩ := label_constant_of_shifted_quarter_gap (L := s)
    (fun n => hA (n,0)) (by rintro _ ⟨n, rfl⟩; exact hgap (s n) (hs n))
  refine ⟨r, s 0, ?_⟩
  rintro ⟨n, m⟩
  dsimp only at hr
  rw [hlayer n m, hL n, hr n]

/-- In dimension three the two frequencies of a layer form a single
label, so the same intersection argument fixes both at once. -/
theorem Character₃.of_layer_characters {A : Triple → ℂ} {s u : ℤ → ℝ}
    (hA : ∀ z, ‖A z‖ = 1) (hs : ∀ n, s n ∈ Set.Ico (0 : ℝ) 1)
    (hu : ∀ n, u n ∈ Set.Ico (0 : ℝ) 1)
    (hlayer : ∀ n m l : ℤ, A (n,m,l) = A (n,0,0) * freq (s n) (m : ℂ) * freq (u n) (l : ℂ))
    (hgap : ∀ v ∈ Set.Ico (0 : ℝ) 1, ∀ w ∈ Set.Ico (0 : ℝ) 1, ∃ a : ℝ, ∀ t,
      Wave (fun n => if (s n, u n) = (v, w) then A (n,0,0) else 0) t →
        ∀ k : ℤ, 1/4 < |t - a - (k : ℝ)|) :
    Character₃ A := by
  obtain ⟨hL, r, hr⟩ := label_constant_of_shifted_quarter_gap (L := fun n => (s n, u n))
    (fun n => hA (n,0,0)) (by rintro _ ⟨n, rfl⟩; exact hgap (s n) (hs n) (u n) (hu n))
  refine ⟨r, s 0, u 0, ?_⟩
  rintro ⟨n, m, l⟩
  obtain ⟨hs', hu'⟩ := Prod.mk.inj (hL n)
  dsimp only at hr
  rw [hlayer n m l, hs', hu', hr n]

end Projected
