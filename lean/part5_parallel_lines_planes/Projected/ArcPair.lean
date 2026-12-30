-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ArbitraryArc

/-!
# The middle half of the frequency square
Version 1.00. Part II, Section 4. Apply the one-dimensional short-arc
theorems to rows and columns. The possible mixed phase disappears because
all horizontal frequencies lift to the same open half interval.
-/

@[expose] public section
noncomputable section
namespace Projected

set_option autoImplicit false

open FourierGaps FourierGaps.Line

/-- A bounded sequence with spectrum in (1/4, 3/4) modulo one. -/
def MiddleArc (a : SeqC) : Prop :=
  (∃ C : ℝ, ∀ n, ‖a n‖ ≤ C) ∧
  ∀ x, Wave a x → ∃ k : ℤ, x - (k : ℝ) ∈ Set.Ioo (1/4 : ℝ) (3/4)

/-- The slice formulation of box (4). The bound and the margin from the
endpoints may depend on the slice. -/
def ArcBox (a : ℤ × ℤ → ℂ) : Prop :=
  (∀ n, MiddleArc (fun m => a (m, n))) ∧
  (∀ m, MiddleArc (fun n => a (m, n)))

variable {a b : SeqC}

theorem MiddleArc.of_arcAt {d : ℝ} (h : ArcAt (1/2) d a) (hd : d < 1/4) :
    MiddleArc a := by
  refine ⟨⟨1, h.1⟩, ?_⟩
  intro x hx
  obtain ⟨k, hk⟩ := ((arcAt_iff_spectrum _ _ _).mp h).2 x hx
  obtain ⟨hl, hu⟩ := abs_le.mp hk
  exact ⟨k, by constructor <;> linarith only [hl, hu, hd]⟩

private theorem gap_near {x : ℝ} (h : ¬ Wave a x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Set.Ioo (x - ε) (x + ε), ¬ Wave a y := by
  by_contra! hn
  apply h
  intro ε hε
  obtain ⟨y, ⟨hl, hu⟩, hy⟩ := hn (ε/2) (half_pos hε)
  obtain ⟨φ, hc, hs, hp⟩ := hy (ε/2) (half_pos hε)
  exact ⟨φ, hc, hs.trans (Set.Ioo_subset_Ioo (by linarith only [hl])
    (by linarith only [hu])), hp⟩

/-- The two missing endpoints give room to shrink the arc. -/
private theorem MiddleArc.gap (ha : MiddleArc a) :
    ∃ d : ℝ, d < 1/4 ∧ ∀ x ∈ Set.Ioo (1/2 + d) (1/2 + 1 - d), ¬ Wave a x := by
  have h (x : ℝ) (hl : 3/4 ≤ x) (hu : x ≤ 5/4) : ¬ Wave a x := by
    intro hw
    obtain ⟨k, hk, hk'⟩ := ha.2 x hw
    have hp : 0 < (k : ℝ) := by linarith only [hl, hk']
    have hq : (k : ℝ) < 1 := by linarith only [hu, hk]
    have hp' : 0 < k := by exact_mod_cast hp
    have hq' : k < 1 := by exact_mod_cast hq
    omega
  obtain ⟨ε, hε, he⟩ := gap_near (h (3/4) le_rfl (by norm_num))
  obtain ⟨δ, hδ, hd⟩ := gap_near (h (5/4) (by norm_num) le_rfl)
  refine ⟨1/4 - min ε δ, sub_lt_self _ (lt_min hε hδ), ?_⟩
  rintro x ⟨hl, hu⟩
  rcases lt_or_ge x (3/4) with hx | hx
  · exact he x ⟨by linarith only [hl, min_le_left ε δ], by linarith only [hx, hε]⟩
  rcases le_or_gt x (5/4) with hx' | hx'
  · exact h x hx hx'
  · exact hd x ⟨by linarith only [hx', hδ], by linarith only [hu, min_le_right ε δ]⟩

theorem MiddleArc.arcAt (ha : MiddleArc a) (hb : BoundedSeq a) :
    ∃ d : ℝ, d < 1/4 ∧ ArcAt (1/2) d a := by
  obtain ⟨d, hd, hg⟩ := ha.gap
  exact ⟨d, hd, hb, hg⟩

/-- Normalize the bound and center the arc without changing the support. -/
private theorem MiddleArc.centered (ha : MiddleArc a) :
    ∃ (d : ℝ) (b : SeqC), d < 1/4 ∧ Arc d b ∧ ∀ n, b n ≠ 0 ↔ a n ≠ 0 := by
  obtain ⟨C, hC⟩ := ha.1
  let R : ℝ := max 1 C
  have hr : 0 < R := zero_lt_one.trans_le (le_max_left 1 C)
  have hr' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let u : SeqC := fun n => a n / (R : ℂ)
  obtain ⟨d, hd, hg⟩ := ha.gap
  have hu : ArcAt (1/2) d u := by
    constructor
    · intro n
      dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_iff₀ hr, one_mul]
      exact (hC n).trans (le_max_right 1 C)
    · intro x hx hw
      have he : (fun n => (R : ℂ) * u n) = a := by
        funext n
        exact mul_div_cancel₀ _ hr'
      have hw' := wave_scale hr' hw
      rw [he] at hw'
      exact hg x hx hw'
  refine ⟨d, _, hd, ArcAt.center _ _ _ hu, ?_⟩
  intro n
  simp [u, freq, hr']

theorem MiddleArc.intersection (ha : MiddleArc a) (hb : MiddleArc b)
    (ha' : ∃ m, a m ≠ 0) (hb' : ∃ n, b n ≠ 0) :
    ∃ k, a k ≠ 0 ∧ b k ≠ 0 := by
  obtain ⟨d, u, hd, hu, hu'⟩ := ha.centered
  obtain ⟨e, v, he, hv, hv'⟩ := hb.centered
  obtain ⟨m, hm⟩ := ha'
  obtain ⟨n, hn⟩ := hb'
  obtain ⟨k, hk, hk'⟩ := hu.intersection hv (by linarith only [hd, he])
    ⟨m, (hu' m).mpr hm⟩ ⟨n, (hv' n).mpr hn⟩
  exact ⟨k, (hu' k).mp hk, (hv' k).mp hk'⟩

theorem MiddleArc.character (ha : MiddleArc a) (h : ∀ n, ‖a n‖ = 1) :
    ∃ s ∈ Set.Ioo (1/4 : ℝ) (3/4), ∀ n : ℤ, a n = a 0 * freq s (n : ℂ) := by
  obtain ⟨d, hd, hc⟩ := ha.arcAt (fun n => (h n).le)
  obtain ⟨s, hs, he⟩ := ArcAt.character_in_arc _ _ _ hc hd h
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  exact ⟨s, ⟨by linarith only [hl, hd], by linarith only [hu, hd]⟩, he⟩

variable {f g : ℤ × ℤ → ℂ}

/-- First intersect two nonempty rows to obtain a common column.
Intersect that column in the two arrays to obtain a common point. -/
theorem ArcBox.intersection (hf : ArcBox f) (hg : ArcBox g)
    (hf' : ∃ z, f z ≠ 0) (hg' : ∃ z, g z ≠ 0) :
    ∃ z, f z ≠ 0 ∧ g z ≠ 0 := by
  obtain ⟨⟨i, j⟩, hij⟩ := hf'
  obtain ⟨⟨k, l⟩, hkl⟩ := hg'
  obtain ⟨m, hm, hm'⟩ := (hf.1 j).intersection (hg.1 l) ⟨i, hij⟩ ⟨k, hkl⟩
  obtain ⟨n, hn, hn'⟩ := (hf.2 m).intersection (hg.2 m) ⟨j, hm⟩ ⟨l, hm'⟩
  exact ⟨(m, n), hn, hn'⟩

/-- Equivalently, two nonzero sequences satisfying (4) have overlapping supports. -/
theorem ArcBox.not_disjoint (hf : ArcBox f) (hg : ArcBox g) (hf' : f ≠ 0) (hg' : g ≠ 0) :
    ¬ Disjoint (Function.support f) (Function.support g) := by
  obtain ⟨z, hz, hz'⟩ := hf.intersection hg (Function.ne_iff.mp hf') (Function.ne_iff.mp hg')
  exact fun h => Set.disjoint_left.mp h (show z ∈ Function.support f from hz) hz'

-- The difference of the two sums is integral and lies strictly between -1 and 1.
private theorem freq_one_inj {x y : ℝ} (hl : -1 < x - y) (hu : x - y < 1)
    (he : freq x 1 = freq y 1) : x = y := by
  have h : freq (x - y) 1 = 1 := by
    apply mul_right_cancel₀ (show freq y 1 ≠ 0 from Complex.exp_ne_zero _)
    rw [← freq_add, sub_add_cancel, one_mul, he]
  rw [freq, mul_one, exp_two_pi_I_mul_real_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [hk] at hl hu
  have hl' : -1 < k := by exact_mod_cast hl
  have hu' : k < 1 := by exact_mod_cast hu
  rw [show k = 0 by omega, Int.cast_zero] at hk
  exact sub_eq_zero.mp hk

-- Subtracting the first row frequency gives a bounded additive function.
private theorem constant_of_affine {s : ℤ → ℝ}
    (hs : ∀ n, s n ∈ Set.Ioo (1/4 : ℝ) (3/4))
    (hadd : ∀ i j, s (i + j) + s 0 = s i + s j) (n : ℤ) : s n = s 0 := by
  let d : ℤ →+ ℝ :=
    { toFun := fun i => s i - s 0
      map_zero' := sub_self _
      map_add' := fun i j => by linarith only [hadd i j] }
  have hb (i : ℤ) : |d i| < 1/2 := by
    change |s i - s 0| < 1/2
    rw [abs_lt]
    constructor <;> linarith only [(hs i).1, (hs i).2, (hs 0).1, (hs 0).2]
  by_contra hn
  have hp : 0 < |d n| := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨k, hk⟩ := exists_nat_gt ((1/2) / |d n|)
  have h := hb (k • n)
  rw [map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast] at h
  exact h.not_ge ((div_lt_iff₀ hp).mp hk).le

private theorem ArcBox.column_mul (hf : ArcBox f) (h : ∀ z, ‖f z‖ = 1) (m i j : ℤ) :
    f (m, i + j) * f (m, 0) = f (m, i) * f (m, j) := by
  obtain ⟨t, _, ht⟩ := (hf.2 m).character (fun n => h (m, n))
  rw [ht (i + j), ht i, ht j, Int.cast_add, freq_arg_add]
  ring

/-- Comparing columns 0 and 1 gives the identity
`s (i + j) + s 0 = s i + s j` modulo one. Both sides lie in (1/2, 3/2),
so they agree in ℝ. Boundedness then excludes any nonzero mixed term. -/
theorem ArcBox.row_frequency_constant (hf : ArcBox f) (h : ∀ z, ‖f z‖ = 1)
    {s : ℤ → ℝ} (hs : ∀ n, s n ∈ Set.Ioo (1/4 : ℝ) (3/4))
    (he : ∀ n, f (1, n) = f (0, n) * freq (s n) 1) :
    ∀ n, s n = s 0 := by
  apply constant_of_affine hs
  intro i j
  have hne (k : ℤ) : f (0, k) ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  refine freq_one_inj ?_ ?_ ?_
  · linarith only [(hs (i + j)).1, (hs 0).1, (hs i).2, (hs j).2]
  · linarith only [(hs (i + j)).2, (hs 0).2, (hs i).1, (hs j).1]
  rw [freq_add, freq_add]
  have hm := hf.column_mul h 1 i j
  simp only [he] at hm
  rw [mul_mul_mul_comm, mul_mul_mul_comm (f (0, i)), hf.column_mul h 0 i j] at hm
  exact mul_left_cancel₀ (mul_ne_zero (hne i) (hne j)) hm

/-- A unimodular sequence in the box is its value at the origin times
one character, with both frequencies in the specified open intervals. -/
theorem ArcBox.character (hf : ArcBox f) (h : ∀ z, ‖f z‖ = 1) :
    ∃ s ∈ Set.Ioo (1/4 : ℝ) (3/4), ∃ t ∈ Set.Ioo (1/4 : ℝ) (3/4),
      ∀ z : ℤ × ℤ, f z = f (0, 0) * (freq s (z.1 : ℂ) * freq t (z.2 : ℂ)) := by
  choose s hs he using fun n => (hf.1 n).character (fun m => h (m, n))
  obtain ⟨t, ht, ht'⟩ := (hf.2 0).character (fun n => h (0, n))
  have hc := hf.row_frequency_constant h hs (fun n => by simpa only [Int.cast_one] using he n 1)
  refine ⟨s 0, hs 0, t, ht, ?_⟩
  rintro ⟨m, n⟩
  rw [he n m, ht' n, hc n, mul_assoc, mul_comm (freq t _)]

end Projected
