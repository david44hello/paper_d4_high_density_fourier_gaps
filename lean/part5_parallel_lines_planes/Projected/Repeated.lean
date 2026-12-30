-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Detection

/-!
# Part III. Coincident rows at half-density
Version 1.00. Two labels at each transverse position carry identical square lattices.
The rectangular period cell has volume four and contains two occurrences.

For a square of side s = √(2δ), rounding gives covering radius at most √δ.
Set δ = min(1, C²), d = (2 - η)/δ and height step H = 2/(2 - η).
Then δd attains the allowed bound and s²dH = 4.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace Matrix

set_option autoImplicit false

/-- A fixed-row representation at the product bound. Height depends only on the
integer part of the row label. Every site has a coincident partner in the same
column and at the same height, with a different row label in this representation. -/
def DoubledRows (C η : ℝ) (X : Config) : Prop :=
  ∃ (a : Pair) (δ d H : ℝ) (f : X.Site → (ℤ × Fin 2) × ℤ),
    Orthonormal ℝ a ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < δ * d ∧ δ * d = 2 - η ∧ 0 < H ∧
    (∀ i, ⟪a 0, X.pos i⟫_ℝ = d * ((f i).2 : ℝ) ∧
          ⟪a 1, X.pos i⟫_ℝ = H * ((f i).1.1 : ℝ)) ∧
    (∀ z, ∃ b, Coset X {i | f i = z} a b ∧ area b = 2 * δ ∧ Covers a b C) ∧
    ∀ i, ∃ j, (f i).1.2 ≠ (f j).1.2 ∧ (f i).1.1 = (f j).1.1 ∧
      (f i).2 = (f j).2 ∧ X.pos i = X.pos j

variable {C η : ℝ} {X : Config}

theorem DoubledRows.fixedRows (h : DoubledRows C η X) : FixedRows C η X := by
  obtain ⟨a, δ, d, H, f, ha, hδ, hle, hp, heq, _, hc, hf, _⟩ := h
  refine ⟨a, 0, δ, d, ℤ × Fin 2, inferInstance, fun _ => 0, fun j => H * j.1,
    f, ha, hδ, hle, hp, heq.le, fun i => ?_, hf⟩
  simpa using hc i

/-- The copy index distinguishes all occurrences at a given physical position,
since each individual Bravais fiber is simple. -/
theorem DoubledRows.unique_partner (h : DoubledRows C η X) (i : X.Site) :
    ∃! j, i ≠ j ∧ X.pos i = X.pos j := by
  obtain ⟨a, δ, d, H, f, _, hδ, _, hp, _, hH, hc, hf, ht⟩ := h
  have hd : 0 < d := pos_of_mul_pos_right hp hδ.le
  have inj (j k : X.Site) (he : X.pos j = X.pos k)
      (hr : (f j).1.2 = (f k).1.2) : j = k := by
    have hz : f j = f k := by
      refine Prod.ext (Prod.ext ?_ hr) ?_
      · apply Int.cast_injective (α := ℝ)
        apply mul_left_cancel₀ hH.ne'
        rw [← (hc j).2, ← (hc k).2, he]
      · apply Int.cast_injective (α := ℝ)
        apply mul_left_cancel₀ hd.ne'
        rw [← (hc j).1, ← (hc k).1, he]
    obtain ⟨b, hb, _⟩ := hf (f k)
    have hB : Bravais X {l | f l = f k} a := ⟨b, hb⟩
    exact hB.injOn_pos hz rfl he
  obtain ⟨j, hne, _, _, he⟩ := ht i
  refine ⟨j, ⟨fun hij => hne (congrArg (fun k => (f k).1.2) hij), he⟩, ?_⟩
  rintro k ⟨hik, hek⟩
  have hne' : (f i).1.2 ≠ (f k).1.2 := fun hr => hik (inj i k hek hr)
  exact inj k j (hek.symm.trans he) (by omega)

theorem DoubledRows.not_injective (h : DoubledRows C η X) : ¬ Function.Injective X.pos := by
  have partner := h.unique_partner
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hf, _⟩ := h
  obtain ⟨_, ⟨_, _, _, e, _⟩, _⟩ := hf 0
  obtain ⟨j, hne, he⟩ := (partner (e 0).val).exists
  exact fun hinj => hne (hinj he)

/-- Even a different fixed-row representation must place distinct row labels
at one transverse position. The conclusion uses the given labels and shifts. -/
theorem DoubledRows.repeated_transverse (h : DoubledRows C η X)
    {I : Type} {a : Pair} {p : E4} {d : ℝ} {t u : I → ℝ} {f : X.Site → I × ℤ}
    (hd : 0 < d)
    (hc : ∀ i, ⟪a 0, X.pos i - p⟫_ℝ = d * ((f i).2 : ℝ) + t (f i).1 ∧
               ⟪a 1, X.pos i - p⟫_ℝ = u (f i).1)
    (hf : ∀ z, Bravais X {i | f i = z} a) :
    ∃ i j, (f i).1 ≠ (f j).1 ∧ X.pos i = X.pos j ∧
      d * ((f i).2 : ℝ) + t (f i).1 = d * ((f j).2 : ℝ) + t (f j).1 ∧
      u (f i).1 = u (f j).1 := by
  obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp h.not_injective
  have hx : d * ((f i).2 : ℝ) + t (f i).1 = d * ((f j).2 : ℝ) + t (f j).1 := by
    rw [← (hc i).1, ← (hc j).1, he]
  refine ⟨i, j, ?_, he, hx, by rw [← (hc i).2, ← (hc j).2, he]⟩
  intro hr
  rw [hr] at hx
  have hk : (f i).2 = (f j).2 :=
    Int.cast_injective (α := ℝ) (mul_left_cancel₀ hd.ne' (add_right_cancel hx))
  exact hne ((hf (f j)).injOn_pos (Prod.ext hr hk) rfl he)

namespace Repeated

private def axes : Pair := fun k => EuclideanSpace.single (![2, 3] k) 1

private theorem ortho : Orthonormal ℝ axes :=
  EuclideanSpace.orthonormal_single.comp (![2, 3] : Fin 2 → Fin 4)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)

private def square (s : ℝ) : Pair :=
  ![WithLp.toLp 2 ![s, 0, 0, 0], WithLp.toLp 2 ![0, s, 0, 0]]

private theorem square_area (s : ℝ) : area (square s) = s ^ 2 := by
  rw [area, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Fin.sum_univ_four]
  simp [square, ← sq]
  exact Real.sqrt_sq (sq_nonneg _)

private theorem square_horizontal (s : ℝ) (k : Fin 2) : horizontal axes (square s k) := by
  intro i
  fin_cases i <;> fin_cases k <;> simp [axes, square, EuclideanSpace.inner_single_left]

private theorem round_error {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (x - round (x / s) * s) ^ 2 ≤ s ^ 2 / 4 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round (x / s)) 2
  rw [sq_abs] at h
  rw [show x - round (x / s) * s = (x / s - round (x / s)) * s by
    rw [sub_mul, div_mul_cancel₀ _ hs.ne'], mul_pow]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg s)]

private theorem square_covers {s : ℝ} (hs : 0 < s) (hC : 0 < C) (hc : s^2 ≤ 2 * C^2) :
    Covers axes (square s) C := by
  intro v hv
  have hv₂ : v 2 = 0 := by simpa [axes, EuclideanSpace.inner_single_left] using hv 0
  have hv₃ : v 3 = 0 := by simpa [axes, EuclideanSpace.inner_single_left] using hv 1
  have he (m n : ℤ) : dist v (shift₂ (square s) (m, n)) ^ 2 =
      (v 0 - m * s) ^ 2 + (v 1 - n * s) ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
    simp [shift₂, square, hv₂, hv₃, sq]
  refine ⟨(round (v 0 / s), round (v 1 / s)), ?_⟩
  apply le_of_sq_le_sq _ hC.le
  rw [he]
  linarith only [hc, round_error hs (v 0), round_error hs (v 1)]

private abbrev Column := (ℤ × Fin 2) × ℤ

/-- Rearrange the rectangular lattice coordinates as row, copy, column and
horizontal integer pair. The copy index is the label of the motif point. -/
private def coords : (Column × Label) ≃ Fin 2 × (Fin 4 → ℤ) where
  toFun q := (q.1.1.2, ![q.2.1, q.2.2, q.1.2, q.1.1.1])
  invFun q := (((q.2 3, q.1), q.2 2), q.2 0, q.2 1)
  left_inv _ := rfl
  right_inv q := by
    refine Prod.ext rfl ?_
    funext k
    fin_cases k <;> rfl

private def point (s d H : ℝ) (z : Column) (w : Label) : E4 :=
  WithLp.toLp 2 ![s * w.1, s * w.2, d * z.2, H * z.1.1]

private theorem cell {s d H : ℝ} (hs : 0 < s) (hd : 0 < d) (hH : 0 < H)
    (hvol : s^2 * d * H = 4) :
    ∃ X : Config, X.HalfDensity ∧ X.Periodic ∧
      ∃ e : (Column × Label) ≃ X.Site, ∀ z w, X.pos (e (z, w)) = point s d H z w := by
  let L := ![s, s, d, H]
  have hL (i : Fin 4) : 0 < L i := by
    fin_cases i <;> simp [L, hs, hd, hH]
  have hv : (∏ i, L i) = 2 * ((2 : ℕ) : ℝ) := by
    norm_num [Fin.prod_univ_four, L, ← sq]
    exact hvol
  obtain ⟨X, P, e, hb, hp, hX⟩ :=
    rect_half_density L hL (fun _ : Fin 2 => (0 : E4)) (by decide) hv
  refine ⟨X, hX, ⟨P.basis, P.size, P.motif, P.label, P.independent, P.sites⟩,
    coords.trans ((e.prodCongr (Equiv.refl _)).trans P.label), ?_⟩
  intro z w
  change X.pos (P.label (e z.1.2, ![w.1, w.2, z.2, z.1.1])) = _
  rw [P.sites, hp, zero_add, hb]
  ext k
  rw [rect_shift]
  fin_cases k <;> rfl

private def fiber (e : (Column × Label) ≃ X.Site) (z : Column) :
    Label ≃ {i : X.Site | (e.symm i).1 = z} where
  toFun w := ⟨e (z, w), by simp⟩
  invFun i := (e.symm i.val).2
  left_inv w := by simp
  right_inv := by
    rintro ⟨i, hi⟩
    apply Subtype.ext
    change e (z, (e.symm i).2) = i
    rw [← show (e.symm i).1 = z from hi, e.apply_symm_apply]

private theorem coset {s d H : ℝ} (hs : 0 < s) (e : (Column × Label) ≃ X.Site)
    (he : ∀ z w, X.pos (e (z, w)) = point s d H z w) (z : Column) :
    Coset X {i | (e.symm i).1 = z} axes (square s) := by
  refine ⟨area_pos_iff.mp (by rw [square_area]; positivity), square_horizontal s,
    point s d H z 0, fiber e z, fun w => ?_⟩
  change X.pos (e (z, w)) = _
  rw [he]
  ext k
  fin_cases k <;> simp [point, shift₂, square, mul_comm]

private theorem doubled {δ s d H : ℝ} (hδ : 0 < δ) (hle : δ ≤ 1)
    (hC : 0 < C) (hc : δ ≤ C^2) (hs : 0 < s) (hsq : s^2 = 2 * δ)
    (hp : 0 < δ * d) (hd : δ * d = 2 - η) (hH : 0 < H)
    (e : (Column × Label) ≃ X.Site) (he : ∀ z w, X.pos (e (z, w)) = point s d H z w) :
    DoubledRows C η X := by
  refine ⟨axes, δ, d, H, fun i => (e.symm i).1, ortho, hδ, hle, hp, hd, hH, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨⟨z, w⟩, rfl⟩ := e.surjective i
    simp [he, axes, EuclideanSpace.inner_single_left, point]
  · intro z
    exact ⟨square s, coset hs e he z, (square_area s).trans hsq,
      square_covers hs hC (by linarith only [hsq, hc])⟩
  · intro i
    obtain ⟨⟨⟨⟨j, r⟩, k⟩, w⟩, rfl⟩ := e.surjective i
    obtain ⟨r', hr⟩ := exists_ne r
    refine ⟨e (((j, r'), k), w), ?_⟩
    simp [he, point, Ne.symm hr]

end Repeated

open Repeated in
/-- Two copies per cell realize the endpoint even for arbitrarily small positive
covering bounds. Both copies use the same horizontal and transverse coordinates. -/
theorem repeated_fixedRows_witness (hC : 0 < C) (hη : η < 2) :
    ∃ X : Config, X.HalfDensity ∧ X.Periodic ∧ FixedRows C η X ∧ DoubledRows C η X := by
  let δ := min 1 (C^2)
  let s := Real.sqrt (2 * δ)
  let d := (2 - η) / δ
  let H := 2 / (2 - η)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hm : 0 < 2 - η := sub_pos.mpr hη
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsq : s^2 = 2 * δ := Real.sq_sqrt (by positivity)
  have hd : δ * d = 2 - η := mul_div_cancel₀ _ hδ.ne'
  have hH : 0 < H := div_pos (by norm_num) hm
  have hv : s^2 * d * H = 4 := by
    rw [hsq, mul_assoc 2 δ d, hd, mul_assoc, show (2 - η) * H = 2 from mul_div_cancel₀ _ hm.ne']
    norm_num
  obtain ⟨X, hX, hper, e, he⟩ := cell hs (div_pos hm hδ) hH hv
  have h := doubled hδ (min_le_left _ _) hC (min_le_right _ _) hs hsq
    (hd.trans_gt hm) hd hH e he
  exact ⟨X, hX, hper, h.fixedRows, h⟩

/-- A closed instance with unit covering bound, unit margin and repeated sites. -/
theorem repeated_example :
    ∃ X : Config, X.HalfDensity ∧ X.Periodic ∧ FixedRows 1 1 X ∧ DoubledRows 1 1 X ∧
      ¬ Function.Injective X.pos := by
  obtain ⟨X, hX, hp, hf, h⟩ := repeated_fixedRows_witness zero_lt_one one_lt_two
  exact ⟨X, hX, hp, hf, h, h.not_injective⟩

end Projected
