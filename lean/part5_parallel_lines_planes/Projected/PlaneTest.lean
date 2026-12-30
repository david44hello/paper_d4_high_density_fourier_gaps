-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Planar
public import Projected.PairBasis
public import Projected.SectionTest
public import Projected.Extension
public import Projected.LineLimit
public import Projected.ReducedCover
public import Projected.Cardinal

/-!
# Testing a single plane
Version 1.00. Transverse cardinal functions extract a product test in either orientation inside a fiber.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap Classical

variable {a u : Pair} {X : Config} {t : E4} {f : X.Site → Label}

theorem Axes.shift_origin (hu : Axes a u) (p : E4) (hf : Coordinates X a t f) :
    ∃ o : E4, Coordinates X a o f ∧ ∀ i k, ⟪u k,X.pos i-o⟫_ℝ = ⟪u k,X.pos i-p⟫_ℝ := by
  let r := ⟪u 0,p-t⟫_ℝ • u 0 + ⟪u 1,p-t⟫_ℝ • u 1
  have ha (j : Fin 2) : ⟪a j, r⟫_ℝ = 0 := by
    simp [r, inner_add_right, real_inner_smul_right, hu.2 0 j, hu.2 1 j]
  refine ⟨t+r, ?_, ?_⟩
  · intro i
    simp only [sub_add_eq_sub_sub, inner_sub_right, ha, sub_zero]
    simpa only [inner_sub_right] using hf i
  · intro i k
    have he : ⟪u k,r⟫_ℝ = ⟪u k,p-t⟫_ℝ := by
      fin_cases k <;> simp [r, inner_add_right, real_inner_smul_right, orthonormal_iff_ite.mp hu.1,hu.1.norm_eq_one]
    rw [sub_add_eq_sub_sub, inner_sub_right, he, ← inner_sub_right,
      sub_sub_sub_cancel_right]

theorem Axes.split_norm (hu : Axes a u) (s r x y : ℝ) (z : Label) :
    ‖s • a 0 + r • a 1 + x • u 0 + y • u 1 - shift₂ a z‖^2 =
      ‖(s-z.1) • a 0 + (r-z.2) • a 1‖^2 + x^2 + y^2 := by
  have he : s • a 0 + r • a 1 + x • u 0 + y • u 1 - shift₂ a z =
      (s-z.1) • a 0 + (r-z.2) • a 1 + x • u 0 + y • u 1 := by
    unfold shift₂
    module
  rw [he, norm_add_sq_real, norm_add_sq_real]
  simp [inner_add_left, real_inner_smul_right, real_inner_smul_left,
    hu.2 0 0, hu.2 0 1, hu.2 1 0, hu.2 1 1, hu.1.norm_eq_one, norm_smul,
    Real.norm_eq_abs, hu.1.inner_eq_zero (show (0:Fin 2) ≠ 1 by decide)]

def TestRegion (a : Pair) (l r g h : Test) : Prop :=
  ∀ s ∈ tsupport l, ∀ t ∈ tsupport r, ∀ x ∈ tsupport g, ∀ y ∈ tsupport h,
    Near₂ (a 0) (a 1) (1 - (x^2+y^2)) s t

def TestCenter (l r g h : Test) : Prop :=
  ∀ i j : ℤ, (i,j) ≠ (0,0) → l i * r j * g 0 * h 0 = 0

theorem plane_test_sum (hg : X.UnitGap) (ha : LinearIndependent ℝ a) (hf : Coordinates X a t f)
    (hu : Axes a u) (p : E4) (l r g h : Test)
    (hl : HasCompactSupport l) (hr : HasCompactSupport r)
    (hg' : HasCompactSupport g) (hh : HasCompactSupport h)
    (ht : TestRegion a l r g h) (hz : TestCenter l r g h) :
    HasSum (fun i => atInt l (f i).1 * atInt r (f i).2 * planarValue u g h (X.pos i - p))
      (((1 / (2 * area a) : ℝ):ℂ) * l 0 * r 0 * g 0 * h 0) := by
  obtain ⟨o,ho,he⟩ := hu.shift_origin p hf
  obtain ⟨hi,hvol⟩ := pair_volume ha hu.1.linearIndependent hu.2
  have huvol : area u = 1 := by
    simp [area, hu.1.norm_eq_one, hu.1.inner_eq_zero (show (0:Fin 2) ≠ 1 by decide)]
  rw [huvol,mul_one] at hvol
  let G : Fin 4 → Test := ![l,r,g,h]
  have hG : ∀ j, HasCompactSupport (G j) := by
    intro j
    fin_cases j
    · exact hl
    · exact hr
    · exact hg'
    · exact hh
  obtain ⟨F,hFc,hF,hFour⟩ := tensor_in_basis hi G hG
  let e := latticeLinearEquiv (pairFrame a u) hi
  have he' (y : E4) : F (e y) = l (y 0) * r (y 1) * g (y 2) * h (y 3) := by
    rw [show F (e y) = _ from hF y,Fin.prod_univ_four]
    rfl
  have hz' (z : Label) : F (shift₂ a z) = l z.1 * r z.2 * g 0 * h 0 := by
    let y : E4 := WithLp.toLp 2 ![(z.1:ℝ), (z.2:ℝ), 0, 0]
    have hy : e y = shift₂ a z := by
      simp [e,y,latticeLinearEquiv_apply,Fin.sum_univ_four,pairFrame,shift₂]
    rw [← hy,he']
    rfl
  have hs : ∀ x ∈ tsupport F, ∃ w ∈ Set.range (shift₂ a), dist x w < 1 := by
    have hc (j : Fin 4) : tsupport F ⊆ (fun x => e.symm x j) ⁻¹' tsupport (G j) := by
      refine closure_minimal ?_ ((isClosed_tsupport _).preimage (by fun_prop))
      intro x hx
      obtain ⟨y,rfl⟩ := e.surjective x
      change F (e y) ≠ 0 at hx
      rw [show F (e y) = _ from hF y] at hx
      change e.symm (e y) j ∈ tsupport (G j)
      rw [e.symm_apply_apply]
      exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx j (Finset.mem_univ _))
    intro x hx
    let y := e.symm x
    obtain ⟨i,j,hij⟩ := ht (y 0) (hc 0 hx) (y 1) (hc 1 hx) (y 2) (hc 2 hx) (y 3) (hc 3 hx)
    refine ⟨_,⟨(i,j),rfl⟩,?_⟩
    have hxy : x = y 0 • a 0 + y 1 • a 1 + y 2 • u 0 + y 3 • u 1 := by
      calc
        x = e y := (e.apply_symm_apply x).symm
        _ = _ := by rw [show e y = _ from latticeLinearEquiv_apply _ hi y, Fin.sum_univ_four]; rfl
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [hxy, hu.split_norm]
    dsimp only
    linarith only [hij]
  have hsum := gap_extension (gap_recenter hg o) (Set.range (shift₂ a))
    (by rintro _ ⟨z,rfl⟩; exact (IntegralOn.shift₂ (integralOn_of_plane_coords hf) z).translate _)
    F hFc hs (by
      rintro _ ⟨⟨i,j⟩,rfl⟩ hn
      rw [hz']
      exact hz i j (fun hh => hn (by rw [hh]; simp [shift₂])))
  have hscaled := hsum.mul_left (area a : ℂ)⁻¹
  have he0 : F 0 = l 0 * r 0 * g 0 * h 0 := by simpa [shift₂] using hz' (0,0)
  rw [he0] at hscaled
  have hcoef : (area a : ℂ)⁻¹ * ((1/2:ℂ) * (l 0 * r 0 * g 0 * h 0)) =
      (((1 / (2 * area a) : ℝ):ℂ) * l 0 * r 0 * g 0 * h 0) := by
    push_cast
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hcoef] at hscaled
  refine hscaled.congr_fun ?_
  intro i'
  let i : X.Site := i'
  change atInt l (f i).1 * atInt r (f i).2 * planarValue u g h (X.pos i-p) =
    (area a : ℂ)⁻¹ * (𝓕 F) (X.pos i + -o)
  rw [← sub_eq_add_neg, ← hvol, hFour, Fin.prod_univ_four]
  change _ = (𝓕 l) ⟪a 0,X.pos i-o⟫_ℝ * (𝓕 r) ⟪a 1,X.pos i-o⟫_ℝ *
    (𝓕 g) ⟪u 0,X.pos i-o⟫_ℝ * (𝓕 h) ⟪u 1,X.pos i-o⟫_ℝ
  rw [(ho i).1,(ho i).2,he i 0,he i 1]
  exact (mul_assoc _ _ _).symm

end Projected
