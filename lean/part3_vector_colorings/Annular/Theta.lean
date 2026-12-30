-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Slice
public import Annular.VerticalLattice

/-!
# Poisson summation for the paired checkerboard cosets

The vertical transform supplies two even horizontal Schwartz tests. Applying
checkerboard Poisson summation to these tests gives the eight-dimensional
identity for iterated sums. Only the outer sums are rearranged.
-/

@[expose] public section
noncomputable section

namespace Annular.VerticalTransform

open D4GaussianOptimality FourierTransform Real
open scoped SchwartzMap

variable {g : Profiles}

/-- Pull the test back by the linear change of variables parametrizing the
reciprocal lattice, so checkerboard summability applies there as well. -/
private lemma summable_reciprocal (f : 𝓢(V, ℂ)) :
    Summable fun x : dualD4 => f x.val := by
  let L : V →ₗ[ℝ] V := (1 / √2 : ℝ) • Q0Mat.toEuclideanLin
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun x hx => ?_
    change (1 / √2 : ℝ) • Q0Mat.toEuclideanLin x = 0 at hx
    have hz := (smul_eq_zero.mp hx).resolve_left (by positivity)
    simpa [hz] using (Q0Mat_norm_sq_q x).symm
  let e := (LinearEquiv.ofInjectiveEndo L hi).toContinuousLinearEquiv
  rw [← Vertical.reciprocal.summable_iff]
  exact Summable.of_norm
    (summable_D4_norm_schwartz (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f))

private lemma hasSum_checkerboard_re (f : 𝓢(V, ℂ)) :
    HasSum (fun x : D4 => (f x.val).re) (∑' x : D4, f x.val).re :=
  Complex.hasSum_re (Summable.of_norm (summable_D4_norm_schwartz f)).hasSum

private lemma hasSum_other_re (f : 𝓢(V, ℂ)) :
    HasSum (fun x : other => (f x.val).re) (∑' x : other, f x.val).re := by
  have hs : Summable fun x : other => f x.val :=
    (summable_reciprocal f).comp_injective
      (Set.inclusion_injective (show other ⊆ dualD4 from Set.sdiff_subset))
  exact Complex.hasSum_re hs.hasSum

section Direct

variable {a b : 𝓢(V, ℂ)}
  (ha : ∀ x : V, a x = ((F g (‖x‖ ^ 2) + 3 * J g (‖x‖ ^ 2) : ℝ) : ℂ))
  (hb : ∀ x : V, b x = ((F g (‖x‖ ^ 2) - J g (‖x‖ ^ 2) : ℝ) : ℂ))
include ha hb

private lemma hasSum_F :
    HasSum (fun x : D4 => F g (‖x.val‖ ^ 2))
      (((∑' x : D4, a x.val).re + 3 * (∑' x : D4, b x.val).re) / 4) := by
  refine (((hasSum_checkerboard_re a).add
    ((hasSum_checkerboard_re b).mul_left 3)).div_const 4).congr_fun fun x => ?_
  rw [ha, hb, Complex.ofReal_re, Complex.ofReal_re]
  ring

private lemma hasSum_J :
    HasSum (fun x : other => J g (‖x.val‖ ^ 2))
      (((∑' x : other, a x.val).re - (∑' x : other, b x.val).re) / 4) := by
  refine (((hasSum_other_re a).sub (hasSum_other_re b)).div_const 4).congr_fun fun x => ?_
  rw [ha, hb, Complex.ofReal_re, Complex.ofReal_re]
  ring

end Direct

private lemma hasSum_vertical {a : 𝓢(V, ℂ)}
    (hfa : ∀ x : V, (𝓕 a) x = 2 * (vertical g x : ℂ)) :
    HasSum (fun x : D4 => vertical g x.val) ((∑' x : D4, (𝓕 a) x.val).re / 2) := by
  refine ((hasSum_checkerboard_re (𝓕 a)).div_const 2).congr_fun fun x => ?_
  simp [hfa, Complex.mul_re]

private lemma hasSum_remaining {b : 𝓢(V, ℂ)}
    (hfb : ∀ x : V, (𝓕 b) x = (2 / 3 : ℂ) * (remaining g x : ℂ)) :
    HasSum (fun x : other => remaining g x.val)
      (3 / 2 * (∑' x : other, (𝓕 b) x.val).re) := by
  refine ((hasSum_other_re (𝓕 b)).mul_left (3 / 2)).congr_fun fun x => ?_
  norm_num [hfb, Complex.mul_re]
  ring

theorem summable_F (ht : VerticalTransform g) :
    Summable fun x : D4 => F g (‖x.val‖ ^ 2) := by
  obtain ⟨_, _, ha, hb, -, -⟩ := ht
  exact (hasSum_F ha hb).summable

theorem summable_J (ht : VerticalTransform g) :
    Summable fun x : other => J g (‖x.val‖ ^ 2) := by
  obtain ⟨_, _, ha, hb, -, -⟩ := ht
  exact (hasSum_J ha hb).summable

theorem summable_vertical (ht : VerticalTransform g) :
    Summable fun x : D4 => vertical g x.val := by
  obtain ⟨_, _, -, -, hfa, -⟩ := ht
  exact (hasSum_vertical hfa).summable

theorem summable_remaining (ht : VerticalTransform g) :
    Summable fun x : other => remaining g x.val := by
  obtain ⟨_, _, -, -, -, hfb⟩ := ht
  exact (hasSum_remaining hfb).summable

private lemma split_re (f : 𝓢(V, ℂ)) :
    ((1 / 2 : ℂ) * ∑' x : dualD4, f x.val).re =
      ((∑' x : D4, f x.val).re + (∑' x : other, f x.val).re) / 2 := by
  rw [Vertical.split_sum f (summable_reciprocal f), one_div, ← div_eq_inv_mul,
    Complex.div_ofNat_re, Complex.add_re]

/-- Poisson summation for the iterated coset sums. The full reciprocal sum
of the first test accounts for the checkerboard term on the dual side.
For the second test we subtract its checkerboard transform from its full
reciprocal transform, leaving the three other cosets. -/
theorem theta (ht : VerticalTransform g) :
    (∑' x : D4, F g (‖x.val‖ ^ 2)) + (∑' x : other, J g (‖x.val‖ ^ 2)) =
      (∑' x : D4, vertical g x.val) + (∑' x : other, remaining g x.val) / 3 := by
  obtain ⟨a, b, ha, hb, hfa, hfb⟩ := ht
  rw [(hasSum_F ha hb).tsum_eq, (hasSum_J ha hb).tsum_eq,
    (hasSum_vertical hfa).tsum_eq, (hasSum_remaining hfb).tsum_eq]
  have pa := Vertical.poisson_even a (fun x => by rw [ha, ha, norm_neg])
  have pb := Vertical.poisson_even b (fun x => by rw [hb, hb, norm_neg])
  have ra := (congrArg Complex.re pa).trans (split_re a)
  have rb := (congrArg Complex.re pb).trans (split_re b)
  have sb := (congrArg Complex.re (Vertical.poisson b)).trans (split_re (𝓕 b))
  linear_combination -ra / 2 + rb / 2 + sb

end Annular.VerticalTransform
