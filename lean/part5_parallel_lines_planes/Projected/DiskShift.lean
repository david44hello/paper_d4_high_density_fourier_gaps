-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.FiberRows

/-!
# Translating the disk gap to a saturated frequency
Version 1.00. The test axes can differ from the axes of the row grid.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierTransform MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

variable {X : Config} {S : Set X.Site} {a u : Pair} {q M : ℝ} {w : E4}

private def diskTranslate (f : Test) (r : ℝ) : Test :=
  SchwartzMap.compSubConstCLM ℂ (-r) f

private theorem diskTranslate_apply (f : Test) (r x : ℝ) :
    diskTranslate f r x = f (x + r) := by
  rw [diskTranslate, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]

private theorem diskTranslate_support {f : Test} (hc : HasCompactSupport f) (r : ℝ) :
    HasCompactSupport (diskTranslate f r) ∧
      ∀ x ∈ tsupport (diskTranslate f r), x + r ∈ tsupport f := by
  have hs : tsupport (diskTranslate f r) ⊆ (fun x => x + r) ⁻¹' tsupport f := by
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage (continuous_id.add continuous_const))
    intro x hx
    change diskTranslate f r x ≠ 0 at hx
    rw [diskTranslate_apply] at hx
    exact subset_tsupport f hx
  refine ⟨?_, fun _ hx => hs hx⟩
  apply (hc.isCompact.image (continuous_id.sub (continuous_const (y := r)))).of_isClosed_subset
    (isClosed_tsupport _)
  exact fun x hx => ⟨x + r, hs hx, add_sub_cancel_right _ _⟩

private theorem diskTranslate_fourier (f : Test) (r y : ℝ) :
    (𝓕 (diskTranslate f r)) y = (Real.fourierChar (r * y) : ℂ) * (𝓕 f) y := by
  have he : (diskTranslate f r : ℝ → ℂ) = f ∘ fun x => x + r :=
    funext (diskTranslate_apply f r)
  rw [SchwartzMap.fourier_coe, he]
  have ht := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ ℝ) (f : ℝ → ℂ) r) y
  rw [innerₗ_apply_apply, Real.inner_apply, Circle.smul_def, smul_eq_mul] at ht
  exact ht

-- Translation of both tests supplies the positive phase at x - p.
private theorem diskTranslate_planarValue (ha : LinearIndependent ℝ a) (hu : Axes a u)
    (hw : horizontal a w) (g h : Test) (x : E4) :
    planarValue u (diskTranslate g (hcoords u w 0)) (diskTranslate h (hcoords u w 1)) x =
      phase4 w x * planarValue u g h x := by
  have hp : (Real.fourierChar (hcoords u w 0 * hcoords u x 0) : ℂ) *
      (Real.fourierChar (hcoords u w 1 * hcoords u x 1) : ℂ) = phase4 w x := by
    rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add,
      phase4, hu.inner_eq_sum_hcoords ha hw, Fin.sum_univ_two]
    congr 1
    push_cast
    ring
  rw [planarValue, diskTranslate_fourier, diskTranslate_fourier, mul_mul_mul_comm,
    ← hp, planarValue]
  rfl

/-- A horizontal frequency with constant site phase translates the disk identity.
The origin p is arbitrary, since only w must lie in the horizontal plane. -/
theorem DiskGap.shift (hg : DiskGap X S a q M) (ha : LinearIndependent ℝ a)
    (_hflat : Flat X S a) (hu : Axes a u) (hw : horizontal a w) {c : ℂ}
    (hphase : ∀ i : S, phase4 (-w) (X.pos i.val) = c) (p : E4) {g h : Test}
    (hgc : HasCompactSupport g) (hhc : HasCompactSupport h)
    (hd : ∀ s ∈ tsupport g, ∀ t ∈ tsupport h,
      (s - hcoords u w 0)^2 + (t - hcoords u w 1)^2 < M) :
    HasSum (fun i : S => planarValue u g h (X.pos i.val - p))
      ((q : ℂ) * g (hcoords u w 0) * h (hcoords u w 1) * c * phase4 w p) := by
  obtain ⟨hgc', hgs⟩ := diskTranslate_support hgc (hcoords u w 0)
  obtain ⟨hhc', hhs⟩ := diskTranslate_support hhc (hcoords u w 1)
  have hs := hg u hu p _ _ hgc' hhc' (by
    intro s hs t ht
    simpa only [add_sub_cancel_right] using hd _ (hgs s hs) _ (hhs t ht))
  simp only [diskTranslate_apply, zero_add] at hs
  refine ((hs.mul_right c).mul_right (phase4 w p)).congr_fun fun i => ?_
  have he : phase4 w (X.pos i.val - p) * c * phase4 w p = 1 := by
    rw [← hphase i, phase4, phase4, phase4, ← Complex.exp_add, ← Complex.exp_add,
      inner_sub_right, inner_neg_left]
    push_cast
    ring_nf
    exact Complex.exp_zero
  rw [diskTranslate_planarValue ha hu hw, mul_right_comm _ _ c,
    mul_right_comm _ _ (phase4 w p), he, one_mul]

/-- Every integer harmonic of a row normal is horizontal. -/
theorem FiberRows.horizontal_zsmul_normal (G : FiberRows X S a q M) (n : ℤ) :
    horizontal a (n • G.normal) := by
  intro j
  rw [← Int.cast_smul_eq_zsmul ℝ, FiberRows.normal, real_inner_smul_right,
    real_inner_smul_right, G.axes.2 1 j, mul_zero, mul_zero]

/-- At an integer harmonic of the normal only the common row offset contributes. -/
theorem FiberRows.phase4_neg_zsmul_normal (G : FiberRows X S a q M) (n : ℤ) (i : S) :
    phase4 (-(n • G.normal)) (X.pos i.val) = verticalPhase ((n : ℝ) * G.k) G.τ := by
  obtain ⟨⟨l, j⟩, rfl⟩ := G.e.surjective i
  have he : ⟪n • G.normal, X.pos (G.e (l, j)).val⟫_ℝ =
      (n : ℝ) * G.k * G.τ + ((n * j : ℤ) : ℝ) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, FiberRows.normal, real_inner_smul_left,
      real_inner_smul_left, G.second, mul_add, mul_div_cancel₀ _ G.kpos.ne', Int.cast_mul]
    ring
  rw [phase4, inner_neg_left, he, Complex.ofReal_neg, Complex.ofReal_add,
    Complex.ofReal_intCast, neg_add_rev, mul_add, Complex.exp_add]
  rw [← Int.cast_neg, mul_comm _ ((-(n * j) : ℤ) : ℂ),
    Complex.exp_int_mul_two_pi_mul_I, one_mul, verticalPhase]
  congr 1
  push_cast
  ring

end Projected
