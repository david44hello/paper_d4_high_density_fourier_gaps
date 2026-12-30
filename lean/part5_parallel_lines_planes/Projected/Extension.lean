-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.GapMin
public import Projected.Definitions

/-!
# Extending the Fourier test region
Version 1.00. Compact tests inside the union of reciprocal balls, vanishing at nonzero centers.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierTransform Filter
open scoped InnerProductSpace SchwartzMap ContDiff Classical

variable {X : Config}

/-- Writing the origin at p changes the test by modulation and leaves its value at zero unchanged. -/
theorem gap_recenter (hg : X.UnitGap) (p : E4) : (X.translate (-p)).UnitGap := by
  intro f hc hs
  let m : E4 → ℂ := fun x => Complex.exp (((2 * Real.pi * ⟪x,p⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hm : ContDiff ℝ ∞ m := by
    unfold m
    have hd : ContDiff ℝ ∞ (fun x : E4 => 2 * Real.pi * ⟪x,p⟫_ℝ) :=
      contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)
    exact ((Complex.ofRealCLM.contDiff.comp hd).mul contDiff_const).cexp
  have hk : HasCompactSupport (m * (f : E4 → ℂ)) := hc.mul_left
  let g : 𝓢(E4,ℂ) := hk.toSchwartzMap (hm.mul (f.smooth ⊤))
  have he (x : E4) : g x = m x * f x := rfl
  have hgs : tsupport g ⊆ tsupport f :=
    closure_minimal (fun x hx => subset_tsupport f (right_ne_zero_of_mul (show m x * f x ≠ 0 from hx)))
      (isClosed_tsupport _)
  have h := hg g hk (hgs.trans hs)
  rw [he, show m 0 = 1 by simp [m], one_mul] at h
  refine h.congr_fun ?_
  intro i
  change (𝓕 f) (X.pos i + -p) = (𝓕 g) (X.pos i)
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [he, m, smul_eq_mul, inner_add_right, inner_neg_right]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem local_gap (hg : X.UnitGap) {v : E4} (ha : IntegralOn X v)
    (f : 𝓢(E4,ℂ)) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Metric.ball v 1)
    (hz : v ≠ 0 → f v = 0) :
    HasSum (fun i => (𝓕 f) (X.pos i)) ((1/2 : ℂ) * f 0) := by
  by_cases hv : v = 0
  · subst v
    exact hg f hc hs
  have h0 : f 0 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have he : dist (0:E4) v < 1 := Metric.mem_ball.mp (hs h)
    rw [dist_zero_left] at he
    exact (gap_minimum hg hv ha).not_gt he
  let g := SchwartzMap.compSubConstCLM ℂ (-v) f
  have hgs : tsupport g ⊆ (fun x => x + v) ⁻¹' tsupport f := by
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage (continuous_id.add continuous_const))
    intro x hx
    change f (x - -v) ≠ 0 at hx
    rw [sub_neg_eq_add] at hx
    exact subset_tsupport f hx
  have hk : HasCompactSupport g := by
    apply IsCompact.of_isClosed_subset (hc.isCompact.image (continuous_id.sub (continuous_const (y := v))))
      (isClosed_tsupport g)
    intro x hx
    exact ⟨x+v, hgs hx, add_sub_cancel_right _ _⟩
  have hs' : tsupport g ⊆ Metric.ball 0 1 := by
    intro x hx
    have h : dist (x+v) v < 1 := Metric.mem_ball.mp (hs (hgs hx))
    simpa [Metric.mem_ball, dist_eq_norm] using h
  have hsum := hg g hk hs'
  have eg : g 0 = 0 := by change f (0 - -v) = 0; simpa using hz hv
  rw [eg, mul_zero] at hsum
  obtain ⟨j⟩ := gap_site hg
  let phase (i : X.Site) := Complex.exp (2 * Real.pi * Complex.I * (⟪v, X.pos i⟫_ℝ : ℂ))
  have eq (i : X.Site) : phase i = phase j := by
    obtain ⟨k, hk'⟩ := ha i j
    rw [inner_sub_right] at hk'
    unfold phase
    rw [sub_eq_iff_eq_add.mp hk', Complex.ofReal_add, Complex.ofReal_intCast,
      mul_add, Complex.exp_add, mul_comm _ (k : ℂ), Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have h := hsum.mul_left (phase j)⁻¹
  rw [mul_zero] at h
  rw [h0, mul_zero]
  refine h.congr_fun ?_
  intro i
  change _ = (phase j)⁻¹ * (𝓕 (SchwartzMap.compSubConstCLM ℂ (-v) f)) (X.pos i)
  rw [fourier_lattice_translate]
  change _ = (phase j)⁻¹ * (phase i * _)
  rw [eq i, inv_mul_cancel_left₀ (show phase j ≠ 0 from Complex.exp_ne_zero _)]

/-- The Fourier gap applies to all compact tests in the union of translated
balls provided every nonzero reciprocal center has test value zero. -/
theorem gap_extension (hg : X.UnitGap) (S : Set E4) (hS : ∀ v ∈ S, IntegralOn X v)
    (f : 𝓢(E4,ℂ)) (hc : HasCompactSupport f)
    (hs : ∀ x ∈ tsupport f, ∃ v ∈ S, dist x v < 1)
    (hz : ∀ v ∈ S, v ≠ 0 → f v = 0) :
    HasSum (fun i => (𝓕 f) (X.pos i)) ((1/2 : ℂ) * f 0) := by
  let I := S × Set.Ioo (0:ℝ) 1
  let U (i : I) := Metric.ball i.1.val i.2.val
  have hcover : tsupport f ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨v, hv, h⟩ := hs x hx
    obtain ⟨r, hr, hr'⟩ := exists_between h
    exact Set.mem_iUnion.mpr ⟨(⟨v,hv⟩, ⟨r,dist_nonneg.trans_lt hr,hr'⟩), Metric.mem_ball.mpr hr⟩
  obtain ⟨s, hsub⟩ := hc.isCompact.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcover
  suffices hfinite : ∀ a : Finset I, ∀ φ : 𝓢(E4,ℂ), HasCompactSupport φ →
      tsupport φ ⊆ (⋃ i ∈ a, U i) → (∀ v ∈ S, v ≠ 0 → φ v = 0) →
      HasSum (fun i => (𝓕 φ) (X.pos i)) ((1/2 : ℂ) * φ 0) from hfinite s f hc hsub hz
  intro a
  induction a using Finset.induction_on with
  | empty =>
    intro φ _ hφ _
    have hzero : φ = 0 := by
      ext x
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      simpa using hφ hx
    simp [hzero]
  | insert i a _ ih =>
    intro φ hk hφ hz'
    obtain ⟨r, hr, hr'⟩ := exists_between i.2.property.2
    let b : ContDiffBump i.1.val := ⟨i.2.val, r, i.2.property.1, hr⟩
    let m : E4 → ℂ := fun x => (b x : ℂ)
    have hm : ContDiff ℝ ∞ m := Complex.ofRealCLM.contDiff.comp b.contDiff
    have hψ : HasCompactSupport (m * (φ : E4 → ℂ)) := hk.mul_left
    let ψ : 𝓢(E4,ℂ) := hψ.toSchwartzMap (hm.mul (φ.smooth ⊤))
    have he (x : E4) : ψ x = (b x : ℂ) * φ x := rfl
    have hsψ : tsupport ψ ⊆ Metric.ball i.1.val 1 := by
      apply Set.Subset.trans _ (Metric.closedBall_subset_ball hr')
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro x hx
      change ψ x ≠ 0 at hx
      rw [Metric.mem_closedBall]
      exact le_of_not_gt fun h => hx (by rw [he, b.zero_of_le_dist h.le, Complex.ofReal_zero, zero_mul])
    have hzψ (v) (hv : v ∈ S) (hn : v ≠ 0) : ψ v = 0 := by
      rw [he, hz' v hv hn, mul_zero]
    have hsη : tsupport (φ - ψ : 𝓢(E4,ℂ)) ⊆ tsupport φ ∩ (U i)ᶜ := by
      refine closure_minimal ?_ ((isClosed_tsupport φ).inter Metric.isOpen_ball.isClosed_compl)
      intro x hx
      change φ x - (b x : ℂ) * φ x ≠ 0 at hx
      constructor
      · apply subset_tsupport
        change φ x ≠ 0
        intro h
        exact hx (by rw [h, mul_zero, sub_self])
      · intro h
        have hb := b.one_of_mem_closedBall (Metric.mem_closedBall.mpr (Metric.mem_ball.mp h).le)
        exact hx (by rw [hb, Complex.ofReal_one, one_mul, sub_self])
    have hrest : tsupport (φ - ψ : 𝓢(E4,ℂ)) ⊆ ⋃ j ∈ a, U j := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (hφ (hsη hx).1)
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ((hsη hx).2 hxj).elim
      exact Set.mem_iUnion₂.mpr ⟨j,hj,hxj⟩
    have hη : HasCompactSupport (φ - ψ : 𝓢(E4,ℂ)) :=
      IsCompact.of_isClosed_subset hk.isCompact (isClosed_tsupport _) (fun _ hx => (hsη hx).1)
    have h1 := ih (φ-ψ) hη hrest (fun v hv hn => by
      change φ v - ψ v = 0; rw [hz' v hv hn, hzψ v hv hn, sub_self])
    have h2 := local_gap hg (hS _ i.1.property) ψ hψ hsψ (hzψ _ i.1.property)
    have h := h1.add h2
    rw [← mul_add, show (φ - ψ : 𝓢(E4,ℂ)) 0 + ψ 0 = φ 0 from sub_add_cancel _ _] at h
    refine h.congr_fun ?_
    intro j
    have heq : 𝓕 φ = 𝓕 (φ - ψ) + 𝓕 ψ := by
      rw [← FourierTransform.fourier_add, sub_add_cancel]
    rw [heq]
    rfl

end Projected
