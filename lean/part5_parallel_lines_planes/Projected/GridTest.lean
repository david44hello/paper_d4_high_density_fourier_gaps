-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.FiberRows
public import Projected.Narrow
public import FourierGaps.LineWindow
public import FourierGaps.LineReflection
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Testing a planar fiber supported on a translated grid of rows
Version 1.00. Part IV, §8. A frequency shift bounds the grid spacing.
Cardinal tests then isolate each row with its original occurrence labels.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line FourierTransform MeasureTheory
open scoped InnerProductSpace Classical

set_option autoImplicit false

variable {X : Config} {S : Set X.Site} {a u : Pair} {q M k τ : ℝ} {f : S → ℤ}

-- Centering on the grid removes the translation from every vertical sample.
private theorem grid_sum (hg : DiskGap X S a q M) (hu : Axes a u)
    (hf : ∀ i, ⟪u 1, X.pos i.val⟫_ℝ = τ + (f i : ℝ) / k)
    {g h : Test} (hc : HasCompactSupport g) (hd : HasCompactSupport h)
    (hD : InDisk g h M) :
    HasSum (fun i : S => (𝓕 g) ⟪u 0, X.pos i.val⟫_ℝ * (𝓕 h) ((f i : ℝ) / k))
      ((q : ℂ) * g 0 * h 0) := by
  refine (hg u hu (τ • u 1) g h hc hd hD).congr_fun fun i => ?_
  simp [planarValue, inner_sub_right, real_inner_smul_right,
    orthonormal_iff_ite.mp hu.1, hu.1.norm_eq_one, hf i]

private theorem grid_shift_sample (hk : 0 < k) (g : Test) (n : ℤ) :
    (𝓕 (SchwartzMap.compSubConstCLM ℂ k g)) ((n : ℝ) / k) = (𝓕 g) ((n : ℝ) / k) := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ ℝ) (g : ℝ → ℂ) (-k)) ((n : ℝ) / k)
  have he : Real.fourierChar (innerₗ ℝ (-k) ((n : ℝ) / k)) = 1 := by
    rw [innerₗ_apply_apply, Real.inner_apply, neg_mul, mul_div_cancel₀ _ hk.ne',
      ← Int.cast_neg, Real.fourierChar_apply', Circle.exp_two_pi_mul_int]
  rw [he, one_smul] at h
  exact h

/-- Shifting the second bump by k preserves all summands. If k² < M this
would move the mass at zero off the origin while staying inside the disk. -/
theorem DiskGap.grid_min (hg : DiskGap X S a q M) (hu : Axes a u)
    (hq : 0 < q) (hM : 0 < M) (hk : 0 < k)
    (hf : ∀ i, ⟪u 1, X.pos i.val⟫_ℝ = τ + (f i : ℝ) / k) : M ≤ k ^ 2 := by
  by_contra! hlt
  have hr := lt_min hk (half_pos (sub_pos.mpr (Real.lt_sqrt_of_sq_lt hlt)))
  obtain ⟨W, _, hc⟩ := window_exists (half_pos hr) (half_lt_self hr)
  obtain ⟨hck, hcr⟩ := lt_min_iff.mp hc
  have hw := W.pos.trans W.lt
  have hb : W.c ^ 2 + (k + W.c) ^ 2 < M := by
    have ht : k + 2 * W.c < Real.sqrt M := by linarith only [hcr]
    have hs := (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg M)).mpr ht
    rw [Real.sq_sqrt hM.le] at hs
    linarith only [hs, mul_pos hk hw, sq_nonneg W.c]
  obtain ⟨g, hgC, hgs, hg0, _⟩ := W.test 0
  let h : Test := SchwartzMap.compSubConstCLM ℂ k g
  have hhs : tsupport h ⊆ Set.Icc (k - W.c) (k + W.c) := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    obtain ⟨hl, hr'⟩ := hgs (subset_tsupport g (show g (x - k) ≠ 0 from hx))
    exact ⟨by linarith only [hl], by linarith only [hr']⟩
  have hhC : HasCompactSupport h :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport h) hhs
  have hh0 : h 0 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun ht => (sub_pos.mpr hck).not_ge (hhs ht).1
  have hdisk (φ : Test) (hs : tsupport φ ⊆ Set.Icc (-(k + W.c)) (k + W.c)) :
      InDisk g φ M := by
    intro s hs' t ht
    exact (add_le_add (sq_le_sq' (hgs hs').1 (hgs hs').2)
      (sq_le_sq' (hs ht).1 (hs ht).2)).trans_lt hb
  have hsum := grid_sum hg hu hf hgC hgC (hdisk g
    (hgs.trans (Set.Icc_subset_Icc (by linarith only [hk]) (by linarith only [hk]))))
  have hshift := grid_sum hg hu hf hgC hhC (hdisk h
    (hhs.trans (Set.Icc_subset_Icc (by linarith only [hk]) le_rfl)))
  rw [hg0, mul_one, mul_one] at hsum
  rw [hh0, mul_zero] at hshift
  apply Complex.ofReal_ne_zero.mpr hq.ne'
  exact HasSum.unique hsum (hshift.congr_fun fun i => by simp only [h, grid_shift_sample hk])

/-- In one row, both transverse coordinates and the second horizontal
coordinate are fixed. Two open unit balls cover a closed unit window. -/
theorem Flat.grid_row_tb (hflat : Flat X S a) (ha : LinearIndependent ℝ a)
    (hu : Axes a u) (ht : X.TranslationBounded)
    (hf : ∀ i, ⟪u 1, X.pos i.val⟫_ℝ = τ + (f i : ℝ) / k) (j : ℤ) :
    LineTB (fun i : {i : S // f i = j} => ⟪u 0, X.pos i.val.val⟫_ℝ) := by
  rcases isEmpty_or_nonempty {i : S // f i = j} with hempty | hrow
  · exact ⟨0, fun _ => ⟨∅, le_rfl, fun i => isEmptyElim i⟩⟩
  obtain ⟨o⟩ := hrow
  obtain ⟨N, hN⟩ := ht
  let x (i : {i : S // f i = j}) := ⟪u 0, X.pos i.val.val⟫_ℝ
  have hdiff (i : {i : S // f i = j}) :
      X.pos i.val.val - X.pos o.val.val = (x i - x o) • u 0 := by
    have he := hu.eq_sum_hcoords ha (hflat i.val o.val)
    simpa only [Fin.sum_univ_two, hcoords, inner_sub_right, hf, i.property, o.property,
      sub_self, zero_smul, add_zero, x] using he
  let center (t : ℝ) := X.pos o.val.val + (t - x o) • u 0
  let W (t : ℝ) : Finset X.Site := (X.translate (-center t)).window 1
  have hmem (i : {i : S // f i = j}) (t : ℝ) (hi : |x i - t| < 1) :
      i.val.val ∈ W t := by
    apply (Config.mem_window (X := X.translate (-center t))).mpr
    change ‖X.pos i.val.val + -center t‖ < 1
    dsimp only [center]
    rw [← sub_eq_add_neg, ← sub_sub, hdiff, ← sub_smul, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_eq_abs, hu.1.norm_eq_one, mul_one]
    exact hi
  refine ⟨N + N, fun y => ?_⟩
  let s := W (y - 1 / 2) ∪ W (y + 1 / 2)
  refine ⟨(s.subtype (· ∈ S)).subtype (fun i => f i = j), ?_, ?_⟩
  · rw [Finset.card_subtype]
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (hN _) (hN _)))
  · intro i hi
    change |x i - y| ≤ 1 at hi
    obtain ⟨hl, hr⟩ := abs_le.mp hi
    apply Finset.mem_subtype.mpr
    apply Finset.mem_subtype.mpr
    apply Finset.mem_union.mpr
    rcases le_total (x i) y with h | h
    · exact Or.inl (hmem i _ (abs_lt.mpr ⟨by linarith, by linarith⟩))
    · exact Or.inr (hmem i _ (abs_lt.mpr ⟨by linarith, by linarith⟩))

-- Compactness leaves room to enlarge the vertical half-width k/2 uniformly
-- over the support of the horizontal test.
private theorem grid_width (hk' : k ^ 2 < 4 * M) {g : Test} (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Set.Ioo (-Real.sqrt (M - k ^ 2 / 4)) (Real.sqrt (M - k ^ 2 / 4))) :
    ∃ r : ℝ, 1 / 2 < r ∧ ∀ h : Test, tsupport h ⊆ Set.Ioo (-k * r) (k * r) →
      InDisk g h M := by
  let D := {z : ℝ × ℝ | z.2 ^ 2 + (k * z.1) ^ 2 < M}
  have ho : IsOpen D := isOpen_lt (by fun_prop) continuous_const
  have hsub : ({1 / 2} : Set ℝ) ×ˢ tsupport g ⊆ D := by
    rintro ⟨r, s⟩ ⟨hr, hsg⟩
    change r = 1 / 2 at hr
    subst r
    have hsq := sq_lt_sq' (hs hsg).1 (hs hsg).2
    rw [Real.sq_sqrt (by linarith only [hk'] : 0 ≤ M - k ^ 2 / 4)] at hsq
    change s ^ 2 + (k * (1 / 2)) ^ 2 < M
    linarith only [hsq]
  obtain ⟨U, V, hU, _, hhalf, hV, hUV⟩ := generalized_tube_lemma
    isCompact_singleton hc.isCompact ho hsub
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hU.mem_nhds (hhalf (Set.mem_singleton _)))
  obtain ⟨r, hr, hr'⟩ := exists_between hb
  have hrU : r ∈ U := hab ⟨ha.trans hr, hr'⟩
  refine ⟨r, hr, ?_⟩
  intro h hh s hsg t hth
  have hbound : s ^ 2 + (k * r) ^ 2 < M := @hUV (r, s) ⟨hrU, hV hsg⟩
  rw [neg_mul] at hh
  exact (add_le_add le_rfl (sq_le_sq' (hh hth).1.le (hh hth).2.le)).trans_lt hbound

/-- The vertical cardinal test contributes k on row j and zero elsewhere. -/
theorem DiskGap.grid_row_gap (hg : DiskGap X S a q M) (hu : Axes a u)
    (hk : 0 < k) (hk' : k ^ 2 < 4 * M)
    (hf : ∀ i, ⟪u 1, X.pos i.val⟫_ℝ = τ + (f i : ℝ) / k) (j : ℤ) :
    heightGap (fun i : {i : S // f i = j} => ⟪u 0, X.pos i.val.val⟫_ℝ)
      (fun _ => 1) (q / k) (Real.sqrt (M - k ^ 2 / 4)) := by
  intro g hc hs
  obtain ⟨r, hr, hD⟩ := grid_width hk' hc hs
  obtain ⟨h, hd, hh, h0, hF⟩ := scaled_narrow_cardinal j hr hk
  have hsum := grid_sum hg hu hf hc hd (hD h hh)
  rw [h0, mul_one] at hsum
  have hmass : ((q / k : ℝ) : ℂ) * g 0 = (q : ℂ) * g 0 * (k : ℂ)⁻¹ := by
    rw [Complex.ofReal_div, div_eq_mul_inv, mul_right_comm]
  rw [hmass]
  refine (hasSum_subtype_iff_indicator (s := {i : S | f i = j})
    (f := fun i : S => (1 : ℂ) * (𝓕 g) ⟪u 0, X.pos i.val⟫_ℝ)).mpr ?_
  refine (hsum.mul_right (k : ℂ)⁻¹).congr_fun fun i => ?_
  by_cases hi : f i = j <;> simp [Set.indicator, hF, hi, hk.ne']

/-- Part IV, §8, type 3. A translated grid supporting a flat fiber has
reciprocal spacing at least √M, and every labelled row inherits a line gap. -/
theorem grid_test (ha : LinearIndependent ℝ a) (hu : Axes a u) (hflat : Flat X S a)
    (ht : X.TranslationBounded) (hg : DiskGap X S a q M) (hq : 0 < q) (hM : 0 < M)
    (hk : 0 < k) (hk' : k ^ 2 < 4 * M) (τ : ℝ) (f : S → ℤ)
    (hf : ∀ i, ⟪u 1, X.pos i.val⟫_ℝ = τ + (f i : ℝ) / k) :
    M ≤ k ^ 2 ∧ ∀ j : ℤ,
      LineTB (fun i : {i : S // f i = j} => ⟪u 0, X.pos i.val.val⟫_ℝ) ∧
      heightGap (fun i : {i : S // f i = j} => ⟪u 0, X.pos i.val.val⟫_ℝ)
        (fun _ => 1) (q / k) (Real.sqrt (M - k ^ 2 / 4)) :=
  ⟨hg.grid_min hu hq hM hk hf, fun j =>
    ⟨hflat.grid_row_tb ha hu ht hf j, hg.grid_row_gap hu hk hk' hf j⟩⟩

end Projected
