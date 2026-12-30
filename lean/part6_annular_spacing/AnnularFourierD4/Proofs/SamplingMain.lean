-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
public import AnnularFourierD4.Proofs.Basic
public import AnnularFourierD4.Proofs.Sampling
public import AnnularFourierD4.Proofs.SamplingCore
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Section 2 Main Theorem: The Sampling Lemma
Version 1.00. Proves `finite_ball_delta_expansion`, `coeff_properties`, and `sampling_lemma`:
a translation-bounded counting measure in `ℝⁿ` with open gap `q δ₀` on `B_r(0)`, finite Fourier
support in `B_D(0)`, and an open set `Ω ⊆ B_{D/2}(0)` of volume `> q` with at most one partner per
point has a nonzero saturated frequency in `B_D(0)`.
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4.Sampling

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-- Conjugate-reflected Schwartz function `f*(ξ) = star (f (-ξ))`. -/
def conjReflSchwartz {n : ℕ} (f : 𝓢(E n, ℂ)) : 𝓢(E n, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
    (f.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ (M := E n)))

theorem conjReflSchwartz_apply {n : ℕ} (f : 𝓢(E n, ℂ)) (ξ : E n) :
    conjReflSchwartz f ξ = star (f (-ξ)) := rfl

theorem fourier_conjReflSchwartz {n : ℕ} (f : 𝓢(E n, ℂ)) (x : E n) :
    (𝓕 (conjReflSchwartz f)) x = star ((𝓕 f) x) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq',
    Complex.star_def, ← integral_conj]
  conv_lhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [conjReflSchwartz_apply, smul_eq_mul, inner_neg_left, map_mul,
    Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  simp only [mul_neg, neg_mul, Complex.ofReal_neg, neg_neg]

/-- **Finite-support delta expansion on `B_D(0)` (`Section 2`):**
If `X` is translation-bounded and `F = X.fourierSupport ∩ B_D(0)` is finite, then there exist
coefficients `c : E n → ℂ` (supported on `F`) such that for every compactly supported Schwartz
test `f` with `tsupport f ⊆ B_D(0)`,
`∑' i, (𝓕 f)(X.pos i) = ∑ v ∈ F, c v * f v`.
Moreover `c (-v) = star (c v)`, and if `X.FourierGap q r` (`q, r > 0`) then `0 ∈ F`, `c 0 = q`,
`‖c v‖ ≤ q`, and `‖c v‖ = q → X.Saturated v`. -/
theorem finite_ball_delta_expansion {n : ℕ} {X : ConfigD n} {q r D : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hD : 0 < D)
    (hTB : X.TranslationBounded) (hGap : X.FourierGap q r)
    (F : Finset (E n)) (hF : (F : Set (E n)) = X.fourierSupport ∩ Metric.ball (0 : E n) D) :
    ∃ (c : E n → ℂ) (f₀ : 𝓢(E n, ℂ)),
      (∀ v ∉ F, c v = 0) ∧
      (0 : E n) ∈ F ∧ c 0 = (q : ℂ) ∧
      (∀ v ∈ F, -v ∈ F ∧ c (-v) = star (c v)) ∧
      (∀ f : 𝓢(E n, ℂ), HasCompactSupport (f : E n → ℂ) →
        tsupport (f : E n → ℂ) ⊆ Metric.ball (0 : E n) D →
        ∑' i : X.Site, (𝓕 f) (X.pos i) = ∑ v ∈ F, c v * f v) ∧
      (∀ x : E n, ((𝓕 f₀) x).im = 0 ∧ 0 ≤ ((𝓕 f₀) x).re) ∧
      (∑' i : X.Site, ((𝓕 f₀) (X.pos i)).re = q) ∧
      (∀ v ∈ F, ∑' i : X.Site,
        ((((𝓕 f₀) (X.pos i)).re : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪v, X.pos i⟫_ℝ : ℂ)) = c v) ∧
      (∀ v ∈ F, ‖c v‖ ≤ q) ∧
      (∀ v ∈ F, ‖c v‖ = q → X.Saturated v) := by
  -- Step 1: 0 ∈ F since q > 0 and X.FourierGap q r
  have h0F : (0 : E n) ∈ F := by
    rw [← Finset.mem_coe, hF]
    refine ⟨?_, Metric.mem_ball_self hD⟩
    intro U hU h0U
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
    let δ₀ := min ρ r
    have hδ₀ : 0 < δ₀ := lt_min hρ hr
    let g := bumpAt (0 : E n) (r₁ := δ₀ / 3) (r₂ := δ₀ / 2) (by linarith) (by linarith)
    refine ⟨g, bumpAt_hasCompactSupport 0 _ _,
      (bumpAt_tsupport_subset 0 _ _).trans ((Metric.ball_subset_ball (by linarith [min_le_left ρ r])).trans hball),
      ?_⟩
    have hg_r : tsupport (g : E n → ℂ) ⊆ Metric.ball (0 : E n) r :=
      (bumpAt_tsupport_subset 0 _ _).trans (Metric.ball_subset_ball (by linarith [min_le_right ρ r]))
    have hsum := hGap g (bumpAt_hasCompactSupport 0 _ _) hg_r
    rw [hsum.tsum_eq, bumpAt_eq_one 0 _ _ (by simp; linarith), mul_one]
    exact Complex.ofReal_ne_zero.mpr hq.ne'
  -- Step 2: Uniform isolation radius δ > 0 separating all distinct points of F inside ball 0 D
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ < r ∧
      (∀ v ∈ F, Metric.ball v δ ⊆ Metric.ball (0 : E n) D) ∧
      (∀ v ∈ F, ∀ w ∈ F, v ≠ w → 2 * δ ≤ dist v w) := by
    -- Minimum of r/2, (D - ‖v‖)/2 for v ∈ F, and dist v w / 3 for v ≠ w in F
    let S₁ : Finset ℝ := F.image (fun v => (D - ‖v‖) / 2)
    let S₂ : Finset ℝ := (F.offDiag).image (fun vw => dist vw.1 vw.2 / 3)
    let S : Finset ℝ := insert (r / 2) (S₁ ∪ S₂)
    have hSne : S.Nonempty := ⟨r / 2, Finset.mem_insert_self _ _⟩
    let δ : ℝ := S.min' hSne
    have hδ_le : ∀ a ∈ S, δ ≤ a := fun a ha => Finset.min'_le S a ha
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_min'_iff]
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · linarith
      · rcases Finset.mem_union.mp ha' with ha1 | ha2
        · rcases Finset.mem_image.mp ha1 with ⟨v, hvF, rfl⟩
          have hv_mem : v ∈ X.fourierSupport ∩ Metric.ball (0 : E n) D := by
            rwa [← hF, Finset.mem_coe]
          have hvD : ‖v‖ < D := by simpa [Metric.mem_ball, dist_zero_right] using hv_mem.2
          linarith
        · rcases Finset.mem_image.mp ha2 with ⟨vw, hvw, rfl⟩
          have hne : vw.1 ≠ vw.2 := (Finset.mem_offDiag.mp hvw).2.2
          have := dist_pos.mpr hne
          linarith
    refine ⟨δ, hδ_pos, ?_, ?_, ?_⟩
    · have : δ ≤ r / 2 := hδ_le _ (Finset.mem_insert_self _ _)
      linarith
    · intro v hvF ξ hξ
      have hle : δ ≤ (D - ‖v‖) / 2 :=
        hδ_le _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨v, hvF, rfl⟩)))
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hξ
      have htri : ‖ξ‖ ≤ ‖ξ - v‖ + ‖v‖ := by simpa [sub_add_cancel] using norm_add_le (ξ - v) v
      linarith
    · intro v hvF w hwF hvw
      have hle : δ ≤ dist v w / 3 :=
        hδ_le _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(v, w), Finset.mem_offDiag.mpr ⟨hvF, hwF, hvw⟩, rfl⟩)))
      linarith
  obtain ⟨δ, hδ_pos, hδ_r, hδ_ball, hδ_sep⟩ := hex_δ
  -- Step 3: Apply isolated_freq_delta at every v ∈ F!
  have hiso : ∀ v ∈ F, ∀ ξ ∈ Metric.ball v δ, ξ ≠ v → ξ ∉ X.fourierSupport := by
    intro v hvF ξ hξ hne hsupp
    have hξF : ξ ∈ F := by
      rw [← Finset.mem_coe, hF]
      exact ⟨hsupp, hδ_ball v hvF hξ⟩
    have hsep := hδ_sep v hvF ξ hξF hne.symm
    rw [Metric.mem_ball, dist_comm] at hξ
    linarith
  have hdelta_all : ∀ v ∈ F, ∃ c_v : ℂ, ∀ f : 𝓢(E n, ℂ), HasCompactSupport (f : E n → ℂ) →
      tsupport (f : E n → ℂ) ⊆ Metric.ball v δ → ∑' i : X.Site, (𝓕 f) (X.pos i) = c_v * f v :=
    fun v hvF => isolated_freq_delta hTB hδ_pos (hiso v hvF)
  let c : E n → ℂ := fun v => if hv : v ∈ F then (hdelta_all v hv).choose else 0
  have hc_spec : ∀ v ∈ F, ∀ f : 𝓢(E n, ℂ), HasCompactSupport (f : E n → ℂ) →
      tsupport (f : E n → ℂ) ⊆ Metric.ball v δ → ∑' i : X.Site, (𝓕 f) (X.pos i) = c v * f v := by
    intro v hvF f hfc hfs
    simp only [c, dif_pos hvF]
    exact (hdelta_all v hvF).choose_spec f hfc hfs
  -- Global expansion on ball 0 D:
  have hexp : ∀ f : 𝓢(E n, ℂ), HasCompactSupport (f : E n → ℂ) →
      tsupport (f : E n → ℂ) ⊆ Metric.ball (0 : E n) D →
      ∑' i : X.Site, (𝓕 f) (X.pos i) = ∑ v ∈ F, c v * f v := by
    intro f hfc hfs
    let η : E n → 𝓢(E n, ℂ) := fun v => bumpAt v (r₁ := δ / 4) (r₂ := δ / 2) (by linarith) (by linarith)
    let rem : 𝓢(E n, ℂ) := f - ∑ v ∈ F, mulSchwartz (η v) f
    have hrem_zero : ∑' i : X.Site, (𝓕 rem) (X.pos i) = 0 := by
      apply tsum_fourier_eq_zero_of_disjoint_support hTB
      · refine hfc.sub ?_
        have hfin := HasCompactSupport.finset_sum fun v (_ : v ∈ F) =>
          IsCompact.of_isClosed_subset hfc (isClosed_tsupport _) (tsupport_mulSchwartz_subset_right (η v) f)
        convert hfin using 1
        ext ξ; simp
      · rw [Set.disjoint_left]
        intro ξ hξ hξS
        have hξ_ball : ξ ∈ Metric.ball (0 : E n) D := by
          have hsub1 : tsupport (rem : E n → ℂ) ⊆ tsupport (f : E n → ℂ) ∪
              tsupport ((∑ v ∈ F, mulSchwartz (η v) f : 𝓢(E n, ℂ)) : E n → ℂ) := tsupport_sub _ _
          rcases hsub1 hξ with ha | hb
          · exact hfs ha
          · have hsub2 : tsupport ((∑ v ∈ F, mulSchwartz (η v) f : 𝓢(E n, ℂ)) : E n → ℂ) ⊆
                tsupport (f : E n → ℂ) := by
              refine closure_minimal (fun ζ hζ => ?_) (isClosed_tsupport _)
              simp only [Function.mem_support, ne_eq, SchwartzMap.sum_apply] at hζ
              by_contra hfζ
              apply hζ
              apply Finset.sum_eq_zero
              intro v _
              rw [mulSchwartz_apply, image_eq_zero_of_notMem_tsupport hfζ, mul_zero]
            exact hfs (hsub2 hb)
        have hξF : ξ ∈ F := by rw [← Finset.mem_coe, hF]; exact ⟨hξS, hξ_ball⟩
        -- On ball ξ (δ / 4), η ξ = 1 and η w = 0 for all w ∈ F \ {ξ}, so rem = 0!
        have hnbhd : Metric.ball ξ (δ / 4) ⊆ (Function.support (rem : E n → ℂ))ᶜ := by
          intro ζ hζ
          simp only [Set.mem_compl_iff, Function.mem_support, not_not]
          change f ζ - (∑ v ∈ F, mulSchwartz (η v) f) ζ = 0
          rw [SchwartzMap.sum_apply]
          have hsum_eq : ∑ v ∈ F, mulSchwartz (η v) f ζ = f ζ := by
            rw [Finset.sum_eq_single ξ]
            · rw [mulSchwartz_apply, bumpAt_eq_one ξ _ _ (le_of_lt (by simpa [Metric.mem_ball] using hζ)), one_mul]
            · intro w hwF hwne
              rw [mulSchwartz_apply]
              have hnot : ζ ∉ tsupport (η w : E n → ℂ) := by
                intro hm
                have hballw := bumpAt_tsupport_subset w (by linarith : 0 < δ / 4) (by linarith : δ / 4 < δ / 2) hm
                rw [Metric.mem_ball] at hζ hballw
                have hsep := hδ_sep ξ hξF w hwF hwne.symm
                linarith [dist_triangle_left ξ w ζ]
              rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
            · intro hno; exact absurd hξF hno
          rw [hsum_eq, sub_self]
        have hnot : ξ ∉ tsupport (rem : E n → ℂ) := by
          rw [tsupport, _root_.mem_closure_iff]; push Not
          exact ⟨Metric.ball ξ (δ / 4), Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
            Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr fun ζ hζ hs => hnbhd hζ hs)⟩
        exact hnot hξ
    -- Linearity of 𝓕 and ∑' over finite sum F:
    have hrem_lin : ∑' i : X.Site, (𝓕 rem) (X.pos i) =
        (∑' i : X.Site, (𝓕 f) (X.pos i)) - ∑ v ∈ F, ∑' i : X.Site, (𝓕 (mulSchwartz (η v) f)) (X.pos i) := by
      have hf_eq : ∀ i : X.Site, (𝓕 rem) (X.pos i) =
          (𝓕 f) (X.pos i) - ∑ v ∈ F, (𝓕 (mulSchwartz (η v) f)) (X.pos i) := by
        intro i
        dsimp only [rem]
        rw [sub_eq_add_neg, FourierAdd.fourier_add,
          show (-(∑ v ∈ F, mulSchwartz (η v) f) : 𝓢(E n, ℂ)) =
            (-1 : ℂ) • (∑ v ∈ F, mulSchwartz (η v) f) by ext ζ; simp,
          FourierSMul.fourier_smul]
        have hfourier_sum : 𝓕 (∑ v ∈ F, mulSchwartz (η v) f) = ∑ v ∈ F, 𝓕 (mulSchwartz (η v) f) :=
          map_sum (SchwartzMap.fourierTransformCLM ℂ) _ F
        rw [hfourier_sum]
        simp [sub_eq_add_neg]
      simp_rw [hf_eq]
      have hsum_s : Summable (fun i : X.Site => ∑ v ∈ F, (𝓕 (mulSchwartz (η v) f)) (X.pos i)) :=
        summable_sum fun v _ => hTB.summable_schwartz (𝓕 (mulSchwartz (η v) f))
      rw [(hTB.summable_schwartz (𝓕 f)).tsum_sub hsum_s,
        Summable.tsum_finsetSum fun v _ => hTB.summable_schwartz (𝓕 (mulSchwartz (η v) f))]
    rw [hrem_lin] at hrem_zero
    have hmain := sub_eq_zero.mp hrem_zero
    rw [hmain]
    refine Finset.sum_congr rfl fun v hvF => ?_
    have hηf_supp : tsupport (mulSchwartz (η v) f : E n → ℂ) ⊆ Metric.ball v δ :=
      (tsupport_mulSchwartz_subset_left (η v) f).trans
        ((bumpAt_tsupport_subset v _ _).trans (Metric.ball_subset_ball (by linarith)))
    have hηf_comp : HasCompactSupport (mulSchwartz (η v) f : E n → ℂ) :=
      IsCompact.of_isClosed_subset hfc (isClosed_tsupport _) (tsupport_mulSchwartz_subset_right _ _)
    rw [hc_spec v hvF (mulSchwartz (η v) f) hηf_comp hηf_supp, mulSchwartz_apply,
      bumpAt_eq_one v _ _ (by simp; linarith), one_mul]
  -- c 0 = q
  have hc0 : c 0 = (q : ℂ) := by
    let g := bumpAt (0 : E n) (r₁ := δ / 4) (r₂ := δ / 2) (by linarith) (by linarith)
    have h1 := hc_spec 0 h0F g (bumpAt_hasCompactSupport 0 _ _)
      ((bumpAt_tsupport_subset 0 _ _).trans (Metric.ball_subset_ball (by linarith)))
    have h2 := (hGap g (bumpAt_hasCompactSupport 0 _ _)
      ((bumpAt_tsupport_subset 0 _ _).trans (Metric.ball_subset_ball (by linarith)))).tsum_eq
    rw [bumpAt_eq_one 0 _ _ (by simp; linarith), mul_one] at h1 h2
    exact h1.symm.trans h2
  -- Symmetry -v ∈ F and c (-v) = star (c v)
  have hsymm : ∀ v ∈ F, -v ∈ F ∧ c (-v) = star (c v) := by
    intro v hvF
    have hnegF : -v ∈ F := by
      rw [← Finset.mem_coe, hF]
      refine ⟨?_, ?_⟩
      · intro U hU hnegU
        let Uneg : Set (E n) := Neg.neg ⁻¹' U
        have hUneg : IsOpen Uneg := hU.preimage continuous_neg
        have hvU : v ∈ Uneg := by simpa [Uneg] using hnegU
        have hv_mem : v ∈ X.fourierSupport ∩ Metric.ball (0 : E n) D := by
          rwa [← hF, Finset.mem_coe]
        have hvS : v ∈ X.fourierSupport := hv_mem.1
        obtain ⟨f, hfc, hfs, hne⟩ := hvS Uneg hUneg hvU
        let f' := conjReflSchwartz f
        have hf'_tsupp : tsupport (f' : E n → ℂ) ⊆ Neg.neg ⁻¹' tsupport (f : E n → ℂ) := by
          refine closure_minimal (fun ξ hξ => ?_) ((isClosed_tsupport _).preimage continuous_neg)
          simp only [Function.mem_support, ne_eq, f', conjReflSchwartz_apply, star_eq_zero] at hξ
          exact subset_closure hξ
        have hf'_supp : tsupport (f' : E n → ℂ) ⊆ U := by
          intro ξ hξ
          have h1 : -ξ ∈ tsupport (f : E n → ℂ) := hf'_tsupp hξ
          have h2 : -ξ ∈ Uneg := hfs h1
          simpa [Uneg] using h2
        have hf'_comp : HasCompactSupport (f' : E n → ℂ) := by
          rw [HasCompactSupport]
          have hneg_comp : IsCompact (Neg.neg ⁻¹' tsupport (f : E n → ℂ)) :=
            (Homeomorph.neg (E n)).isCompact_preimage.mpr hfc
          exact IsCompact.of_isClosed_subset hneg_comp (isClosed_tsupport _) hf'_tsupp
        refine ⟨f', hf'_comp, hf'_supp, ?_⟩
        have hstar : ∑' i : X.Site, (𝓕 f') (X.pos i) = star (∑' i : X.Site, (𝓕 f) (X.pos i)) := by
          have hfg : ∀ i : X.Site, (𝓕 f') (X.pos i) = star ((𝓕 f) (X.pos i)) := fun i =>
            fourier_conjReflSchwartz f (X.pos i)
          simp_rw [hfg]
          exact ((starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.map_tsum (hTB.summable_schwartz (𝓕 f))).symm
        rw [hstar]
        exact star_ne_zero.mpr hne
      · have hv_mem : v ∈ X.fourierSupport ∩ Metric.ball (0 : E n) D := by
          rwa [← hF, Finset.mem_coe]
        have hvD : ‖v‖ < D := by simpa [Metric.mem_ball, dist_zero_right] using hv_mem.2
        simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hvD
    refine ⟨hnegF, ?_⟩
    let g := bumpAt v (r₁ := δ / 4) (r₂ := δ / 2) (by linarith) (by linarith)
    let g' := conjReflSchwartz g
    have hg'_supp : tsupport (g' : E n → ℂ) ⊆ Metric.ball (-v) δ := by
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall |>.trans
        (Metric.closedBall_subset_ball (by linarith : δ / 2 < δ))
      simp only [Function.mem_support, ne_eq, g', conjReflSchwartz_apply, star_eq_zero] at hξ
      have hmem : -ξ ∈ Metric.ball v (δ / 2) := bumpAt_tsupport_subset v _ _ (subset_closure hξ)
      rw [Metric.mem_ball, dist_eq_norm] at hmem
      rw [Metric.mem_closedBall, dist_eq_norm, show ξ - -v = -(-ξ - v) by abel, norm_neg]
      exact hmem.le
    have hg'_comp : HasCompactSupport (g' : E n → ℂ) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (-v) δ) (isClosed_tsupport _)
        (hg'_supp.trans Metric.ball_subset_closedBall)
    have h1 := hc_spec (-v) hnegF g' hg'_comp hg'_supp
    have h2 := hc_spec v hvF g (bumpAt_hasCompactSupport v _ _)
      ((bumpAt_tsupport_subset v _ _).trans (Metric.ball_subset_ball (by linarith)))
    have hstar_sum : ∑' i : X.Site, (𝓕 g') (X.pos i) = star (∑' i : X.Site, (𝓕 g) (X.pos i)) := by
      have hfg : ∀ i : X.Site, (𝓕 g') (X.pos i) = star ((𝓕 g) (X.pos i)) := fun i =>
        fourier_conjReflSchwartz g (X.pos i)
      simp_rw [hfg]
      exact ((starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.map_tsum (hTB.summable_schwartz (𝓕 g))).symm
    rw [hstar_sum, h2, star_mul'] at h1
    have hg1 : g v = 1 := bumpAt_eq_one v _ _ (by simp; linarith)
    have hg'1 : g' (-v) = 1 := by simp [g', conjReflSchwartz_apply, hg1]
    rw [hg1, hg'1, star_one, mul_one, mul_one] at h1
    exact h1.symm
  -- Step 4: Positive band-limited Schwartz probability density f₀ supported in ball 0 (δ / 2)
  obtain ⟨f₀, hf₀_comp, hf₀_supp, hf₀_0, hf₀_nonneg, hf₀_pos⟩ :=
    exists_pos_prob_schwartz n (by linarith : 0 < δ / 2)
  have hpsi_eq : ∀ v ∈ F,
      ∑' i : X.Site, ((((𝓕 f₀) (X.pos i)).re : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪v, X.pos i⟫_ℝ : ℂ)) = c v := by
    intro v hvF
    let fv := f₀.compSubConstCLM ℂ v
    have hfv_supp : tsupport (fv : E n → ℂ) ⊆ Metric.ball v δ := by
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall |>.trans
        (Metric.closedBall_subset_ball (by linarith : δ / 2 < δ))
      simp only [Function.mem_support, ne_eq] at hξ
      have hmem : ξ - v ∈ Metric.ball (0 : E n) (δ / 2) := hf₀_supp (subset_closure hξ)
      rw [Metric.mem_ball, dist_zero_right] at hmem
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmem.le
    have hfv_comp : HasCompactSupport (fv : E n → ℂ) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall v δ) (isClosed_tsupport _)
        (hfv_supp.trans Metric.ball_subset_closedBall)
    have h1 := hc_spec v hvF fv hfv_comp hfv_supp
    have hfv_v : fv v = 1 := by change f₀ (v - v) = 1; rw [sub_self, hf₀_0]
    rw [hfv_v, mul_one] at h1
    rw [← h1]
    refine tsum_congr fun i => ?_
    rw [fourier_compSubConst v f₀ (X.pos i)]
    have hreal : (𝓕 f₀) (X.pos i) = (((𝓕 f₀) (X.pos i)).re : ℂ) :=
      Complex.ext rfl (hf₀_nonneg (X.pos i)).1
    conv_rhs => rw [hreal]
    ring
  have hpsi_sum : ∑' i : X.Site, ((𝓕 f₀) (X.pos i)).re = q := by
    have h0 := hpsi_eq 0 h0F
    simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hc0] at h0
    have hsum_re : Summable (fun i : X.Site => ((𝓕 f₀) (X.pos i)).re) :=
      (hTB.summable_schwartz (𝓕 f₀)).map Complex.reCLM Complex.reCLM.continuous
    have hcast := Complex.ofRealCLM.map_tsum hsum_re
    change ((∑' i : X.Site, ((𝓕 f₀) (X.pos i)).re : ℝ) : ℂ) =
        ∑' i : X.Site, ((((𝓕 f₀) (X.pos i)).re : ℝ) : ℂ) at hcast
    rw [← hcast] at h0
    exact Complex.ofReal_injective h0
  have hcv_le : ∀ v ∈ F, ‖c v‖ ≤ q := by
    intro v hvF
    rw [← hpsi_eq v hvF, ← hpsi_sum]
    have hsum_re : Summable (fun i : X.Site => ((𝓕 f₀) (X.pos i)).re) :=
      (hTB.summable_schwartz (𝓕 f₀)).map Complex.reCLM Complex.reCLM.continuous
    have hnorm_eq : ∀ i : X.Site,
        ‖((((𝓕 f₀) (X.pos i)).re : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪v, X.pos i⟫_ℝ : ℂ))‖ =
        ((𝓕 f₀) (X.pos i)).re := by
      intro i
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf₀_nonneg _).2,
        show -2 * (Real.pi : ℂ) * Complex.I * (⟪v, X.pos i⟫_ℝ : ℂ) =
          ((-2 * Real.pi * ⟪v, X.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsum_n : Summable (fun i : X.Site =>
        ‖((((𝓕 f₀) (X.pos i)).re : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪v, X.pos i⟫_ℝ : ℂ))‖) := by
      simp_rw [hnorm_eq]; exact hsum_re
    calc
      ‖∑' i : X.Site, ((((𝓕 f₀) (X.pos i)).re : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪v, X.pos i⟫_ℝ : ℂ))‖
          ≤ ∑' i : X.Site, ‖((((𝓕 f₀) (X.pos i)).re : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪v, X.pos i⟫_ℝ : ℂ))‖ :=
        norm_tsum_le_tsum_norm hsum_n
      _ = ∑' i : X.Site, ((𝓕 f₀) (X.pos i)).re := by simp_rw [hnorm_eq]
  have hsat : ∀ v ∈ F, ‖c v‖ = q → X.Saturated v := by
    intro v hvF hnorm_eq
    let z : ℂ := c v / (q : ℂ)
    have hz_norm : ‖z‖ = 1 := by
      dsimp only [z]; rw [norm_div, hnorm_eq, Complex.norm_real, Real.norm_of_nonneg hq.le,
        div_self hq.ne']
    refine ⟨z, fun i₀ => ?_⟩
    -- Modulate f₀ by X.pos i₀ so that ψ_{i₀}(x) = ψ(x - X.pos i₀) > 0 at X.pos i₀!
    obtain ⟨f₁, hf₁_apply, hf₁_supp, hf₁_fourier⟩ := ConfigD.schwartz_modulate (X.pos i₀) f₀
    have hf₁_comp : HasCompactSupport (f₁ : E n → ℂ) := by
      rw [HasCompactSupport, hf₁_supp]; exact hf₀_comp
    have hf₁_0 : f₁ 0 = 1 := by
      rw [hf₁_apply 0]; simp [hf₀_0]
    let fv₁ := f₁.compSubConstCLM ℂ v
    have hfv₁_supp : tsupport (fv₁ : E n → ℂ) ⊆ Metric.ball v δ := by
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall |>.trans
        (Metric.closedBall_subset_ball (by linarith : δ / 2 < δ))
      simp only [Function.mem_support, ne_eq] at hξ
      have hmem : ξ - v ∈ Metric.ball (0 : E n) (δ / 2) := (hf₁_supp ▸ hf₀_supp) (subset_closure hξ)
      rw [Metric.mem_ball, dist_zero_right] at hmem
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmem.le
    have hfv₁_comp : HasCompactSupport (fv₁ : E n → ℂ) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall v δ) (isClosed_tsupport _)
        (hfv₁_supp.trans Metric.ball_subset_closedBall)
    have hsum_v := hc_spec v hvF fv₁ hfv₁_comp hfv₁_supp
    have hfv₁_v : fv₁ v = 1 := by change f₁ (v - v) = 1; rw [sub_self, hf₁_0]
    rw [hfv₁_v, mul_one] at hsum_v
    have hsum_0 := hc_spec 0 h0F f₁ hf₁_comp
      ((hf₁_supp ▸ hf₀_supp).trans (Metric.ball_subset_ball (by linarith)))
    rw [hf₁_0, mul_one, hc0] at hsum_0
    -- Weight w i := ((𝓕 f₀)(X.pos i - X.pos i₀)).re ≥ 0, with w i₀ = ((𝓕 f₀) 0).re > 0!
    let w : X.Site → ℝ := fun i => ((𝓕 f₀) (X.pos i - X.pos i₀)).re
    have hw_nn : ∀ i, 0 ≤ w i := fun i => (hf₀_nonneg _).2
    have hw_i0 : 0 < w i₀ := by dsimp only [w]; rw [sub_self]; exact hf₀_pos
    have hsum_w : Summable w := by
      have hs := (hTB.summable_schwartz (𝓕 f₁)).map Complex.reCLM Complex.reCLM.continuous
      refine hs.congr fun i => ?_
      change ((𝓕 f₁) (X.pos i)).re = w i
      rw [hf₁_fourier]
    have hw_tsum : ∑' i : X.Site, w i = q := by
      have heq : ∑' i : X.Site, ((w i : ℝ) : ℂ) = (q : ℂ) := by
        rw [← hsum_0]
        refine tsum_congr fun i => ?_
        rw [hf₁_fourier]
        exact Complex.ext rfl (by simp [(hf₀_nonneg _).1])
      have hcast := Complex.ofRealCLM.map_tsum hsum_w
      change ((∑' i : X.Site, w i : ℝ) : ℂ) = ∑' i : X.Site, ((w i : ℝ) : ℂ) at hcast
      rw [← hcast] at heq
      exact Complex.ofReal_injective heq
    have hw_phase : ∑' i : X.Site, (w i : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪v, X.pos i⟫_ℝ : ℂ)) = c v := by
      rw [← hsum_v]
      refine tsum_congr fun i => ?_
      rw [fourier_compSubConst v f₁ (X.pos i), hf₁_fourier]
      have hreal : (𝓕 f₀) (X.pos i - X.pos i₀) = (w i : ℂ) := Complex.ext rfl (by simp [(hf₀_nonneg _).1])
      rw [hreal]; ring
    -- Multiply by star z: Re(star z * c v) = q = ∑' i, w i, so ∑' i, w i * (1 - Re(star z * phase i)) = 0!
    let ph : X.Site → ℂ := fun i => Complex.exp (-2 * Real.pi * Complex.I * (⟪v, X.pos i⟫_ℝ : ℂ))
    have hph_norm : ∀ i, ‖ph i‖ = 1 := fun i => by
      dsimp only [ph]
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (⟪v, X.pos i⟫_ℝ : ℂ) =
        ((-2 * Real.pi * ⟪v, X.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hstarz_cv : star z * c v = (q : ℂ) := by
      dsimp only [z]
      rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
        Complex.conj_mul', hnorm_eq, ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hq.ne')]
    have hdiff_sum : ∑' i : X.Site, w i * (1 - (star z * ph i).re) = 0 := by
      have h1 : Summable (fun i : X.Site => w i * (star z * ph i).re) := by
        refine Summable.of_norm_bounded (g := w) hsum_w fun i => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn i)]
        have hre : |(star z * ph i).re| ≤ 1 := by
          calc
            |(star z * ph i).re| ≤ ‖star z * ph i‖ := Complex.abs_re_le_norm _
            _ = ‖star z‖ * ‖ph i‖ := norm_mul _ _
            _ = 1 := by rw [norm_star, hz_norm, hph_norm, mul_one]
        exact mul_le_of_le_one_right (hw_nn i) hre
      have h2 : ∑' i : X.Site, w i * (star z * ph i).re = q := by
        have hcmplx : ∑' i : X.Site, (w i : ℂ) * (star z * ph i) = (q : ℂ) := by
          have : ∀ i, (w i : ℂ) * (star z * ph i) = star z * ((w i : ℂ) * ph i) := fun i => by ring
          simp_rw [this]
          rw [tsum_mul_left, hw_phase, hstarz_cv]
        have hsum_c : Summable (fun i : X.Site => (w i : ℂ) * (star z * ph i)) := by
          refine Summable.of_norm_bounded (g := w) hsum_w fun i => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn i),
            norm_star, hz_norm, hph_norm, mul_one, mul_one]
        have hre := Complex.reCLM.map_tsum hsum_c
        rw [hcmplx] at hre
        change (q : ℂ).re = ∑' i : X.Site, ((w i : ℂ) * (star z * ph i)).re at hre
        rw [Complex.ofReal_re] at hre
        rw [hre]
        refine tsum_congr fun i => by simp [Complex.mul_re]
      have hsub : ∀ i, w i * (1 - (star z * ph i).re) = w i - w i * (star z * ph i).re := fun i => by ring
      simp_rw [hsub]
      rw [hsum_w.tsum_sub h1, hw_tsum, h2, sub_self]
    have hterm_nn : ∀ i : X.Site, 0 ≤ w i * (1 - (star z * ph i).re) := by
      intro i
      apply mul_nonneg (hw_nn i)
      have : (star z * ph i).re ≤ 1 := by
        calc (star z * ph i).re ≤ ‖star z * ph i‖ := Complex.re_le_norm _
          _ = 1 := by rw [norm_mul, norm_star, hz_norm, hph_norm, mul_one]
      linarith
    have hsum_diff : Summable (fun i : X.Site => w i * (1 - (star z * ph i).re)) := by
      refine Summable.of_nonneg_of_le hterm_nn (fun i => ?_) (hsum_w.mul_left 2)
      have hre : -(1 : ℝ) ≤ (star z * ph i).re := by
        have := Complex.abs_re_le_norm (star z * ph i)
        rw [norm_mul, norm_star, hz_norm, hph_norm, mul_one] at this
        linarith [neg_le_of_abs_le this]
      nlinarith [hw_nn i]
    have hi0_zero : w i₀ * (1 - (star z * ph i₀).re) = 0 := by
      have hle := hsum_diff.le_tsum i₀ (fun i _ => hterm_nn i)
      rw [hdiff_sum] at hle
      exact le_antisymm hle (hterm_nn i₀)
    have hre1 : (star z * ph i₀).re = 1 := by
      have := (mul_eq_zero.mp hi0_zero).resolve_left hw_i0.ne'
      linarith
    have hnorm1 : ‖star z * ph i₀‖ = 1 := by
      rw [norm_mul, norm_star, hz_norm, hph_norm, mul_one]
    have him0 : (star z * ph i₀).im = 0 := by
      have hsq : (star z * ph i₀).re ^ 2 + (star z * ph i₀).im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq (star z * ph i₀)
        rw [hnorm1, one_pow, Complex.normSq_apply] at this
        nlinarith
      rw [hre1, one_pow] at hsq
      nlinarith
    have hprod1 : star z * ph i₀ = 1 := Complex.ext hre1 him0
    have hz_mul : z * (star z * ph i₀) = z := by rw [hprod1, mul_one]
    have hzz : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hz_norm, Complex.ofReal_one, one_pow]
    rw [← mul_assoc, hzz, one_mul] at hz_mul
    exact hz_mul
  exact ⟨c, f₀, fun v hv => by simp [c, hv], h0F, hc0, hsymm, hexp, hf₀_nonneg, hpsi_sum, hpsi_eq, hcv_le, hsat⟩

end AnnularFourierD4.Sampling
