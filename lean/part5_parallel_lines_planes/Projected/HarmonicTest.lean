-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.SectionTest
public import Projected.Spectrum
public import Projected.LineGap

/-!
# Tests above a nonzero harmonic
Version 1.00. The compact product of transverse supports allows one width for the axial test.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Classical

variable {b : Frame} {v : E4} {q : ℝ} {k : ℤ}

private theorem normal_window (hq : 0 < q) (k : ℤ) {U : Set ℝ} (hu : IsOpen U)
    (hm : (k:ℝ) * q ∈ U) :
    ∃ φ : Test, HasCompactSupport φ ∧ tsupport φ ⊆ U ∧ φ (k*q) = 1 ∧
      ∀ j : ℤ, j ≠ k → φ (j*q) = 0 := by
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hu _ hm
  let r := min ε q
  have hr : 0 < r := lt_min hε hq
  let a : ContDiffBump ((k:ℝ) * q) :=
    ⟨r/2/2, r/2, half_pos (half_pos hr), half_lt_self (half_pos hr)⟩
  have hc : HasCompactSupport (Complex.ofReal ∘ a) :=
    a.hasCompactSupport.comp_left Complex.ofReal_zero
  let φ : Test := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp a.contDiff)
  have hs : tsupport φ ⊆ Metric.closedBall ((k:ℝ)*q) (r/2) :=
    (tsupport_comp_subset Complex.ofReal_zero a).trans a.tsupport_eq.subset
  refine ⟨φ,hc,hs.trans ((Metric.closedBall_subset_ball
    ((half_lt_self hr).trans_le (min_le_left ε q))).trans hsub),?_,?_⟩
  · change (a ((k:ℝ)*q) : ℂ) = 1
    rw [a.one_of_mem_closedBall (Metric.mem_closedBall_self a.rIn_pos.le), Complex.ofReal_one]
  intro j hj
  apply image_eq_zero_of_notMem_tsupport
  intro ht
  have hd := Metric.mem_closedBall.mp (hs ht)
  rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos hq, ← Int.cast_sub] at hd
  have hi : (1:ℝ) ≤ |((j-k:ℤ):ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |j-k| by have := abs_pos.mpr (sub_ne_zero.mpr hj); omega)
  have hle : q ≤ |((j-k:ℤ):ℝ)| * q := le_mul_of_one_le_left hq.le hi
  exact ((half_lt_self hr).trans_le (min_le_right ε q)).not_ge (hle.trans hd)

private theorem in_normal_ball (hn : NormalFrame v b)
    (l s t u : ℝ) (h : Near₃ (b 0) (b 1) (b 2) (1-l^2) s t u) :
    ∃ n, dist (l • v + (s • b 0 + t • b 1 + u • b 2)) (shift b n) < 1 := by
  obtain ⟨i,j,k,h⟩ := h
  let y := (s - i) • b 0 + (t - j) • b 1 + (u - k) • b 2
  have ho : ⟪v,y⟫_ℝ = 0 := by
    simp [y, inner_add_right, real_inner_smul_right, hn.2.2]
  refine ⟨![i,j,k], ?_⟩
  have he : l • v + (s • b 0 + t • b 1 + u • b 2) - shift b ![i,j,k] = l • v + y := by
    simp [shift, y, Fin.sum_univ_three, sub_smul]
    abel
  rw [dist_eq_norm, he]
  apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_add_sq_real, norm_smul, hn.1, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
    ho, mul_zero]
  change ‖y‖^2 < _ at h
  linarith

theorem harmonic_test (hn : NormalFrame v b) (hq : 0 < q) (hk : k ≠ 0)
    (f g h : Test) (hf : HasCompactSupport f) (hg : HasCompactSupport g) (hh : HasCompactSupport h)
    (ht : ∀ s ∈ tsupport f, ∀ t ∈ tsupport g, ∀ u ∈ tsupport h,
      Near₃ (b 0) (b 1) (b 2) (1-((k:ℝ)*q)^2) s t u) :
    ∃ (φ : Test) (F : 𝓢(E4,ℂ)), φ (k*q) = 1 ∧ (∀ j : ℤ, j ≠ k → φ (j*q) = 0) ∧
      HasCompactSupport F ∧ (∀ n, F (shift b n) = 0) ∧
      (∀ x ∈ tsupport F, ∃ n, dist x (shift b n) < 1) ∧
      ∀ x, (covol b : ℂ)⁻¹ * (𝓕 F) x = (𝓕 φ) ⟪v,x⟫_ℝ *
        ((𝓕 f) ⟪b 0,x⟫_ℝ * (𝓕 g) ⟪b 1,x⟫_ℝ * (𝓕 h) ⟪b 2,x⟫_ℝ) := by
  let K := tsupport f ×ˢ tsupport g ×ˢ tsupport h
  let L : ℝ × ℝ × ℝ × ℝ → E4 := fun z =>
    z.1 • v + (z.2.1 • b 0 + z.2.2.1 • b 1 + z.2.2.2 • b 2)
  let W := L ⁻¹' (⋃ n, Metric.ball (shift b n) 1)
  have hw : IsOpen W := (isOpen_iUnion fun _ => Metric.isOpen_ball).preimage
    (show Continuous L by unfold L; fun_prop)
  have hsub : ({(k:ℝ)*q} : Set ℝ) ×ˢ K ⊆ W := by
    rintro ⟨l,s,t,u⟩ ⟨hl,hs,ht',hu⟩
    change l = _ at hl
    subst l
    obtain ⟨n,hn'⟩ := in_normal_ball hn _ _ _ _ (ht s hs t ht' u hu)
    exact Set.mem_iUnion.mpr ⟨n,Metric.mem_ball.mpr hn'⟩
  obtain ⟨U,V,hu,_,hkU,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton
    (hf.isCompact.prod (hg.isCompact.prod hh.isCompact)) hw hsub
  obtain ⟨φ,hc,hs,hφ,hz⟩ := normal_window hq k hu (hkU (Set.mem_singleton _))
  have hunit : ⟪v,v⟫_ℝ = 1 := by simp [hn.1]
  obtain ⟨hi,hvol⟩ := extend_basis hn (hunit.trans_ne one_ne_zero)
  rw [hunit, abs_one, one_mul] at hvol
  let G : Fin 4 → Test := ![φ,f,g,h]
  have hcG : ∀ i, HasCompactSupport (G i) := by
    intro i
    fin_cases i
    · exact hc
    · exact hf
    · exact hg
    · exact hh
  obtain ⟨F,hFc,he,hF⟩ := tensor_in_basis hi G hcG
  let e := latticeLinearEquiv (extend4 v b) hi
  have he' (y : E4) : F (e y) = φ (y 0) * f (y 1) * g (y 2) * h (y 3) := by
    rw [show F (e y) = _ from he y, Fin.prod_univ_four]
    rfl
  refine ⟨φ,F,hφ,hz,hFc,?_,?_,?_⟩
  · intro n
    let y : E4 := WithLp.toLp 2 (Fin.cons (0:ℝ) (fun i : Fin 3 => (n i : ℝ)))
    have hy : e y = shift b n := by
      simp [e, y, latticeLinearEquiv_apply, Fin.sum_univ_succ, extend4, shift]
    have hz0 := hz 0 (Ne.symm hk)
    rw [Int.cast_zero, zero_mul] at hz0
    rw [← hy, he', show y 0 = 0 from rfl, hz0, zero_mul, zero_mul, zero_mul]
  · let T : E4 → ℝ × ℝ × ℝ × ℝ := fun x =>
      (e.symm x 0, e.symm x 1, e.symm x 2, e.symm x 3)
    have ht' : Continuous T := by unfold T; fun_prop
    have hmem : tsupport F ⊆ T ⁻¹' (tsupport φ ×ˢ K) := by
      refine closure_minimal ?_ (((isClosed_tsupport _).prod
        ((isClosed_tsupport _).prod ((isClosed_tsupport _).prod (isClosed_tsupport _)))).preimage ht')
      intro x hx
      obtain ⟨y,rfl⟩ := e.surjective x
      change F (e y) ≠ 0 at hx
      rw [he'] at hx
      have hy := left_ne_zero_of_mul hx
      have hy' := left_ne_zero_of_mul hy
      simp only [Set.mem_preimage,T,ContinuousLinearEquiv.symm_apply_apply]
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul hy'), subset_tsupport _ (right_ne_zero_of_mul hy'),
        subset_tsupport _ (right_ne_zero_of_mul hy), subset_tsupport _ (right_ne_zero_of_mul hx)⟩
    intro x hx
    have htK := hmem hx
    have hW : T x ∈ W := hUV ⟨hs htK.1, hV htK.2⟩
    have hL : L (T x) = x := by
      calc
        _ = e (e.symm x) := by
          change _ = latticeLinearEquiv _ hi (e.symm x)
          rw [latticeLinearEquiv_apply, Fin.sum_univ_four]
          simp only [L, T, add_assoc]
          rfl
        _ = x := e.apply_symm_apply x
    change L (T x) ∈ ⋃ n, Metric.ball (shift b n) 1 at hW
    rw [hL] at hW
    exact Set.mem_iUnion.mp hW
  · intro x
    rw [← hvol, hF, Fin.prod_univ_four]
    simp only [mul_assoc]
    rfl

end Projected
