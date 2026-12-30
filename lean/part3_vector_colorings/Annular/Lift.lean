-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs

public import Annular.Cosets
public import Annular.Transfer

/-!
# The two vertical families in the eight-dimensional lift
Version 1.00. The horizontal frequency zero is separated from the integral
only when its mass is known to be one.
-/

@[expose] public section
noncomputable section
namespace Annular
open D4GaussianOptimality FourierGaps Real Filter MeasureTheory FourierTransform
open scoped ENNReal Topology Classical InnerProductSpace

def vertical (g : Profiles) (x : V) : ℝ :=
  ∑' v : D4, g.dual (‖x‖ ^ 2 + ‖(v : V)‖ ^ 2)

def remaining (g : Profiles) (x : V) : ℝ :=
  ∑' v : other, g.dual (‖x‖ ^ 2 + ‖(v : V)‖ ^ 2)

def VanishesOnShells (g : Profiles) : Prop :=
  ∀ t, Shell t → g.direct t = 0 ∧ g.dual t = 0

/-- The two Poisson identities before combining the cosets. The second
identity integrates translations against an even probability. -/
structure SliceFormulas (g : Profiles) (σ η : Measure V) : Prop where
  f_int : Integrable (fun x : V => F g (‖x‖ ^ 2)) η
  j_int : Integrable (fun x : V => J g (‖x‖ ^ 2)) η
  v_sum : ∀ x : V, Summable fun v : D4 => g.dual (‖x‖ ^ 2 + ‖(v : V)‖ ^ 2)
  v_int : Integrable (vertical g) σ
  v_eq : (∫ x, vertical g x ∂σ) =
    ∫ x, (F g (‖x‖ ^ 2) + 3 * J g (‖x‖ ^ 2)) / 4 ∂η
  other_eq : ∀ (μ : Measure V), IsProbabilityMeasure μ → μ.map (fun x => -x) = μ →
    (∫ y, ∫ x, remaining g (x + y) ∂σ ∂μ) =
      ∫ x, (∫ y, Real.cos (2 * π * ⟪x, y⟫_ℝ) ∂μ) *
        (3 * (F g (‖x‖ ^ 2) - J g (‖x‖ ^ 2)) / 4) ∂η

def SliceSummation (g : Profiles) : Prop := ∀ σ η, Pair σ η → SliceFormulas g σ η

theorem other_odd (v : other) : ∃ k : ℕ, ‖(v : V)‖ ^ 2 = 2 * (k : ℝ) + 1 := by
  have odd : ∃ k : ℤ, ‖(v : V)‖ ^ 2 = 2 * (k : ℝ) + 1 := by
    rcases v.property.1 with ⟨z, hz⟩ | ⟨z, hz⟩
    · have hne : ¬Even (∑ i, z i) := fun h => v.property.2 ⟨z, hz, h⟩
      have hpar : Even (∑ i, (z i ^ 2 - z i)) := by
        apply Finset.even_sum
        intro i _
        rcases Int.even_or_odd (z i) with ⟨a, ha⟩ | ⟨a, ha⟩
        · exact ⟨2 * a ^ 2 - a, by rw [ha]; ring⟩
        · exact ⟨2 * a ^ 2 + a, by rw [ha]; ring⟩
      rw [Finset.sum_sub_distrib] at hpar
      obtain ⟨k, hk⟩ := hpar
      obtain ⟨l, hl⟩ := Int.not_even_iff_odd.mp hne
      refine ⟨k + l, ?_⟩
      rw [EuclideanSpace.norm_sq_eq]
      simp only [hz, Real.norm_eq_abs, sq_abs]
      exact_mod_cast (show ∑ i, z i ^ 2 = 2 * (k + l) + 1 by omega)
    · have hpar : Even (∑ i, (z i ^ 2 + z i)) := by
        apply Finset.even_sum
        intro i _
        rcases Int.even_or_odd (z i) with ⟨a, ha⟩ | ⟨a, ha⟩
        · exact ⟨2 * a ^ 2 + a, by rw [ha]; ring⟩
        · exact ⟨2 * a ^ 2 + 3 * a + 1, by rw [ha]; ring⟩
      obtain ⟨k, hk⟩ := hpar
      refine ⟨k, ?_⟩
      have ht : (∑ i, ((z i : ℝ) ^ 2 + z i)) = (k : ℝ) + k := by exact_mod_cast hk
      rw [EuclideanSpace.norm_sq_eq]
      simp only [hz, Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_four] at ht ⊢
      linarith
  obtain ⟨k, hk⟩ := odd
  have h0 : 0 ≤ k := by
    by_contra! hn
    have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [sq_nonneg ‖(v : V)‖]
  exact ⟨k.toNat, by rw [hk, ← Int.cast_natCast (R := ℝ) k.toNat, Int.toNat_of_nonneg h0]⟩

variable {g : Profiles} {σ η : Measure V} {h : V → ℝ}

lemma F_zero (hg : Magic g) (hz : VanishesOnShells g) : F g 0 = 1 := by
  let o : D4 := ⟨0, d4_zero_mem⟩
  unfold F
  rw [tsum_eq_single o]
  · simpa [o] using hg.norm.1
  · intro v hv
    obtain ⟨n, hn⟩ := d4_norm_sq_even _ v.property
    have hne : (v : V) ≠ 0 := fun h => hv (Subtype.ext h)
    have hn' : (0 : ℝ) < n := by nlinarith [norm_pos_iff.mpr hne]
    rw [zero_add]
    exact (hz _ ⟨n, by exact_mod_cast hn', hn⟩).1

lemma J_one (hz : VanishesOnShells g) : J g 1 = 0 := by
  unfold J
  suffices h : (fun v : other => g.direct (1 + ‖(v : V)‖ ^ 2)) = (fun _ => 0) by rw [h]; simp
  funext v
  obtain ⟨k, hk⟩ := other_odd v
  exact (hz _ ⟨k + 1, Nat.succ_pos _, by push_cast; linarith⟩).1

lemma F_nonpos (hg : Magic g) {t : ℝ} (ht : 2 ≤ t) : F g t ≤ 0 :=
  tsum_nonpos fun v => hg.direct_sign _ (by linarith [sq_nonneg ‖(v : V)‖])

lemma J_nonpos (hg : Magic g) {t : ℝ} (ht : 1 ≤ t) : J g t ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 3)
  apply tsum_nonpos
  intro v
  obtain ⟨k, hk⟩ := other_odd v
  exact hg.direct_sign _ (by linarith [Nat.cast_nonneg (α := ℝ) k])

lemma vertical_le (hg : Magic g) (hs : SliceFormulas g σ η) (x : V) :
    g.dual (‖x‖ ^ 2) ≤ vertical g x := by
  have ht := (hs.v_sum x).le_tsum (⟨0, d4_zero_mem⟩ : D4)
    (fun v _ => hg.dual_sign _ (by positivity))
  simpa [vertical] using ht

lemma dual_integrable (hg : Magic g) (hs : SliceFormulas g σ η) :
    Integrable (fun x : V => g.dual (‖x‖ ^ 2)) σ := by
  obtain ⟨f, _, hf⟩ := hg.schwartz
  let e : W := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hm : Continuous (fun x : V => g.dual (‖x‖ ^ 2)) := by
    have hh : (fun x : V => g.dual (‖x‖ ^ 2)) =
        fun x : V => ((𝓕 f) (‖x‖ • e)).re := by
      ext x
      simp [hf, norm_smul, he]
    rw [hh]
    exact Complex.continuous_re.comp ((𝓕 f).continuous.comp (continuous_norm.smul continuous_const))
  exact hs.v_int.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (hg.dual_sign _ (sq_nonneg _))]
    exact vertical_le hg hs x)

lemma mix_int (hs : SliceFormulas g σ η) (hh : Admissible h) :
    Integrable (mix g h) η := by
  refine (hs.f_int.bdd_mul (c := 1) hh.cont.aestronglyMeasurable ?_).add
    (hs.j_int.bdd_mul (c := 1) (continuous_const.sub hh.cont).aestronglyMeasurable ?_)
  · exact Eventually.of_forall fun x => by simpa [Real.norm_of_nonneg (hh.bounds x).1] using (hh.bounds x).2
  · exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hh.bounds x).2)]
      exact sub_le_self _ (hh.bounds x).1

theorem vertical_weights (h F J : ℝ) :
    (F + 3 * J) / 4 + ((4 * h - 1) / 3) * (3 * (F - J) / 4) =
      h * F + (1 - h) * J := by ring

/-- Testing both vertical families and retaining only the physical zero slice. -/
theorem lift (hg : Magic g) (hz : VanishesOnShells g) (hp : Pair σ η)
    (hs : SliceFormulas g σ η) (hh : Admissible h) :
    penalty g σ ≤ ∫ x, mix g h x ∂(away η) := by
  obtain ⟨_, μ, hμ, he, hk⟩ := (admissible_iff_probability h).mp hh
  have hm := hs.other_eq μ hμ he
  simp_rw [← hk] at hm
  have hv : (∫ x, g.dual (‖x‖ ^ 2) ∂σ) ≤ ∫ x, vertical g x ∂σ :=
    integral_mono (dual_integrable hg hs) hs.v_int (vertical_le hg hs)
  have ho : 0 ≤ ∫ y, ∫ x, remaining g (x + y) ∂σ ∂μ :=
    integral_nonneg fun _ => integral_nonneg fun _ =>
      tsum_nonneg fun v => hg.dual_sign _ (by positivity)
  have hf : Integrable (fun x : V => (F g (‖x‖ ^ 2) + 3 * J g (‖x‖ ^ 2)) / 4) η :=
    (hs.f_int.add (hs.j_int.const_mul 3)).div_const 4
  have hdiff : Integrable (fun x : V => kernel h x * (3 *
      (F g (‖x‖ ^ 2) - J g (‖x‖ ^ 2)) / 4)) η := by
    refine (((hs.f_int.sub hs.j_int).const_mul 3).div_const 4).bdd_mul
      (c := 1) (by have := hh.cont; unfold kernel; fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> unfold kernel <;> linarith [(hh.bounds x).1, (hh.bounds x).2]
  have hunion : (∫ x, vertical g x ∂σ) + (∫ y, ∫ x, remaining g (x + y) ∂σ ∂μ) =
      ∫ x, mix g h x ∂η := by
    rw [hs.v_eq, hm, ← integral_add hf hdiff]
    exact integral_congr_ae (Eventually.of_forall fun x => vertical_weights _ _ _)
  have heq := integral_add_compl (measurableSet_singleton (0 : V)) (mix_int hs hh)
  rw [integral_singleton] at heq
  have h0 : mix g h 0 = 1 := by simp [mix, hh.zero, F_zero hg hz]
  rw [h0, measureReal_def, hp.atom, ENNReal.toReal_one, one_smul] at heq
  unfold penalty away
  linarith

end Annular
