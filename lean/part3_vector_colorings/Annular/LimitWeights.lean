-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.LimitWeightsDefs
public import Annular.Lift

/-!
# The lift for even probabilities and their limiting weights

The two coefficients of the mixed test have absolute values at most one and
three halves, respectively. This gives a common integrable bound even when the
first coefficient changes sign.
-/

@[expose] public section
noncomputable section

namespace Annular
open Filter MeasureTheory Real
open scoped ENNReal InnerProductSpace Topology

variable {g : Profiles} {σ η : Measure V} {h w : V → ℝ} {β : ℝ}

namespace GeneralWeight

theorem cont (hh : GeneralWeight h) : Continuous h := by
  obtain ⟨μ, hp, _, hr⟩ := hh
  have hc : Continuous (fun x : V => ∫ y, Real.cos (2 * π * ⟪x, y⟫_ℝ) ∂μ) := by
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) (fun _ => by fun_prop)
      (fun _ => ae_of_all _ fun _ => ?_) (integrable_const _) (ae_of_all _ fun _ => by fun_prop)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  rw [funext hr]
  exact (continuous_const.add (continuous_const.mul hc)).div_const _

theorem zero (hh : GeneralWeight h) : h 0 = 1 := by
  obtain ⟨μ, hp, _, hr⟩ := hh
  norm_num [hr]

theorem even (hh : GeneralWeight h) (x : V) : h (-x) = h x := by
  obtain ⟨μ, _, _, hr⟩ := hh
  simp [hr, inner_neg_left]

theorem kernel_norm_le (hh : GeneralWeight h) (x : V) : ‖kernel h x‖ ≤ 1 := by
  obtain ⟨μ, hp, _, hr⟩ := (generalWeight_iff_kernel h).mp hh
  rw [hr]
  have hb : ∀ᵐ y ∂μ, ‖Real.cos (2 * π * ⟪x, y⟫_ℝ)‖ ≤ 1 :=
    ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  simpa using norm_integral_le_of_norm_le_const hb

theorem bounds (hh : GeneralWeight h) (x : V) : h x ∈ Set.Icc (-(1 / 2 : ℝ)) 1 := by
  have hb := hh.kernel_norm_le x
  rw [Real.norm_eq_abs, abs_le, kernel] at hb
  constructor <;> linarith [hb.1, hb.2]

end GeneralWeight

/-- The absolute bound used for dominated convergence, including negative weights. -/
theorem norm_mix_le_of_bounds (g : Profiles) {x : V} (hx : h x ∈ Set.Icc (-(1 / 2 : ℝ)) 1) :
    ‖mix g h x‖ ≤ ‖F g (‖x‖ ^ 2)‖ + 3 / 2 * ‖J g (‖x‖ ^ 2)‖ := by
  have ha : ‖h x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  have hb : ‖1 - h x‖ ≤ 3 / 2 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hx.2)]
    linarith [hx.1]
  unfold mix
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha)
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

private theorem mix_int_of_bounds (hs : SliceFormulas g σ η) (hm : AEStronglyMeasurable h η)
    (hb : ∀ᵐ x ∂η, h x ∈ Set.Icc (-(1 / 2 : ℝ)) 1) : Integrable (mix g h) η :=
  (hs.f_int.norm.add (hs.j_int.norm.const_mul (3 / 2))).mono'
    ((hm.mul hs.f_int.aestronglyMeasurable).add
      ((aestronglyMeasurable_const.sub hm).mul hs.j_int.aestronglyMeasurable))
    (hb.mono fun _ hx => norm_mix_le_of_bounds g hx)

theorem GeneralWeight.mix_int (hh : GeneralWeight h) (hs : SliceFormulas g σ η) :
    Integrable (mix g h) η :=
  mix_int_of_bounds hs hh.cont.aestronglyMeasurable (ae_of_all _ hh.bounds)

theorem GeneralWeight.mix_int_away (hh : GeneralWeight h) (hs : SliceFormulas g σ η) :
    Integrable (mix g h) (away η) :=
  (hh.mix_int hs).mono_measure Measure.restrict_le_self

/-- The physical contribution of the other cosets is nonnegative for every
probability, independently of the sign of its weight on the frequency side. -/
theorem lift_general (hg : Magic g) (hz : VanishesOnShells g) (hp : Pair σ η)
    (hs : SliceFormulas g σ η) (hh : GeneralWeight h) :
    penalty g σ ≤ ∫ x, mix g h x ∂(away η) := by
  obtain ⟨μ, hμ, he, hk⟩ := (generalWeight_iff_kernel h).mp hh
  have ho := hs.other_eq μ hμ he
  simp_rw [← hk] at ho
  have hbase : Integrable (fun x : V => (F g (‖x‖ ^ 2) + 3 * J g (‖x‖ ^ 2)) / 4) η :=
    (hs.f_int.add (hs.j_int.const_mul 3)).div_const 4
  have hdiff : Integrable (fun x : V => kernel h x *
      (3 * (F g (‖x‖ ^ 2) - J g (‖x‖ ^ 2)) / 4)) η :=
    (((hs.f_int.sub hs.j_int).const_mul 3).div_const 4).bdd_mul
      (by have := hh.cont; unfold kernel; fun_prop) (ae_of_all _ hh.kernel_norm_le)
  have htotal : (∫ x, g.dual (‖x‖ ^ 2) ∂σ) ≤ ∫ x, mix g h x ∂η := calc
    _ ≤ ∫ x, vertical g x ∂σ :=
      integral_mono (dual_integrable hg hs) hs.v_int (vertical_le hg hs)
    _ ≤ (∫ x, vertical g x ∂σ) + ∫ y, ∫ x, remaining g (x + y) ∂σ ∂μ :=
      le_add_of_nonneg_right (integral_nonneg fun _ => integral_nonneg fun _ =>
        tsum_nonneg fun _ => hg.dual_sign _ (by positivity))
    _ = ∫ x, mix g h x ∂η := by
      rw [hs.v_eq, ho, ← integral_add hbase hdiff]
      exact integral_congr_ae (ae_of_all _ fun _ => vertical_weights _ _ _)
  have hsplit := integral_add_compl (measurableSet_singleton (0 : V)) (hh.mix_int hs)
  have horigin : mix g h 0 = 1 := by simp [mix, hh.zero, F_zero hg hz]
  rw [integral_singleton, horigin, measureReal_def, hp.atom, ENNReal.toReal_one, one_smul] at hsplit
  rw [← hsplit] at htotal
  exact sub_le_iff_le_add'.mpr htotal

section Limits

variable {u : ℕ → V → ℝ}

theorem GeneralWeight.aestronglyMeasurable_of_ae_limit (hu : ∀ n, GeneralWeight (u n))
    (ht : ∀ᵐ x ∂η, Tendsto (fun n => u n x) atTop (𝓝 (h x))) :
    AEStronglyMeasurable h η :=
  aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hu n).cont.aestronglyMeasurable) ht

theorem GeneralWeight.bounds_of_ae_limit (hu : ∀ n, GeneralWeight (u n))
    (ht : ∀ᵐ x ∂η, Tendsto (fun n => u n x) atTop (𝓝 (h x))) :
    ∀ᵐ x ∂η, h x ∈ Set.Icc (-(1 / 2 : ℝ)) 1 := by
  filter_upwards [ht] with x hx
  exact isClosed_Icc.mem_of_tendsto hx (Eventually.of_forall fun n => (hu n).bounds x)

theorem mix_int_of_ae_limit (hs : SliceFormulas g σ η) (hu : ∀ n, GeneralWeight (u n))
    (ht : ∀ᵐ x ∂η, Tendsto (fun n => u n x) atTop (𝓝 (h x))) :
    Integrable (mix g h) η :=
  mix_int_of_bounds hs (GeneralWeight.aestronglyMeasurable_of_ae_limit hu ht)
    (GeneralWeight.bounds_of_ae_limit hu ht)

theorem mix_int_away_of_ae_limit (hs : SliceFormulas g σ η) (hu : ∀ n, GeneralWeight (u n))
    (ht : ∀ᵐ x ∂η, Tendsto (fun n => u n x) atTop (𝓝 (h x))) :
    Integrable (mix g h) (away η) :=
  (mix_int_of_ae_limit hs hu ht).mono_measure Measure.restrict_le_self

/-- Dominated convergence on the punctured frequency space. -/
theorem tendsto_integral_mix_away (hs : SliceFormulas g σ η) (hu : ∀ n, GeneralWeight (u n))
    (ht : ∀ᵐ x ∂η, Tendsto (fun n => u n x) atTop (𝓝 (h x))) :
    Tendsto (fun n => ∫ x, mix g (u n) x ∂(away η)) atTop
      (𝓝 (∫ x, mix g h x ∂(away η))) := by
  refine tendsto_integral_of_dominated_convergence
    (fun x : V => ‖F g (‖x‖ ^ 2)‖ + 3 / 2 * ‖J g (‖x‖ ^ 2)‖)
    (fun n => ((hu n).mix_int_away hs).aestronglyMeasurable)
    ((hs.f_int.norm.add (hs.j_int.norm.const_mul (3 / 2))).mono_measure Measure.restrict_le_self)
    (fun n => ae_of_all _ fun x => norm_mix_le_of_bounds g ((hu n).bounds x)) ?_
  apply ae_restrict_of_ae
  filter_upwards [ht] with x hx
  exact (hx.mul_const _).add ((tendsto_const_nhds.sub hx).mul_const _)

/-- The lift passes to arbitrary almost everywhere limits, with no pointwise
range assumption on the chosen representative of the limit. -/
theorem lift_of_ae_limit (hg : Magic g) (hz : VanishesOnShells g) (hp : Pair σ η)
    (hs : SliceFormulas g σ η) (hu : ∀ n, GeneralWeight (u n))
    (ht : ∀ᵐ x ∂η, Tendsto (fun n => u n x) atTop (𝓝 (h x))) :
    penalty g σ ≤ ∫ x, mix g h x ∂(away η) :=
  ge_of_tendsto (tendsto_integral_mix_away hs hu ht)
    (Eventually.of_forall fun n => lift_general hg hz hp hs (hu n))

end Limits

/-- The lift for the representatives used in the periodic comparison. -/
theorem lift_limit (hg : Magic g) (hz : VanishesOnShells g) (hp : Pair σ η)
    (hs : SliceFormulas g σ η) (hl : LimitWeight η h) :
    penalty g σ ≤ ∫ x, mix g h x ∂(away η) := by
  obtain ⟨u, hu, ht⟩ := hl.approx
  exact lift_of_ae_limit hg hz hp hs hu ht

namespace LimitWeight

theorem aestronglyMeasurable (hl : LimitWeight η h) : AEStronglyMeasurable h η := by
  obtain ⟨u, hu, ht⟩ := hl.approx
  exact GeneralWeight.aestronglyMeasurable_of_ae_limit hu ht

/-- At a positive mass atom the almost everywhere convergence determines the value. -/
theorem zero (hl : LimitWeight η h) (hη : η {0} ≠ 0) : h 0 = 1 := by
  obtain ⟨u, hu, ht⟩ := hl.approx
  have h0 : Tendsto (fun n => u n 0) atTop (𝓝 (h 0)) := by
    by_contra hbad
    exact hη (measure_mono_null (Set.singleton_subset_iff.mpr hbad) (ae_iff.mp ht))
  simp_rw [fun n => (hu n).zero] at h0
  exact tendsto_nhds_unique h0 tendsto_const_nhds

theorem norm_le (hl : LimitWeight η h) (x : V) : ‖h x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (hl.bounds x).1]
  exact (hl.bounds x).2

theorem one_sub_bounds (hl : LimitWeight η h) (x : V) : 1 - h x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (hl.bounds x).2, sub_le_self _ (hl.bounds x).1⟩

theorem kernel_bounds (hl : LimitWeight η h) (x : V) :
    kernel h x ∈ Set.Icc (-(1 / 3 : ℝ)) 1 := by
  unfold kernel
  constructor <;> linarith [(hl.bounds x).1, (hl.bounds x).2]

theorem mix_int (hl : LimitWeight η h) (hs : SliceFormulas g σ η) : Integrable (mix g h) η := by
  obtain ⟨u, hu, ht⟩ := hl.approx
  exact mix_int_of_ae_limit hs hu ht

theorem mix_int_away (hl : LimitWeight η h) (hs : SliceFormulas g σ η) :
    Integrable (mix g h) (away η) :=
  (hl.mix_int hs).mono_measure Measure.restrict_le_self

theorem integrableOn_compact [IsLocallyFiniteMeasure η] (hl : LimitWeight η h)
    {s : Set V} (hs : IsCompact s) : IntegrableOn h s η :=
  IntegrableOn.of_bound hs.measure_lt_top hl.aestronglyMeasurable.restrict 1
    (ae_of_all _ hl.norm_le)

theorem integrable_mul (hl : LimitWeight η h) (hw : Integrable w η) :
    Integrable (fun x => w x * h x) η :=
  hw.mul_bdd hl.aestronglyMeasurable (ae_of_all _ hl.norm_le)

theorem product_compact (_hl : LimitWeight η h) (hw : Window β w) :
    HasCompactSupport (fun x => w x * h x) :=
  hw.compact.mul_right

theorem cost_int [IsLocallyFiniteMeasure η] (hl : LimitWeight η h) (hw : Window β w) :
    Integrable (fun x => w x * h x) η :=
  hl.integrable_mul (hw.cont.integrable_of_hasCompactSupport hw.compact)

theorem cost_int_away [IsLocallyFiniteMeasure η] (hl : LimitWeight η h) (hw : Window β w) :
    Integrable (fun x => w x * h x) (away η) :=
  (hl.cost_int hw).mono_measure Measure.restrict_le_self

theorem product_bounds (hl : LimitWeight η h) (hw : Window β w) (x : V) :
    w x * h x ∈ Set.Icc (0 : ℝ) (w x) :=
  ⟨mul_nonneg (hw.nonneg x) (hl.bounds x).1, mul_le_of_le_one_right (hw.nonneg x) (hl.bounds x).2⟩

theorem cost_bounds [IsLocallyFiniteMeasure η] (hl : LimitWeight η h) (hw : Window β w) :
    cost w h η ∈ Set.Icc (0 : ℝ) (∫ x, w x ∂η) :=
  ⟨integral_nonneg fun x => (hl.product_bounds hw x).1,
    integral_mono (hl.cost_int hw) (hw.cont.integrable_of_hasCompactSupport hw.compact)
      fun x => (hl.product_bounds hw x).2⟩

end LimitWeight

end Annular
