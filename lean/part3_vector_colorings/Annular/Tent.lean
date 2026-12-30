-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Weights
public import Annular.TentCyclic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A continuous weight with open zeros

Use one common uniform shift for all the arguments of a finite Gram test.
Only the initial part of each unit interval carries a label. Averaging the
products of these indicators interpolates the cyclic weight by tents.
-/

@[expose] public section
noncomputable section

namespace Annular
namespace Tent

open MeasureTheory Set Filter Topology
open scoped ComplexOrder

def width : ℝ := 99 / 100

theorem width_pos : 0 < width := by norm_num [width]

theorem width_lt_one : width < 1 := by norm_num [width]

/-- The indicator of the active part of each unit interval. -/
def active (x : ℝ) : ℝ := if Int.fract x < width then 1 else 0

theorem active_periodic : Function.Periodic active 1 := by
  intro t
  simp [active]

theorem active_bounds (x : ℝ) : active x ∈ Icc (0 : ℝ) 1 := by
  unfold active
  split <;> simp

theorem measurable_active : Measurable active :=
  Measurable.ite (measurableSet_lt measurable_fract measurable_const)
    measurable_const measurable_const

theorem active_integrable (x a b : ℝ) :
    IntervalIntegrable (fun t => active (t + x)) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    (measurable_active.comp (measurable_id.add_const x)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (active_bounds (t + x)).1] using
      (active_bounds (t + x)).2

theorem shift_periodic {f : ℝ → ℝ} (hf : Function.Periodic f 1) (x : ℝ) :
    (∫ t in (0 : ℝ)..1, f (t + x)) = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ)]
  simpa only [zero_add] using hf.intervalIntegral_add_eq x 0

theorem active_integral : (∫ t in (0 : ℝ)..1, active t) = width := by
  have hi : ∀ a b, IntervalIntegrable active volume a b := by
    intro a b
    simpa using active_integrable 0 a b
  have first : (∫ t in (0 : ℝ)..width, active t) = ∫ _t in (0 : ℝ)..width, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le width_pos.le ?_
    intro t ht
    have hf : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1.le, ht.2.trans width_lt_one⟩
    simp [active, hf, ht.2]
  have last : (∫ t in width..1, active t) = ∫ _t in width..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le width_lt_one.le ?_
    intro t ht
    have hf : Int.fract t = t := Int.fract_eq_self.mpr ⟨(width_pos.trans ht.1).le, ht.2⟩
    simp [active, hf, not_lt.mpr ht.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 width) (hi width 1),
    first, last]
  simp

theorem shifted_active_integral (x : ℝ) :
    (∫ t in (0 : ℝ)..1, active (t + x)) = width :=
  (shift_periodic active_periodic x).trans active_integral

/-- The pair contributes only when both points have active labels. -/
def sample (x y : ℝ) : ℝ := active x * active y * height (⌊x⌋ - ⌊y⌋)

theorem sample_bounds (x y : ℝ) : sample x y ∈ Icc (0 : ℝ) (active y) := by
  obtain ⟨hn, hu⟩ := height_bounds (⌊x⌋ - ⌊y⌋)
  unfold sample active
  split <;> split <;> simp [hn, hu]

theorem sample_norm (x y : ℝ) : ‖sample x y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sample_bounds x y).1]
  exact (sample_bounds x y).2.trans (active_bounds y).2

theorem sample_swap (x y : ℝ) : sample x y = sample y x := by
  unfold sample
  rw [mul_comm (active x), ← neg_sub ⌊x⌋ ⌊y⌋, height_neg]

theorem sample_self (x : ℝ) : sample x x = active x := by
  simp only [sample, sub_self, height_zero, mul_one]
  unfold active
  split <;> simp

theorem measurable_sample {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun t => sample (f t) (g t) :=
  ((measurable_active.comp hf).mul (measurable_active.comp hg)).mul
    ((measurable_of_countable height).comp (hf.floor.sub hg.floor))

theorem sample_integrable (x y : ℝ) :
    IntervalIntegrable (fun t => sample (t + x) (t + y)) volume 0 1 := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    (measurable_sample (measurable_id.add_const x)
      (measurable_id.add_const y)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simpa using sample_norm (t + x) (t + y)

/-- Normalized overlap of the active intervals, weighted by label difference. -/
def tent (x : ℝ) : ℝ := (∫ t in (0 : ℝ)..1, sample (t + x) t) / width

theorem sample_periodic (s : ℝ) : Function.Periodic (fun t => sample (t + s) t) 1 := by
  intro t
  dsimp
  rw [add_right_comm t 1 s]
  simp only [sample, active_periodic _, Int.floor_add_one, add_sub_add_right_eq_sub]

/-- The common shift average depends only on the difference. -/
theorem tent_sub (x y : ℝ) :
    tent (x - y) = (∫ t in (0 : ℝ)..1, sample (t + x) (t + y)) / width := by
  unfold tent
  rw [← shift_periodic (sample_periodic (x - y)) y]
  simp

theorem tent_zero : tent 0 = 1 := by
  simp [tent, sample_self, active_integral, width_pos.ne']

theorem tent_neg (x : ℝ) : tent (-x) = tent x := by
  rw [← zero_sub x, tent_sub, tent]
  simp only [add_zero]
  simp_rw [sample_swap _ (_ + x)]

theorem tent_bounds (x : ℝ) : tent x ∈ Icc (0 : ℝ) 1 := by
  have hi : IntervalIntegrable (fun t => sample (t + x) t) volume 0 1 := by
    simpa using sample_integrable x 0
  have ha : IntervalIntegrable active volume 0 1 := by
    simpa using active_integrable 0 0 1
  constructor
  · exact div_nonneg (intervalIntegral.integral_nonneg_of_forall zero_le_one
      fun t => (sample_bounds (t + x) t).1) width_pos.le
  · apply (div_le_iff₀ width_pos).mpr
    rw [one_mul, ← active_integral]
    exact intervalIntegral.integral_mono_on zero_le_one hi ha fun t _ =>
      (sample_bounds (t + x) t).2

/-- Away from the two endpoints in each cell the sample is locally constant. -/
theorem sample_locally_constant {a : ℝ} (b : ℝ)
    (ha : a ≠ (⌊a⌋ : ℝ)) (hw : a ≠ (⌊a⌋ : ℝ) + width) :
    (fun x => sample x b) =ᶠ[𝓝 a] fun _ => sample a b := by
  have hf : ∀ᶠ x in 𝓝 a, ⌊x⌋ = ⌊a⌋ := by
    filter_upwards [Ioo_mem_nhds ((Int.floor_le a).lt_of_ne ha.symm)
      (Int.lt_floor_add_one a)] with x hx
    exact Int.floor_eq_iff.mpr ⟨hx.1.le, hx.2⟩
  have hs : ∀ᶠ x in 𝓝 a, x < (⌊a⌋ : ℝ) + width ↔ a < (⌊a⌋ : ℝ) + width := by
    rcases lt_or_gt_of_ne hw with h | h
    · filter_upwards [eventually_lt_nhds h] with x hx
      exact iff_of_true hx h
    · filter_upwards [lt_mem_nhds h] with x hx
      exact iff_of_false (not_lt.mpr hx.le) (not_lt.mpr h.le)
  filter_upwards [hf, hs] with x hx hx'
  simp only [sample, active, Int.fract, hx, sub_lt_iff_lt_add', hx']

theorem sample_ae_continuousAt (x : ℝ) :
    ∀ᵐ t : ℝ, ContinuousAt (fun s => sample (t + s) t) x := by
  have h : ∀ᵐ t : ℝ, ∀ z : ℤ, t + x ≠ (z : ℝ) ∧ t + x ≠ (z : ℝ) + width := by
    refine ae_all_iff.mpr fun z => ?_
    filter_upwards [volume.ae_ne ((z : ℝ) - x), volume.ae_ne ((z : ℝ) + width - x)]
      with t ht ht'
    exact ⟨fun he => ht (eq_sub_of_add_eq he), fun he => ht' (eq_sub_of_add_eq he)⟩
  filter_upwards [h] with t ht
  obtain ⟨ha, hw⟩ := ht ⌊t + x⌋
  have htend : Tendsto (fun s => t + s) (𝓝 x) (𝓝 (t + x)) :=
    (continuous_const.add continuous_id).continuousAt
  exact continuousAt_const.congr_of_eventuallyEq
    ((sample_locally_constant t ha hw).comp_tendsto htend)

/-- For each fixed argument almost every shift avoids the endpoints. -/
theorem continuous_tent : Continuous tent := by
  unfold tent
  apply Continuous.div_const
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun s t => sample (t + s) t) (bound := fun _ => (1 : ℝ))
    ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun s =>
      (measurable_sample (measurable_id.add_const s) measurable_id).aestronglyMeasurable
  · exact Eventually.of_forall fun s => Eventually.of_forall fun t _ => sample_norm (t + s) t
  · exact (sample_ae_continuousAt x).mono fun _ ht _ => ht

/-- If both points are active, their labels cannot differ from the nearby
integer by even one step. -/
theorem labels_eq {x t : ℝ} {z : ℤ} (hx : |x - (z : ℝ)| < 1 / 100)
    (ha : Int.fract (t + x) < width) (hb : Int.fract t < width) :
    ⌊t + x⌋ - ⌊t⌋ = z := by
  have h : -1 < (⌊t + x⌋ : ℝ) - (⌊t⌋ : ℝ) - z ∧
      (⌊t + x⌋ : ℝ) - (⌊t⌋ : ℝ) - z < 1 := by
    unfold Int.fract width at ha hb
    obtain ⟨hl, hu⟩ := abs_lt.mp hx
    constructor <;> linarith [Int.floor_le t, Int.floor_le (t + x)]
  have hi : -1 < ⌊t + x⌋ - ⌊t⌋ - z ∧ ⌊t + x⌋ - ⌊t⌋ - z < 1 := by
    exact_mod_cast h
  omega

theorem tent_vanishes (z : ℤ) (hz : z % 13 ∈ ([1, 2, 4, 9, 11, 12] : List ℤ))
    {x : ℝ} (hx : |x - (z : ℝ)| < 1 / 100) : tent x = 0 := by
  have h : ∀ t, sample (t + x) t = 0 := by
    intro t
    unfold sample active
    split
    · rename_i ha
      split
      · rename_i hb
        rw [labels_eq hx ha hb, height_vanishes z hz, mul_zero]
      · simp
    · simp
  simp [tent, h]

/-- In the constant part of the Gram certificate, replace each indicator
by its difference from its mean. The integral then decreases by `width / 4`,
and each sample matrix remains positive semidefinite. -/
def centered (x y : ℝ) : ℝ :=
  sample x y - (1 / 4) * active x - (1 / 4) * active y + width / 4

theorem centered_integrable (x y : ℝ) :
    IntervalIntegrable (fun t => centered (t + x) (t + y)) volume 0 1 :=
  (((sample_integrable x y).sub ((active_integrable x 0 1).const_mul _)).sub
    ((active_integrable y 0 1).const_mul _)).add intervalIntegrable_const

theorem centered_integral (x y : ℝ) :
    (4 * tent (x - y) - 1) / 3 =
      4 / (3 * width) * ∫ t in (0 : ℝ)..1, centered (t + x) (t + y) := by
  have hi := sample_integrable x y
  have hx := (active_integrable x 0 1).const_mul (1 / 4)
  have hy := (active_integrable y 0 1).const_mul (1 / 4)
  unfold centered
  rw [tent_sub, intervalIntegral.integral_add ((hi.sub hx).sub hy) intervalIntegrable_const,
    intervalIntegral.integral_sub (hi.sub hx) hy, intervalIntegral.integral_sub hi hx,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    shifted_active_integral, shifted_active_integral, intervalIntegral.integral_const,
    smul_eq_mul]
  unfold width
  ring

open Matrix

variable {ι : Type} [Fintype ι]

theorem centered_psd (p : ι → ℝ) :
    (Matrix.of fun i j => centered (p i) (p j)).PosSemidef := by
  classical
  let D := Matrix.diagonal fun i => active (p i)
  let A := Matrix.of fun i j => height (⌊p i⌋ - ⌊p j⌋) - 25 / 99
  let v := fun i => active (p i) - width
  have hA : A.PosSemidef := height_psd (fun i => ⌊p i⌋)
  have h : (Matrix.of fun i j => centered (p i) (p j)) =
      Dᴴ * A * D + (25 / 99 : ℝ) • (Matrix.of fun i j => v i * v j) := by
    ext i j
    simp [D, A, v, Matrix.mul_diagonal, Matrix.diagonal_mul, centered, sample, width]
    ring
  rw [h]
  exact (hA.conjTranspose_mul_mul_same D).add ((outer_psd v).smul (by norm_num))

/-- The entrywise average is positive semidefinite by integrating each
finite quadratic form. -/
theorem integral_psd (M : ℝ → Matrix ι ι ℝ)
    (hi : ∀ i j, IntervalIntegrable (fun t => M t i j) volume 0 1)
    (hp : ∀ t, (M t).PosSemidef) :
    (Matrix.of fun i j => ∫ t in (0 : ℝ)..1, M t i j).PosSemidef := by
  let B := Matrix.of fun i j => ∫ t in (0 : ℝ)..1, M t i j
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.IsHermitian.ext ?_, ?_⟩
  · intro i j
    rw [star_trivial, Matrix.of_apply, Matrix.of_apply]
    exact intervalIntegral.integral_congr fun t _ => by
      simpa using (hp t).isHermitian.apply i j
  intro v
  have hterm (i j : ι) : IntervalIntegrable (fun t => M t i j * v j) volume 0 1 :=
    (hi i j).mul_const _
  have hrow (i : ι) : IntervalIntegrable (fun t => (M t *ᵥ v) i) volume 0 1 := by
    have he : (fun t => (M t *ᵥ v) i) = ∑ j, fun t => M t i j * v j := by
      funext t
      simp only [mulVec, dotProduct, Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum Finset.univ fun j _ => hterm i j
  have hvec (i : ι) : (∫ t in (0 : ℝ)..1, (M t *ᵥ v) i) = (B *ᵥ v) i := by
    simp only [mulVec, dotProduct, B, Matrix.of_apply]
    rw [intervalIntegral.integral_finsetSum (f := fun j t => M t i j * v j)
      (fun j _ => hterm i j)]
    simp_rw [intervalIntegral.integral_mul_const]
  have hform : (∫ t in (0 : ℝ)..1, star v ⬝ᵥ (M t *ᵥ v)) = star v ⬝ᵥ (B *ᵥ v) := by
    unfold dotProduct
    rw [intervalIntegral.integral_finsetSum (f := fun i t => star v i * (M t *ᵥ v) i)
      (fun i _ => (hrow i).const_mul _)]
    simp_rw [intervalIntegral.integral_const_mul, hvec]
  change 0 ≤ star v ⬝ᵥ (B *ᵥ v)
  rw [← hform]
  exact intervalIntegral.integral_nonneg_of_forall zero_le_one
    fun t => (hp t).dotProduct_mulVec_nonneg v

theorem tent_psd (p : ι → ℝ) :
    (Matrix.of fun i j => (4 * tent (p i - p j) - 1) / 3).PosSemidef := by
  let M := fun t : ℝ => Matrix.of fun i j => centered (t + p i) (t + p j)
  have hp := integral_psd M (fun i j => centered_integrable (p i) (p j))
    (fun t => centered_psd (fun i => t + p i))
  have h : (Matrix.of fun i j => (4 * tent (p i - p j) - 1) / 3) =
      (4 / (3 * width)) • (Matrix.of fun i j => ∫ t in (0 : ℝ)..1, M t i j) := by
    ext i j
    exact centered_integral (p i) (p j)
  rw [h]
  exact hp.smul (by unfold width; norm_num)

/-- Pull the scalar weight back along the scaled first coordinate. -/
def weight (x : V) : ℝ := tent (1300 * x 0)

theorem weight_admissible : Admissible weight where
  cont := continuous_tent.comp (continuous_const.mul (PiLp.continuous_apply _ _ 0))
  zero := by simp [weight, tent_zero]
  even x := by simp [weight, tent_neg]
  bounds x := tent_bounds _
  pd := by
    intro ι _ p
    have h := tent_psd (fun i => 1300 * p i 0)
    simpa only [kernel, weight, PiLp.sub_apply, mul_sub] using h

end Tent

/-- An admissible weight with open zeros at all the prescribed residue classes. -/
theorem tent_exists : ∃ h : V → ℝ, Admissible h ∧
    (∀ z : ℤ, z % 13 ∈ ([1, 2, 4, 9, 11, 12] : List ℤ) →
      ∀ x : V, |1300 * x 0 - (z : ℝ)| < 1 / 100 → h x = 0) := by
  exact ⟨Tent.weight, Tent.weight_admissible, fun z hz _ hx => Tent.tent_vanishes z hz hx⟩

end Annular
