-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Window
public import Annular.LimitWeights
public import Annular.RowFacts

/-!
# The low-frequency term and the signed energy bound
Version 1.00. All constants are fixed before the configuration or the admissible
weight. The radius parameter r denotes a squared frequency.
-/

@[expose] public section
noncomputable section
namespace Annular

open MeasureTheory Real Filter FourierGaps
open scoped Topology Classical ENNReal

def lowSet (r : ℝ) : Set V := {x | ‖x‖ ^ 2 ≤ r}
def lowMass (η : Measure V) (r : ℝ) := (away η).real (lowSet r)

lemma low_compact (r : ℝ) : IsCompact (lowSet r) := by
  refine (isCompact_closedBall (0 : V) (√r)).of_isClosed_subset
    (isClosed_le (continuous_norm.pow 2) continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Real.le_sqrt (norm_nonneg x) ((sq_nonneg _).trans hx) |>.mpr hx

lemma low_int (η : Measure V) [IsLocallyFiniteMeasure η] (r : ℝ) :
    Integrable (fun x : V => if ‖x‖ ^ 2 ≤ r then (2 : ℝ) else 0) (away η) := by
  unfold away
  have hc := low_compact r
  exact (integrable_indicator_iff hc.measurableSet).mpr
    (integrableOn_const hc.measure_lt_top.ne)

lemma low_identity (η : Measure V) (r : ℝ) :
    (∫ x : V, if ‖x‖ ^ 2 ≤ r then (2 : ℝ) else 0 ∂away η) = 2 * lowMass η r := by
  change (∫ x, (lowSet r).indicator (fun _ => (2 : ℝ)) x ∂away η) = _
  rw [integral_indicator (low_compact r).measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
  rfl

lemma integral_cost_away {β : ℝ} {w h : V → ℝ} (hw : Window β w) (η : Measure V) (hh : LimitWeight η h) [IsLocallyFiniteMeasure η] :
    (∫ x, w x * h x ∂away η) ≤ cost w h η := by
  exact integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun x => mul_nonneg (hw.nonneg x) (hh.bounds x).1)
    (hh.cost_int hw)

/-- Integrate the pointwise comparison, then apply the lift to the mixed term. -/
theorem integrated_residual {g : Profiles} (hg : Magic g) (hz : VanishesOnShells g)
    {σ η : Measure V} [IsLocallyFiniteMeasure η] (hp : Pair σ η)
    (hs : SliceFormulas g σ η) {β r : ℝ} {w h k : V → ℝ} (hw : Window β w)
    (hh : LimitWeight η h) (hi : Integrable k (away η))
    (hk : ∀ x : V, 15 * mix g h x - 15 * (w x * h x) +
      (if ‖x‖^2 ≤ r then 2 else 0) ≤ k x) :
    15 * penalty g σ + 2 * lowMass η r - 15 * cost w h η ≤ ∫ x, k x ∂away η := by
  have h1 : Integrable (fun x => 15 * mix g h x) (away η) :=
    (hh.mix_int_away hs).const_mul _
  have h2 : Integrable (fun x => 15 * (w x * h x)) (away η) :=
    (hh.cost_int_away hw).const_mul _
  have h3 : Integrable (fun x => 15 * mix g h x - 15 * (w x * h x)) (away η) := h1.sub h2
  have h := integral_mono (h3.add (low_int η r)) hi hk
  simp only [Pi.add_apply] at h
  rw [integral_add h3 (low_int η r), integral_sub h1 h2, integral_const_mul,
    integral_const_mul, low_identity] at h
  linarith only [h, integral_cost_away hw η hh, lift_limit hg hz hp hs hh]

/-- Absorb the small error by a fixed positive multiple of the signed estimate. -/
theorem combine {D c C : ℝ} (hD : 0 < D) (hc : 0 < c) (hC : 0 < C) :
    ∃ ε d M : ℝ, 0 < ε ∧ 0 < d ∧ 0 < M ∧
      ∀ b S p B q Δ : ℝ, 0 ≤ b → 0 ≤ S → 0 ≤ p → 0 ≤ B →
      b ≤ D * (B + p) → c * S - C * b ≤ Δ →
      15 * p + 2 * B - 15 * q ≤ 2 * Δ + 2 * ε * (b + S) →
      d * (b + S + p) - M * q ≤ Δ := by
  let α := 1 / (D + 1)
  let l₀ := α / (2 * (C + 1))
  let ε := min (α / 4) (l₀ * c / 2)
  have ha : 0 < α := by unfold α; positivity
  have hl : 0 < l₀ := by unfold l₀; positivity
  have he : 0 < ε := lt_min (by positivity) (by positivity)
  have ha1 : α * (D + 1) = 1 := div_mul_cancel₀ _ (by positivity)
  have hl1 : l₀ * (2 * (C + 1)) = α := div_mul_cancel₀ _ (by positivity)
  refine ⟨ε, ε / (1 + l₀), (15 / 2) / (1 + l₀), he, by positivity, by positivity, ?_⟩
  intro b S p B q Δ hb hs hp hB hd hsign hΔ
  have hbp : α * (b + p) ≤ B + p := by
    calc
      _ ≤ α * ((D + 1) * (B + p)) := mul_le_mul_of_nonneg_left (by linarith) ha.le
      _ = _ := by rw [← mul_assoc, ha1, one_mul]
  have hb' : (2 * ε + l₀ * C) * b ≤ α * b :=
    mul_le_mul_of_nonneg_right (by linarith only [hl1, hl,
      show ε ≤ α / 4 from min_le_left _ _]) hb
  have hs' : 2 * ε * S ≤ l₀ * c * S :=
    mul_le_mul_of_nonneg_right (by linarith only [show ε ≤ l₀ * c / 2 from min_le_right _ _]) hs
  have hp' : ε * p ≤ α * p :=
    mul_le_mul_of_nonneg_right (by linarith only [ha, show ε ≤ α / 4 from min_le_left _ _]) hp
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_le_iff₀ (by positivity)]
  linarith only [hΔ, hp, hb', hs', hp', hbp, mul_le_mul_of_nonneg_left hsign hl.le]

end Annular
