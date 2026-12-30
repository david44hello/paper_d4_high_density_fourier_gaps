-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Passage
public import FourierGaps.ReductionOnly

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-!
# Fixed recurrence and Gaussian energy

Use the constant class in the gap reduction. The recurrence centers stay
in a fixed compact set after arbitrary translations of the configurations.
-/

theorem energy_of_limits (P : Config → Prop)
    (h : ∀ (X : ℕ → Config) (t : ℕ → E4) (Y : Config),
      (∀ n, P (X n)) → Config.Vague (fun n => (X n).translate (t n)) Y →
      Y.TranslationBounded → Y.UnitGap → Y.Rigid) : EnergyLaw P := by
  let C : ℕ → Set Config := fun _ => {X | X.HalfDensity ∧ P X}
  have hg : GapLimits C := fun _ X t Y _ hX => h X t Y (fun n => (hX n).2)
  obtain ⟨n, a, ha, hc⟩ := gap_reduction C (fun _ _ hx => hx.1) hg
  exact ⟨a, ha, fun X hd hp => hc n le_rfl X ⟨hd,hp⟩⟩

theorem recurring_centers {S r : ℝ} (t : ℕ → E4) (P : ℕ → E4 → Prop)
    (h : ∀ n, Recurs S (r+1) (P n)) :
    ∃ (s : ℕ → ℕ) (x : E4) (z : ℕ → E4), StrictMono s ∧ (∀ n, P n (z n)) ∧
      ∀ᶠ n in atTop, dist x (z (s n) + t (s n)) < 1/2 := by
  choose z hz hp using fun n => h n (-t n)
  have hb (n : ℕ) : z n + t n ∈ Metric.closedBall (0 : E4) (S - (r+1)) := by
    rw [Metric.mem_closedBall, dist_zero_right, ← sub_neg_eq_add, ← dist_eq_norm]
    linarith [hz n]
  obtain ⟨x, _, s, hs, ht⟩ := (isCompact_closedBall _ _).tendsto_subseq
    (x := fun n => z n + t n) hb
  refine ⟨s, x, z, hs, hp, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp ht (1/2) (by norm_num)] with n hn
  rw [dist_comm]
  exact hn

/-- Part III. No Fourier or uniform counting hypothesis is imposed on X. -/
theorem recurring_of_one_ball {e r : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (h : OneBall e r) : RecurringLaw e r := by
  intro S _
  apply energy_of_limits
  intro X t Y hX hv hb hu
  obtain ⟨s, x, z, hs, hz, ht⟩ :=
    recurring_centers (S := S) (r := r) t (fun n => Window (X n) (e/2) (r+1)) hX
  refine h Y hb hu ⟨x, window_limit (hv.comp hs.tendsto_atTop) (e := e/2)
    (by positivity) (by linarith) (by linarith) ?_⟩
  filter_upwards [ht] with n hn
  exact ((Window.translate_iff (X (s n)) (t (s n)) _ _ _).mpr (hz (s n))).weaken
    le_rfl (by linarith)

/-- Part IV, third assertion. Only pairs inside the test ball are constrained. -/
theorem recurring_of_one_sep {b R : ℝ} (hb : 0 < b) (h : OneSep b R)
    (S : ℝ) (_hS : R+1 ≤ S) :
    EnergyLaw (fun X => Recurs S (R+1) (SepWindow X (b/2) (R+1))) := by
  apply energy_of_limits
  intro X t Y hX hv htb hu
  obtain ⟨s, x, z, hs, hz, ht⟩ :=
    recurring_centers (S := S) (r := R) t (fun n => SepWindow (X n) (b/2) (R+1)) hX
  refine h Y htb hu ⟨x, sep_limit (hv.comp hs.tendsto_atTop) (b := b/2) (by linarith) ?_⟩
  filter_upwards [ht] with n hn
  exact ((SepWindow.translate_iff (X (s n)) (t (s n)) _ _ _).mpr (hz (s n))).weaken
    le_rfl (by linarith)

end BallRigidity
