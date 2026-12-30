-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.LineLimit
public import Projected.RowReduction
public import Projected.Companion
public import FourierGaps.HermiteEquality

/-!
# Passing from the geometric limits to the comparisons
Version 1.10. The geometric reductions are explicit premises of the intermediate results below.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality Filter
open scoped InnerProductSpace Topology

/-- A single lattice with reciprocal covolume at most one half, with no repetitions. -/
def Single (X : Config) : Prop :=
  Function.Injective X.pos ∧ ∃ (b : Basis4) (p : E4),
    LinearIndependent ℝ b ∧ vol4 b ≤ 1/2 ∧ Set.range X.pos = (fun x => p + x) '' dual4 b

theorem Single.rigid {X : Config} (h : Single X) (hg : X.UnitGap) : X.Rigid := by
  obtain ⟨hinj, b, p, hi, hv, he⟩ := h
  have hm : MinLength (orbit4 b) 1 := by
    refine ⟨zero_lt_one, ?_⟩
    rintro _ ⟨n,rfl⟩ hn
    apply gap_minimum hg hn
    intro i j
    have hp (a : X.Site) : X.pos a ∈ (fun x => p+x) '' dual4 b := he ▸ Set.mem_range_self a
    obtain ⟨x,hx,hxi⟩ := hp i
    obtain ⟨y,hy,hyj⟩ := hp j
    change p+x = X.pos i at hxi
    change p+y = X.pos j at hyj
    choose m hm using hx
    choose l hl using hy
    refine ⟨∑ k, (m k - l k) * n k, ?_⟩
    rw [← hxi, ← hyj, add_sub_add_left_eq_sub, real_inner_comm]
    simp only [latticeShift, inner_sum, real_inner_smul_right, inner_sub_left, hm, hl,
      Int.cast_sum, Int.cast_mul, Int.cast_sub, mul_comm, mul_sub]
  exact rigid_of_dual hinj hi hm hv he

/-- Limit statement before invoking rigidity. The approximants need no unit gap. -/
def Limiting (family : ℕ → Config → Prop) (target : Config → Prop) : Prop :=
  ∀ (n : ℕ → ℕ) (X : ℕ → Config) (t : ℕ → E4) (Z : Config),
    Tendsto n atTop atTop → (∀ k, X k ∈ competitors (family (n k))) →
    Config.Vague (fun k => (X k).translate (t k)) Z →
    Z.TranslationBounded → Z.UnitGap → target Z

theorem Limiting.gap {family : ℕ → Config → Prop} {target : Config → Prop}
    (h : Limiting family target)
    (classify : ∀ Z : Config, Z.TranslationBounded → Z.UnitGap → target Z → Z.Rigid) :
    GapLimits (fun k => competitors (family k)) :=
  fun n X t Z hn hx hv ht hg => classify Z ht hg (h n X t Z hn hx hv ht hg)

theorem stable_at_some_step {family : ℕ → Config → Prop}
    (h : GapLimits (fun k => competitors (family k))) :
    ∃ k : ℕ, Stable (competitors (family k)) := by
  obtain ⟨k, a, ha, hs⟩ := stable_tail gap_reduction (C := fun k => competitors (family k))
    (fun _ _ hx => hx.1) h
  exact ⟨k, a, step k, ha, step_pos k, hs k le_rfl⟩

theorem gap_union {P Q : ℕ → Config → Prop}
    (hp : GapLimits (fun k => competitors (P k)))
    (hq : GapLimits (fun k => competitors (Q k))) :
    GapLimits (fun k => competitors (fun X => P k X ∨ Q k X)) := by
  intro n X t Z hn hx hv ht hg
  by_cases h : ∃ᶠ k in atTop, P (n k) (X k)
  · obtain ⟨s, hs, hP⟩ := extraction_of_frequently_atTop h
    exact hp (n ∘ s) (X ∘ s) (t ∘ s) Z (hn.comp hs.tendsto_atTop)
      (fun k => ⟨(hx (s k)).1, hP k⟩) (hv.comp hs.tendsto_atTop) ht hg
  · have hnot : ∀ᶠ k in atTop, ¬ P (n k) (X k) := not_not.mp h
    obtain ⟨s, hs, hQ⟩ := extraction_of_frequently_atTop hnot.frequently
    exact hq (n ∘ s) (X ∘ s) (t ∘ s) Z (hn.comp hs.tendsto_atTop)
      (fun k => ⟨(hx (s k)).1, (hx (s k)).2.resolve_left (hQ k)⟩)
      (hv.comp hs.tendsto_atTop) ht hg

def LineStep : Prop :=
  ∀ Z : Config, Z.TranslationBounded → Z.UnitGap → Lines threshold Z → Single Z

def PlaneStep : Prop :=
  Limiting (fun n => Planes false (step n)) Single

def FixedStep : Prop :=
  ∀ C η : ℝ, 0 < η → η < 2 → Limiting (fun _ => FixedRows C η)
    (fun Z => Single Z ∨ ∃ u, 0 < u ∧ u ≤ 2 - η ∧ AffineRows Z u)

def VariableStep : Prop :=
  Limiting (fun _ => VariableRows) (fun Z => AffineRows Z 1)

def ExtendedStep : Prop :=
  Limiting (fun n => Planes true (step n)) (fun Z => Single Z ∨ Lines 1 Z)

theorem lines_limiting (B : ℝ) :
    Limiting (fun k => Lines (B + step k)) (Lines B) :=
  fun _ _ _ _ hn hx hv _ hg => lines_limit hn (fun k => (hx k).2) hv hg

/-- The two branches have one common positive margin and one pair of uniform bounds. -/
theorem comparison_one_of_steps (lines : LineStep) (planes : PlaneStep) : MainOne := by
  have h₁ := (lines_limiting threshold).gap
    (fun Z ht hg hl => (lines Z ht hg hl).rigid hg)
  have h₂ := Limiting.gap planes (fun _ _ hg h => h.rigid hg)
  obtain ⟨k, hk⟩ := stable_at_some_step (gap_union h₁ h₂)
  exact ⟨step k, step_pos k, hk⟩

/-- The row bounds for fixed radii and slack are independent of the row data.
The parameters in the variable-step branch are absolute. -/
theorem comparison_two_of_steps (fixed : FixedStep) (variableRows : VariableStep) : MainTwo := by
  constructor
  · intro C η hη hη'
    have h := (fixed C η hη hη').gap (by
      intro Z ht hg hx
      rcases hx with h | ⟨u, hu, hub, hr⟩
      · exact h.rigid hg
      · exact hr.rigid hu (by linarith) ht hg)
    exact (stable_at_some_step h).choose_spec
  · have h := Limiting.gap variableRows
      (fun _ ht hg hr => hr.rigid zero_lt_one (by norm_num) ht hg)
    exact (stable_at_some_step h).choose_spec

theorem one_le_threshold : 1 ≤ threshold := by
  have h : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  unfold threshold
  linarith

/-- The extra alternatives affect only lattice-indexed planes. -/
theorem comparison_three_of_steps (lines : LineStep) (ext : ExtendedStep) : MainThree := by
  have h := Limiting.gap ext (by
    intro Z ht hg hx
    rcases hx with h | ⟨b, hi, hc, hb⟩
    · exact h.rigid hg
    · exact (lines Z ht hg ⟨b, hi, hc.trans one_le_threshold, hb⟩).rigid hg)
  obtain ⟨k, hk⟩ := stable_at_some_step h
  exact ⟨step k, step_pos k, hk⟩

end Projected
