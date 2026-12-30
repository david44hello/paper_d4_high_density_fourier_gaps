-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SampleWindow
public import BallRigidity.SampleResidual

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- The scale parameter separates polynomial losses from the main radius. -/
def unitScale (k : ℕ) : ℝ := (2:ℝ)^k
def bigScale (k : ℕ) : ℝ := (unitScale k)^64

theorem unitScale_one (k : ℕ) : 1 ≤ unitScale k := one_le_pow₀ (by norm_num)
theorem unitScale_pos (k : ℕ) : 0 < unitScale k := zero_lt_one.trans_le (unitScale_one k)
theorem bigScale_one (k : ℕ) : 1 ≤ bigScale k := one_le_pow₀ (unitScale_one k)
theorem bigScale_pos (k : ℕ) : 0 < bigScale k := zero_lt_one.trans_le (bigScale_one k)
theorem unitScale_top : Tendsto unitScale atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
theorem bigScale_top : Tendsto bigScale atTop atTop :=
  tendsto_atTop_mono (fun k => le_self_pow₀ (unitScale_one k) (by decide : 64 ≠ 0)) unitScale_top

/-- Labels retain multiplicity. Only the deep part must be matched bijectively. -/
structure Fixed (X : Config) (n : E4) where
  gap : X.UnitGap
  unit : ‖n‖ = 1
  label : X.Site → D4
  nearest : ∀ i, latticeDist (X.pos i) = ‖X.pos i - (label i).val‖
  unique : ∃ H : ℝ, ∀ i, H ≤ ⟪X.pos i,n⟫_ℝ → ∀ j, label j = label i → j = i
  covers : ∃ H : ℝ, ∀ x : D4, H ≤ ⟪x.val,n⟫_ℝ → ∃ i, label i = x

namespace Fixed
variable {X : Config} {n : E4} (D : Fixed X n)

def u (i : X.Site) := X.pos i - (D.label i).val
theorem u_le (i : X.Site) : ‖D.u i‖ ≤ 1 := (D.nearest i).symm.trans_le (lattice_le _)

def sample (F : Finset X.Site) (o : X.Site) : Sample X.Site where
  F := F
  z i := X.pos i - (D.label o).val
  l i := ⟨(D.label i).val - (D.label o).val, d4_sub_mem (D.label i).property (D.label o).property⟩

theorem sample_u (F : Finset X.Site) (o i : X.Site) :
    (D.sample F o).u i = D.u i := by
  change X.pos i - (D.label o).val - ((D.label i).val - (D.label o).val) = _
  rw [sub_sub_sub_cancel_right]
  rfl

def PointDecay (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ i : X.Site, bigScale k ≤ ⟪X.pos i,n⟫_ℝ →
    ‖D.u i‖ ≤ C / (unitScale k)^m

def BallDecay (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ (y : E4), 0 ≤ ⟪y,n⟫_ℝ →
    ∀ s : ℝ, bigScale k ≤ s → ∀ F : Finset X.Site, (∀ i ∈ F, ‖X.pos i-y‖ ≤ s) →
    (∑ i ∈ F, ‖D.u i‖^2) ≤ (C/(unitScale k)^m) * s^4

def WeightedDecay (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ (y : E4), 0 ≤ ⟪y,n⟫_ℝ →
    ∀ s : ℝ, bigScale k ≤ s → ∀ F : Finset X.Site,
    (∑ i ∈ F, ‖D.u i‖^2 * spatialWeight s (X.pos i-y)) ≤ C/(unitScale k)^m

def Flux : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ (y : E4), 0 ≤ ⟪y,n⟫_ℝ →
    ∀ R : ℝ, bigScale k ≤ R → ∀ L : ℝ, 0 ≤ L →
    (∀ i : X.Site, R ≤ ⟪X.pos i,n⟫_ℝ → ‖D.u i‖ ≤ L) →
    ∀ F : Finset X.Site, (∀ i ∈ F, ‖X.pos i-y‖ ≤ R) →
    (∑ i ∈ F, ‖D.u i‖^2) ≤ C*((unitScale k)^4 * L^2 + 1/(unitScale k)^270)*R^4

end Fixed

end BallRigidity
