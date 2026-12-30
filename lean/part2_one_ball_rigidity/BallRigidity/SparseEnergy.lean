-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.GridRecurrence
public import BallRigidity.SupportRecurrence
public import BallRigidity.ExceptionalScale
public import BallRigidity.ExceptionalSlab

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Both exceptional-set criteria after Theorem 3. The radius and energy
threshold can be chosen before the configuration. The normal in SupportedAt
may depend on the exceptional occurrence. -/
def ExceptionalLaw (e r : ℝ) : Prop :=
  (∀ f : ℝ → ℝ, Tendsto (fun s : ℝ => f s / s^4) atTop (𝓝 0) →
    ∃ S : ℝ, r+1 ≤ S ∧ EnergyLaw (fun X => SparseAt X (e/2) S (f S))) ∧
  (∀ H : ℝ → ℝ, Tendsto (fun s : ℝ => H s / s) atTop (𝓝 0) →
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ < R →
      EnergyLaw (fun X => SupportedAt X (e/2) R H))

theorem exceptional_law {e r : ℝ} (hr : 0 < r) (hl : RecurringLaw e r) :
    ExceptionalLaw e r := by
  have hr1 : 0 < r+1 := by linarith
  constructor
  · intro f hf
    obtain ⟨N,hn,hN⟩ := sparse_scale hr1 hf
    let S := 5*(r+1)*(N:ℝ)
    have hs : r+1 ≤ S := by
      have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
      exact le_trans (show r+1 ≤ 5*(r+1) by linarith)
        (le_mul_of_one_le_right (by positivity) hn')
    obtain ⟨a,ha,h⟩ := hl S hs
    exact ⟨S,hs,a,ha,fun X hd hX => h X hd (sparse_recurrence hn hr1 hX hN)⟩
  · intro H hH
    obtain ⟨T,hT,ht⟩ := support_scale hr1 hH
    obtain ⟨a,ha,h⟩ := hl (T+2*(r+1)) (by linarith)
    exact ⟨16*T,by linarith,fun R hR => ⟨a,ha,fun X hd hX => h X hd
      (support_recurrence hr1 hT hR ht hX)⟩⟩

theorem exceptional_energy (hk : DLMK_Kissing24) :
    ∃ e r : ℝ, 0 < e ∧ e ≤ 1 ∧ 0 < r ∧ LocalLaw e ∧ OneBall e r ∧
      RecurringLaw e r ∧ ExceptionalLaw e r := by
  obtain ⟨e,r,he,he1,hr,hl,hb,hs⟩ := recurring_balls hk
  exact ⟨e,r,he,he1,hr,hl,hb,hs,exceptional_law hr hs⟩

end BallRigidity
