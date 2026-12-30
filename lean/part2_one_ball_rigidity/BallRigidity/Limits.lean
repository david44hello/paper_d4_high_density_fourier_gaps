-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.ExactClosed
public import BallRigidity.GapLimit

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- The exact value of the supremal squared error, used only when finite.
This avoids a default real value for infinite 24th-neighbor distance. -/
def HasError (X : Config) (e : ℝ) : Prop :=
  Regular X e ∧ ∀ f : ℝ, f < e → ¬ Regular X f

def RatioBound : Prop :=
  ∀ (X : ℕ → Config) (e δ : ℕ → ℝ) (γ : ℝ),
    (∀ n, 0 < e n) → Tendsto e atTop (𝓝 0) →
    (∀ n, HasError (X n) (e n)) → (∀ n, 0 ≤ δ n) →
    (∀ n, Gap (X n) (δ n)) → Tendsto (fun n => δ n / e n) atTop (𝓝 γ) →
    1 / 12 ≤ γ

def HalfSpace (e : ℝ) : Prop :=
  ∀ X : Config, X.TranslationBounded → X.UnitGap → ∀ v : E4, ‖v‖ = 1 →
    (∀ i : X.Site, 0 < ⟪X.pos i, v⟫_ℝ → RegularAt X e i) → X.Rigid

theorem exact_error {X : Config} {a f : ℝ} (ha : Regular X a) (hf : ¬ Regular X f) :
    ∃ e, f < e ∧ e ≤ a ∧ HasError X e := by
  let S : Set ℝ := {e | Regular X e}
  have hS : S.Nonempty := ⟨a, ha⟩
  have hb : BddBelow S := ⟨f, fun x hx => le_of_not_gt fun h => hf (Regular.mono hx h.le)⟩
  have he : Regular X (sInf S) := by
    apply regular_closed
    intro y hy
    obtain ⟨x, hx, hx'⟩ := exists_lt_of_csInf_lt hS hy
    exact Regular.mono hx hx'.le
  exact ⟨sInf S, lt_of_not_ge (fun h => hf (he.mono h)), csInf_le hb ha,
    he, fun y hy h => hy.not_ge (csInf_le hb h)⟩

/-- Uniformize the sequential obstruction. It suffices to consider positive
errors since the comparison threshold is nonnegative. -/
theorem small_uniform (h : RatioBound) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ (X : Config) (δ : ℝ), 0 ≤ δ → Gap X δ →
      Regular X a → Regular X ((12+ε)*δ) := by
  by_contra! hn
  choose X δ hδ hg hr hf using fun n => hn (step n) (step_pos n)
  choose e hlow hu he using fun n => exact_error (hr n) (hf n)
  have hp (n : ℕ) : 0 < e n :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (hδ n)) (hlow n)
  have ht : Tendsto e atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds step_zero
      (fun n => (hp n).le) hu
  have hb (n : ℕ) : δ n / e n ∈ Set.Icc 0 (1/(12+ε)) := by
    refine ⟨div_nonneg (hδ n) (hp n).le, ?_⟩
    rw [div_le_div_iff₀ (hp n) (by positivity)]
    linarith only [hlow n]
  obtain ⟨γ, hγ, s, hs, hs'⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => δ n / e n) hb
  have hbound := h (X ∘ s) (e ∘ s) (δ ∘ s) γ (fun n => hp (s n))
    (ht.comp hs.tendsto_atTop) (fun n => he (s n)) (fun n => hδ (s n))
    (fun n => hg (s n)) hs'
  exact (one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<12)
    (show (12:ℝ) < 12+ε by linarith)).not_ge (hbound.trans hγ.2)

end BallRigidity
