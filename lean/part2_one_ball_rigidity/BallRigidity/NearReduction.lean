-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Basics
public import BallRigidity.GapShift
public import BallRigidity.RigidShell
public import FourierGaps.Reduction

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem sharp_small {e : ℝ} (hl : LocalLaw e) {s : ℝ} (hs : 0 < s) :
    Sharp (fun X => Regular X s ∧ X.TranslationBounded) := by
  intro c hc D hD
  obtain ⟨d, hd, hnear⟩ := hl.2.1 1 zero_lt_one
  obtain ⟨δ, X, hδ, hlt, hδ1, hlat, hr, hg, hbad⟩ :=
    hl.2.2 c hc (min (min D d) (min (s / 13) (1 / 2)))
      (lt_min (lt_min hD hd) (lt_min (by positivity) (by norm_num)))
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hδD, hδd⟩, hδs, hδhalf⟩ := hlt
  have hrs : Regular X s :=
    (hnear δ hδ hδd hδ1 X hr hg).mono (by linarith only [hδs])
  obtain ⟨N, hN⟩ := gap_window_bound
  have htb : X.TranslationBounded := by
    refine ⟨N, fun t => ?_⟩
    have hsub : (X.translate t).window 1 ⊆ (X.translate t).window 3 := by
      intro i hi
      rw [Config.mem_window] at hi ⊢
      exact lt_trans hi (by norm_num)
    exact (Finset.card_le_card hsub).trans (hN X δ hδhalf.le hg t)
  exact ⟨δ, X, hδ, hδD, hδ1, hlat, ⟨hrs, htb⟩, hg, hbad⟩

theorem near_of_eventual {P : Config → Prop} {e : ℝ} (hl : LocalLaw e)
    (h : ∀ (X : ℕ → Config) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) →
      (∀ n, P (X n)) → (∀ n, Gap (X n) (δ n)) → ∃ n, Regular (X n) e) : Near P := by
  intro ε hε
  obtain ⟨d, hd, hnear⟩ := hl.2.1 ε hε
  by_contra hf
  push Not at hf
  have bad (n : ℕ) : ∃ (δ : ℝ) (X : Config),
      0 < δ ∧ δ < step n ∧ δ < d ∧ δ < 1 ∧ P X ∧ Gap X δ ∧
      ¬ Regular X ((12 + ε) * δ) := by
    obtain ⟨δ, hδ, hlt, hδ1, X, hp, hg, hbad⟩ :=
      hf (min (step n) d) (lt_min (step_pos n) hd)
    obtain ⟨hstep, hδd⟩ := lt_min_iff.mp hlt
    exact ⟨δ, X, hδ, hstep, hδd, hδ1, hp, hg, hbad⟩
  choose δ X hδ hstep hδd hδ1 hp hg hbad using bad
  have hz : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds step_zero
      (fun n => (hδ n).le) (fun n => (hstep n).le)
  obtain ⟨n, hr⟩ := h X δ hz hp hg
  exact hbad n (hnear (δ n) (hδ n) (hδd n) (hδ1 n) (X n) hr (hg n))

theorem sharp_single {e r b R : ℝ} (he : 0 < e) (hl : LocalLaw e) :
    Sharp (SingleTest e r b R) := by
  refine Sharp.weaken (sharp_small (s := e / 4) hl (by positivity)) ?_
  intro X hx
  exact ⟨hx.2, 0, Or.inl (fun i _ => hx.1 i)⟩

theorem sharp_sep {e b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hl : LocalLaw e) :
    Sharp (fun X => Separated X b) := by
  refine Sharp.weaken (sharp_small hl hb) ?_
  intro X hx
  exact regular_sep le_rfl hb1 hb.le hx.1

end BallRigidity

end

end
