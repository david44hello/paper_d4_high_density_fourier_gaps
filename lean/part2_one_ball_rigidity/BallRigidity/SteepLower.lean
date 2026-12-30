-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Definitions
public import FourierGaps.Row

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem lattice_lower (a : ℝ) (ha : 0 < a) :
    ENNReal.ofReal (24 * Real.exp (-2*a)) ≤ reference a := by
  have hnorm (r : ↥(d4Shell 1)) : ‖r.val‖ ^ 2 = 2 := by
    simpa using (mem_d4Shell_iff.mp r.property).2
  have hmem (r : ↥(d4Shell 1)) : r.val ∈ D4Nonzero := by
    refine ⟨(mem_d4Shell_iff.mp r.property).1, ?_⟩
    intro hr
    have hs := hnorm r
    norm_num [hr] at hs
  let ι : ↥(d4Shell 1) ↪ D4Nonzero :=
    ⟨fun r => ⟨r.val, hmem r⟩,
      fun _ _ h => Subtype.ext (congrArg (fun v : D4Nonzero => v.val) h)⟩
  unfold reference
  apply ENNReal.ofReal_le_ofReal
  calc
    24 * Real.exp (-2*a)
        = ∑ _r ∈ (d4Shell 1).attach, Real.exp (-2*a) := by
          norm_num [Finset.sum_const, Finset.card_attach, card_d4Shell_one,
            nsmul_eq_mul]
    _ = ∑ v ∈ (d4Shell 1).attach.map ι,
          Real.exp (-a * ‖v.val‖ ^ 2) := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl ?_
          intro r _
          change Real.exp (-2*a) = Real.exp (-a * ‖r.val‖ ^ 2)
          rw [hnorm r, show -a * 2 = -2*a by ring]
    _ ≤ energyD4 a :=
          (summable_D4Nonzero_exp a ha).sum_le_tsum
            ((d4Shell 1).attach.map ι) (fun _ _ => Real.exp_nonneg _)

theorem steep_contradiction {X : Config} (hm : Steep) (hd : X.HalfDensity)
    (hi : Function.Injective X.pos)
    {e c C : ℝ} (he : 0 < e) (hc : 0 < c) (hc1 : c ≤ 1) (hC : 0 < C)
    (h : ∀ a : ℝ, 1 ≤ a → ∀ᶠ s : ℝ in atTop,
      X.finiteEnergy a s ≤ (24-c)*Real.exp (-2*a) + C*Real.exp (-(a-1)*(2+e))) :
    False := by
  obtain ⟨a₀, ha₀, hsteep⟩ := hm
  obtain ⟨a, ha⟩ := exists_gt
    (max (max a₀ 1) ((Real.log C + (2 + e) - Real.log c) / e))
  obtain ⟨ha', hlarge⟩ := max_lt_iff.mp ha
  obtain ⟨ha₀', ha₁⟩ := max_lt_iff.mp ha'
  have hsmall : C * Real.exp (2 + e - a * e) < c := by
    calc
      C * Real.exp (2 + e - a * e)
          = Real.exp (Real.log C + (2 + e - a * e)) := by
            rw [Real.exp_add, Real.exp_log hC]
      _ < Real.exp (Real.log c) := by
            apply Real.exp_lt_exp.mpr
            linarith only [(div_lt_iff₀ he).mp hlarge]
      _ = c := Real.exp_log hc
  have htail : C * Real.exp (-(a-1)*(2+e)) < c * Real.exp (-2*a) := by
    rw [show -(a-1)*(2+e) = (2 + e - a * e) + (-2*a) by ring,
      Real.exp_add, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hsmall (Real.exp_pos _)
  let B := (24-c)*Real.exp (-2*a) + C*Real.exp (-(a-1)*(2+e))
  have hB : 0 ≤ B := by
    have hcoeff : 0 ≤ 24 - c := by linarith only [hc1]
    exact add_nonneg (mul_nonneg hcoeff (Real.exp_nonneg _))
      (mul_nonneg hC.le (Real.exp_nonneg _))
  have hupper : X.energy a ≤ ENNReal.ofReal B := by
    unfold Config.energy
    refine Filter.liminf_le_of_le (by isBoundedDefault) ?_
    intro b hb
    obtain ⟨s, hs, hbs⟩ := ((h a ha₁.le).and hb).exists
    exact le_trans hbs (ENNReal.ofReal_le_ofReal hs)
  have hlower : ENNReal.ofReal (24 * Real.exp (-2*a)) ≤ X.energy a :=
    (lattice_lower a (ha₀.trans ha₀')).trans (hsteep a ha₀'.le X hd hi)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlower.trans hupper)
  rw [ENNReal.toReal_ofReal (show 0 ≤ 24 * Real.exp (-2*a) by positivity),
    ENNReal.toReal_ofReal hB] at hreal
  unfold B at hreal
  linarith only [hreal, htail]

end BallRigidity
