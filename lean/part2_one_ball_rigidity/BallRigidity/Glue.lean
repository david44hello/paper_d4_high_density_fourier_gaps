-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Definitions

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem glue_lipschitz {ι : Type} (A : Finset ι) (s : ι → Set ℝ)
    (hc : ∀ i ∈ A, IsClosed (s i))
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ i ∈ A, t ∈ s i)
    (f : ℝ → E4) (hf : Continuous f) (C : ℝ)
    (hl : ∀ i ∈ A, ∀ a ∈ s i, ∀ b ∈ s i, a ≤ b → dist (f a) (f b) ≤ C * (b - a)) :
    dist (f 0) (f 1) ≤ C := by
  let S : Set ℝ := {u ∈ Set.Icc (0 : ℝ) 1 | dist (f 0) (f u) ≤ C * u}
  have h0 : (0 : ℝ) ∈ S :=
    ⟨Set.left_mem_Icc.mpr zero_le_one, by simp⟩
  have hb : BddAbove S := ⟨1, fun _ hu' => hu'.1.2⟩
  have hclosed : IsClosed S := by
    have hd : Continuous (fun u : ℝ => dist (f 0) (f u)) :=
      continuous_const.dist hf
    have hC : Continuous (fun u : ℝ => C * u) :=
      continuous_const.mul continuous_id
    exact isClosed_Icc.inter (isClosed_le hd hC)
  let t := sSup S
  have ht : t ∈ S := hclosed.csSup_mem ⟨0, h0⟩ hb
  have ht1 : t = 1 := by
    by_contra hne
    have hlt : t < 1 := lt_of_le_of_ne ht.1.2 hne
    have hnear : ∀ᶠ u in 𝓝[>] t, ∀ i ∈ A, u ∈ s i → t ∈ s i := by
      refine (Filter.eventually_all_finset A).mpr ?_
      intro i hi
      by_cases hti : t ∈ s i
      · exact Filter.Eventually.of_forall (fun _ _ => hti)
      have havoid : (s i)ᶜ ∈ 𝓝[>] t :=
        mem_nhdsWithin_of_mem_nhds ((hc i hi).isOpen_compl.mem_nhds hti)
      filter_upwards [havoid] with u hout
      exact fun hui => False.elim (hout hui)
    have hright : ∀ᶠ u in 𝓝[>] t, t < u := self_mem_nhdsWithin
    have hsmall : ∀ᶠ u in 𝓝[>] t, u < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)
    obtain ⟨u, htu, hu1, hsub⟩ := (hright.and (hsmall.and hnear)).exists
    have huI : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ht.1.1.trans htu.le, hu1.le⟩
    obtain ⟨i, hi, hui⟩ := hu u huI
    have huS : u ∈ S := by
      refine ⟨huI, ?_⟩
      calc
        dist (f 0) (f u) ≤ dist (f 0) (f t) + dist (f t) (f u) :=
          dist_triangle _ _ _
        _ ≤ C * t + C * (u - t) :=
          add_le_add ht.2 (hl i hi t (hsub i hi hui) u hui htu.le)
        _ = C * u := by ring
    exact (not_le_of_gt htu) (le_csSup hb huS)
  have h1 : (1 : ℝ) ∈ S := ht1 ▸ ht
  simpa only [mul_one] using h1.2

end BallRigidity
