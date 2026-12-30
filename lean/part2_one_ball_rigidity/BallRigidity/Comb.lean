-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Cardinal
public import BallRigidity.GapRotate

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- The support of a counting configuration with the unit gap cannot be a
proper subset of the checkerboard. Each lattice vertex has multiplicity one. -/
theorem comb_complete {X : Config} (hu : X.UnitGap) (hc : ∀ i, X.pos i ∈ D4) :
    ∃ e : X.Site ≃ D4, ∀ i, X.pos i = (e i).val := by
  obtain ⟨χ, hχ⟩ := cardinal_cut
  obtain ⟨hcomp, hs, hm, hcard⟩ := hχ
  let p : X.Site → D4 := fun i => ⟨X.pos i, hc i⟩
  have hmult (v : D4) : HasSum (fun i => if p i = v then (1 : ℂ) else 0) 1 := by
    have hg := ((gap_zero X).mpr hu).translate (-v.val)
    have ht := hg χ hcomp (hs.trans (Metric.closedBall_subset_ball (by norm_num)))
    rw [show χ 0 = 2 from hm.self_of_nhds] at ht
    norm_num at ht
    refine ht.congr_fun fun i => ?_
    change _ = (𝓕 χ) (X.pos i + -v.val)
    rw [← sub_eq_add_neg]
    have hx := hcard ⟨_,d4_sub_mem (hc i) v.property⟩
    change (𝓕 χ) (X.pos i - v.val) = if X.pos i - v.val = 0 then 1 else 0 at hx
    rw [hx]
    exact if_congr ((show p i = v ↔ X.pos i = v.val from Subtype.ext_iff).trans sub_eq_zero.symm) rfl rfl
  have hsurj : Function.Surjective p := by
    intro v
    by_contra! h
    have hh := (hmult v).tsum_eq
    simp [h] at hh
  have hinj : Function.Injective p := by
    intro i j hij
    by_contra hn
    let F : Finset X.Site := {i,j}
    let g (k : X.Site) : ℂ := if p k = p j then 1 else 0
    have ht : Tendsto (fun G : Finset X.Site => ∑ k ∈ G, g k) atTop (𝓝 1) :=
      hmult (p j)
    have hge : (2:ℝ) ≤ (1:ℂ).re := by
      apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht)
      filter_upwards [eventually_ge_atTop F] with G hG
      change (2:ℝ) ≤ (∑ k ∈ G, g k).re
      have hre : (∑ k ∈ G, g k).re = ∑ k ∈ G, (g k).re := map_sum Complex.reCLM g G
      rw [hre]
      have hb : (2:ℝ) = ∑ k ∈ F, (g k).re := by
        simp [F, hn, g, hij]
        <;> norm_num
      rw [hb]
      apply Finset.sum_le_sum_of_subset_of_nonneg hG
      intro k _ _
      unfold g
      split <;> simp
    norm_num at hge
  exact ⟨Equiv.ofBijective p ⟨hinj,hsurj⟩, fun _ => rfl⟩

theorem rigid_of_contained {X : Config} (hu : X.UnitGap)
    (g : E4 ≃ᵢ E4) (hc : ∀ i, g (X.pos i) ∈ D4) : X.Rigid := by
  let W := X.translate (-(g.symm 0))
  let O := g.toRealLinearIsometryEquiv
  let Y : Config := {
    Site := W.Site
    pos := fun i => O (W.pos i)
    finite := by
      intro r
      simp only [LinearIsometryEquiv.norm_map]
      exact W.finite r }
  have hy : Gap Y 0 :=
    gap_rotate (((gap_zero X).mpr hu).translate (-(g.symm 0))) O (Equiv.refl _) (fun _ => rfl)
  have he (i : X.Site) : Y.pos i = g (X.pos i) := by
    change O (X.pos i + -(g.symm 0)) = _
    rw [← sub_eq_add_neg, map_sub]
    unfold O
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply,
      IsometryEquiv.toRealLinearIsometryEquiv_apply, g.apply_symm_apply]
    abel
  obtain ⟨e, hp⟩ := comb_complete ((gap_zero Y).mp hy)
    (fun i => (he i).symm ▸ hc i)
  refine ⟨g.symm, e, fun i => ?_⟩
  exact (g.symm_apply_apply (X.pos i)).symm.trans (congrArg g.symm ((he i).symm.trans (hp i)))

end BallRigidity
