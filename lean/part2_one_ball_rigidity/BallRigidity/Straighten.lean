-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.HalfRoute

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Place the fitted checkerboard in standard coordinates. -/
def pull (X : Config) (g : E4 ≃ᵢ E4) : Config where
  Site := X.Site
  pos i := g.symm (X.pos i)
  finite r := by
    refine (X.finite (r + ‖g 0‖)).subset ?_
    intro i hi
    change ‖g.symm (X.pos i)‖ < r at hi
    change ‖X.pos i‖ < r + ‖g 0‖
    have ht := dist_triangle (X.pos i) (g 0) 0
    rw [dist_zero_right, dist_zero_right, ← g.symm.dist_eq, g.symm_apply_apply,
      dist_zero_right] at ht
    linarith

theorem pull_gap {X : Config} (h : X.UnitGap) (g : E4 ≃ᵢ E4) : (pull X g).UnitGap := by
  let O := g.symm.toRealLinearIsometryEquiv
  apply (gap_zero _).mp
  refine gap_rotate (((gap_zero X).mpr h).translate (-(g 0))) O (Equiv.refl _) ?_
  intro i
  change g.symm (X.pos i) = O (X.pos i + -(g 0))
  rw [← sub_eq_add_neg, map_sub]
  unfold O
  rw [IsometryEquiv.toRealLinearIsometryEquiv_apply,
    IsometryEquiv.toRealLinearIsometryEquiv_apply, g.symm_apply_apply]
  abel

theorem pull_regular (X : Config) (g : E4 ≃ᵢ E4) (e : ℝ) (i : X.Site) :
    RegularAt (pull X g) e i ↔ RegularAt X e i := by
  simp only [RegularAt, pull, g.symm.dist_eq]
  rfl

theorem pull_window {X : Config} {g : E4 ≃ᵢ E4} {x : E4} {e R : ℝ}
    (h : Window X e R x) : Window (pull X g) e R (g.symm x) := by
  intro i hi
  change dist (g.symm (X.pos i)) (g.symm x) < R at hi
  rw [g.symm.dist_eq] at hi
  exact (pull_regular _ _ _ _).mpr (h i hi)

theorem pull_fits (X : Config) (g u : E4 ≃ᵢ E4) (x : E4) (R a : ℝ) :
    Fits (pull X g) u (g.symm x) R a ↔ Fits X (u.trans g) x R a := by
  have hd (p q : E4) : dist (g.symm p) q = dist p (g q) := by
    rw [← g.dist_eq (g.symm p), g.apply_symm_apply]
  have hd' (p q : E4) : dist p (g.symm q) = dist (g p) q := by
    rw [dist_comm, hd, dist_comm]
  unfold Fits
  simp only [pull, IsometryEquiv.trans_apply, g.symm.dist_eq, hd, hd',
    g.apply_symm_apply]

def ImprovesStandard : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop,
    ∀ (X : Config) (x : E4), X.UnitGap → Window X 1 (spatial k) x →
      Fits X (IsometryEquiv.refl E4) x (spatial k) (tolerance k) →
      ∃ h, Fits X h x (spatial k / 8) (B / (2:ℝ)^(5*k))

theorem improves_of_standard (h : ImprovesStandard) : Improves := by
  obtain ⟨B,hb,h⟩ := h
  refine ⟨B,hb,?_⟩
  filter_upwards [h] with k hk
  intro X x g hu hw hf
  obtain ⟨u,hu'⟩ := hk (pull X g) (g.symm x) (pull_gap hu g) (pull_window hw)
    ((pull_fits X g _ _ _ _).mpr hf)
  exact ⟨_, (pull_fits X g u _ _ _).mp hu'⟩

/-- A translation of the original half-space may be necessary. -/
def FixedRigidity : Prop :=
  ∀ (X : Config) (n : E4), X.UnitGap → ‖n‖ = 1 →
    (∃ d : ℝ, ∀ i : X.Site, d < ⟪X.pos i,n⟫_ℝ → RegularAt X 1 i) →
    Aligned X n (IsometryEquiv.refl E4) → X.Rigid

theorem aligned_of_fixed (h : FixedRigidity) : AlignedRigidity := by
  intro X n g _ hu hv hf ha
  let v := g.symm.toRealLinearIsometryEquiv n
  let c := ⟪g 0,n⟫_ℝ
  have hv' : ‖v‖ = 1 := (g.symm.toRealLinearIsometryEquiv.norm_map n).trans hv
  have hdot (x : E4) : ⟪g x,n⟫_ℝ = ⟪x,v⟫_ℝ + c := by
    have hi := g.symm.toRealLinearIsometryEquiv.inner_map_map (g x - g 0) n
    rw [map_sub, IsometryEquiv.toRealLinearIsometryEquiv_apply,
      IsometryEquiv.toRealLinearIsometryEquiv_apply, g.symm_apply_apply, g.symm_apply_apply,
      sub_sub_sub_cancel_right, sub_zero, inner_sub_left] at hi
    exact (sub_eq_iff_eq_add.mp hi.symm)
  have hreg : ∀ i : (pull X g).Site, -c < ⟪(pull X g).pos i,v⟫_ℝ →
      RegularAt (pull X g) 1 i := by
    intro i hi
    apply (pull_regular _ _ _ _).mpr
    apply hf
    have he := hdot (g.symm (X.pos i))
    rw [g.apply_symm_apply] at he
    change -c < ⟪g.symm (X.pos i),v⟫_ℝ at hi
    linarith
  have hal : Aligned (pull X g) v (IsometryEquiv.refl E4) := by
    obtain ⟨A,hA,hfit⟩ := ha
    refine ⟨A+1, by positivity, ?_⟩
    filter_upwards [hfit, spatial_top.eventually (eventually_ge_atTop (-c))] with k hk hs
    intro x hx
    have hy := hk (g x) (by rw [hdot]; linarith)
    have hp := (pull_fits X g (IsometryEquiv.refl E4) (g x) _ _).mpr hy
    rw [g.symm_apply_apply] at hp
    exact fit_restrict hp (by simp) (by linarith [tolerance_pos k])
  obtain ⟨q,p,hp⟩ := h _ _ (pull_gap hu g) hv' ⟨-c, hreg⟩ hal
  refine ⟨q.trans g,p,fun i => ?_⟩
  exact (g.apply_symm_apply (X.pos i)).symm.trans (congrArg g (hp i))

theorem half_from_standard (hk : DLMK_Kissing24) (hi : ImprovesStandard)
    (ha : FixedRigidity) : ∃ e : ℝ, 0 < e ∧ HalfSpace e :=
  half_from_alignment hk (improves_of_standard hi) (aligned_of_fixed ha)

end BallRigidity
