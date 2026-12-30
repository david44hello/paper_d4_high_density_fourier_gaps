-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Interior

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- The near label can be outside the ball. Where the separation exceeds
twice the tolerance, the two matchings determine each other. -/
def Fits (X : Config) (g : E4 ≃ᵢ E4) (x : E4) (R η : ℝ) : Prop :=
  (∀ i : X.Site, dist (X.pos i) x < R → ∃ v : D4, dist (X.pos i) (g v.val) < η) ∧
  (∀ v : D4, dist (g v.val) x < R → ∃ i : X.Site, dist (X.pos i) (g v.val) < η)

theorem fits_limit {X : ℕ → Config} {Y : Config} (hv : Config.Vague X Y)
    (hr : Y.Rigid) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ g, Fits (X n) g 0 R η := by
  obtain ⟨g, p, hp⟩ := hr
  filter_upwards [window_match hv R η hη] with n hn
  obtain ⟨A, B, e, hA, hB, he⟩ := hn
  refine ⟨g, ?_, ?_⟩
  · intro i hi
    rw [dist_zero_right] at hi
    let j : B := ⟨i, hB i hi⟩
    refine ⟨p (e.symm j).val, ?_⟩
    have hh := he (e.symm j)
    rw [Equiv.apply_symm_apply, hp] at hh
    rw [dist_comm]
    exact hh
  · intro v hv'
    have hpos : Y.pos (p.symm v) = g v.val := by rw [hp, Equiv.apply_symm_apply]
    let i : A := ⟨p.symm v, hA _ (by rw [hpos]; simpa using hv')⟩
    refine ⟨(e i).val, ?_⟩
    rw [dist_comm, ← hpos]
    exact he i

theorem unshift_fit {X : Config} {g : E4 ≃ᵢ E4} {x : E4} {R η : ℝ}
    (h : Fits (X.translate (-x)) g 0 R η) :
    Fits X (g.trans (IsometryEquiv.addRight x)) x R η := by
  have he (i : X.Site) (v : D4) :
      dist (X.pos i) (g v.val + x) =
      dist ((X.translate (-x)).pos i) (g v.val) := by
    change _ = dist (X.pos i + -x) _
    rw [← dist_add_right (X.pos i) (g v.val+x) (-x), add_neg_cancel_right]
  constructor
  · intro i hi
    have hi' : dist ((X.translate (-x)).pos i) 0 < R := by
      change dist (X.pos i + -x) 0 < R
      rwa [dist_zero_right, ← sub_eq_add_neg, ← dist_eq_norm]
    obtain ⟨v, hv⟩ := h.1 i hi'
    exact ⟨v, (he i v).trans_lt hv⟩
  · intro v hv
    change dist (g v.val+x) x < R at hv
    have hv' : dist (g v.val) 0 < R := by simpa using hv
    obtain ⟨i, hi⟩ := h.2 v hv'
    exact ⟨i, (he i v).trans_lt hi⟩

theorem interior_matching {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hl : LocalLaw e)
    {η : ℝ} (hη : 0 < η) (r : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ (X : Config) (x : E4), X.UnitGap →
      Window X e R x → ∃ g, Fits X g x r η := by
  by_contra! h
  choose X x hu hw hn using fun n : ℕ => h ((n:ℝ) + 1) (by positivity)
  let Y : ℕ → Config := fun n => (X n).translate (-x n)
  have hg (n : ℕ) : Gap (Y n) 0 := ((gap_zero _).mpr (hu n)).translate _
  obtain ⟨s, Z, hs, hv, _, hz⟩ := gap_limit (δ := fun _ => 0) hg tendsto_const_nhds
  have hr : Regular Z e := by
    apply global_limit hv he.le he1
    intro M
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop).eventually
      (eventually_ge_atTop M)] with n hM
    change M ≤ (s n : ℝ) at hM
    have hw' := (Window.translate_iff _ (-x (s n)) _ _ _).mpr (hw (s n))
    rw [add_neg_cancel] at hw'
    exact hw'.weaken le_rfl (by rw [dist_self]; linarith)
  have hrig := hl.1 Z hr ((gap_zero Z).mpr hz)
  obtain ⟨n, g, hh⟩ := (fits_limit hv hrig r hη).exists
  exact hn (s n) _ (unshift_fit (X := X (s n)) (x := x (s n)) hh)

theorem forward_matching {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hl : LocalLaw e)
    {η : ℝ} (hη : 0 < η) (r : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ (X : Config) (v : E4), X.UnitGap → ‖v‖ = 1 →
      Forward X v e → ∀ x : E4, R ≤ ⟪x,v⟫_ℝ → ∃ g, Fits X g x r η := by
  obtain ⟨R, hr, h⟩ := interior_matching he he1 hl hη r
  exact ⟨R, hr, fun X v hu hv hw x hx => h X x hu (hw.window hv hx)⟩

end BallRigidity
