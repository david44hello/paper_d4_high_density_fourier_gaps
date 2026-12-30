-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.RayCompact
public import BallRigidity.RayStep
public import BallRigidity.RaySum
public import BallRigidity.DeepBootstrap

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- The different matching motions on large balls identify a single
limiting checkerboard. Compare their point sets by extrapolation through
reflections, so no consistent choice of frame representatives is required. -/
theorem aligned_of_deep {X : Config} {n : E4} (hv : ‖n‖ = 1) (h : DeepMatch X n) :
    ∃ u, Aligned X n u := by
  obtain ⟨A, hA, hm⟩ := h
  obtain ⟨g, hb, hfit⟩ := choose_rays hv hm
  obtain ⟨s, u, hs, hs1, hs2⟩ := rigid_compact (fun j => g j 0) (fun j => hb j 0)
  obtain ⟨C, hc, he⟩ := ray_step hv hA hm
  have hc0 : 0 < C := zero_lt_one.trans_le hc
  have htol : ∀ᶠ k in atTop, C*tolerance k ≤ 1 := by
    have hlim := tolerance_zero.const_mul C
    rw [mul_zero] at hlim
    exact (hlim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hfit.and (he.and ((spatial_top.eventually (eventually_ge_atTop 64)).and htol)))
  refine ⟨u, A+1+3*C, by positivity, eventually_atTop.mpr ⟨K, ?_⟩⟩
  intro k hk x hx
  have hsp := spatial_pos k
  have hax : A*spatial k ≤ ⟪x,n⟫_ℝ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hsp.le) hx
    linarith
  have hx0 : 0 ≤ ⟪x,n⟫_ℝ := (mul_nonneg hA.le hsp.le).trans hax
  obtain ⟨hfk, _, hr, ht⟩ := hK k hk
  have ht' : tolerance k ≤ 1 :=
    (le_mul_of_one_le_left (tolerance_pos k).le hc).trans ht
  have hbase := hfk x
  rw [center_fix hax] at hbase
  have hstep (j : ℕ) (hj : k ≤ j) :
      Paired (g j x) (g (j+1) x) x (spatial j) (C*tolerance j) := by
    obtain ⟨hjf, hje, _⟩ := hK j (hk.trans hj)
    have hf' := (hK (j+1) (by omega)).1 x
    apply hje x hx0 (j+1) (by omega) le_rfl _ _ _ _ _ (hjf x) hf'
    · have hd := center_dist hv hA.le (j+1) hx0
      rw [spatial_succ] at hd
      linarith [spatial_pos j]
    · exact le_trans (mul_le_mul_of_nonneg_left
        (spatial_mono (Nat.le_succ _)) hA.le) (center_depth hv A (j+1) x)
  have hchain := ray_sum (g := fun j => g j x) hc hr ht hstep
  have hpair : Paired (g k x) u x (spatial k/4) (3*C*tolerance k) := by
    apply tracks_limit (g := fun j => g (s j) 0) hs1 hs2
    filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop k),
      (spatial_top.comp hs.tendsto_atTop).eventually (eventually_ge_atTop ‖x‖)] with i hi hxi
    let j := s i
    have hj : k ≤ j := hi
    obtain ⟨hf, hctrl, _, htolj⟩ := hK j (hk.trans hj)
    have hcomp : Paired (g j x) (g j 0) x (spatial j) (C*tolerance j) := by
      refine hctrl x hx0 j le_rfl (by omega) _ _ _
        ?_ (center_depth hv A j 0) (hf x) (hf 0)
      have hdist := center_dist hv hA.le j (show 0 ≤ ⟪(0:E4),n⟫_ℝ by simp)
      change ‖x‖ ≤ spatial j at hxi
      have htj := dist_triangle (depthCenter n A j 0) 0 x
      rw [dist_zero_left] at htj
      linarith [mul_pos hA (spatial_pos j)]
    have hrj := spatial_mono hj
    have hd := (hchain j hj).join (r := spatial k/4) hcomp (by linarith) (by linarith)
      (by linarith) (by linarith)
    have hle : 2*C*tolerance k + C*tolerance j ≤ 3*C*tolerance k := by
      linarith [mul_le_mul_of_nonneg_left (tolerance_anti hj) hc0.le]
    exact ⟨hd.1.restrict (by simp) hle, hd.2.restrict (by simp) hle⟩
  have hf := fits_transfer hbase hpair hr (tolerance_pos k) ht' (by linarith)
  exact fit_restrict hf (by simp)
    (by linarith [mul_pos hA (tolerance_pos k)])

theorem aligned_of_improvement (h : Improves) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hl : LocalLaw e) {X : Config} {n : E4} (hu : X.UnitGap)
    (hv : ‖n‖ = 1) (hw : Forward X n e) : ∃ u, Aligned X n u :=
  aligned_of_deep hv (deep_bootstrap h he he1 hl hu hv hw)

end BallRigidity
