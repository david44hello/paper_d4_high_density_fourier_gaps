-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Isolate
public import Projected.PlaneBasis
public import Projected.Axes
public import FourierGaps.Reduction

/-!
# Shrinking horizontal tests
Version 1.00. Products supported in a prescribed spectral disk can be chosen uniformly for all fibers.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality Filter
open scoped InnerProductSpace Topology Classical

structure Packet (a u : Pair) (y : E4) (R ε : ℝ) (g h : Test) : Prop where
  compact₁ : HasCompactSupport g
  compact₂ : HasCompactSupport h
  disk : InDisk g h R
  bound₁ : ∀ x, ‖g x‖ ≤ 1
  bound₂ : ∀ x, ‖h x‖ ≤ 1
  value₁ : g (hcoords u y 0) = 1
  value₂ : h (hcoords u y 1) = 1
  near : ∀ w, horizontal a w → g (hcoords u w 0) * h (hcoords u w 1) ≠ 0 → ‖w - y‖ < ε

variable {a u b : Pair} {y : E4} {R ε : ℝ} {g h : Test}

theorem packet_exists (ha : LinearIndependent ℝ a) (hu : Axes a u)
    (hy : horizontal a y) (hR : ‖y‖^2 < R) (hε : 0 < ε) :
    ∃ g h, Packet a u y R ε g h := by
  have hs : (hcoords u y 0)^2 + (hcoords u y 1)^2 < R := by
    simpa only [Fin.sum_univ_two] using (hu.sum_sq_hcoords ha hy).trans_lt hR
  have ho : IsOpen {x : ℝ × ℝ | x.1^2 + x.2^2 < R} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ho (hcoords u y 0,hcoords u y 1) hs
  let r := min δ (ε / 2)
  have hr : 0 < r := lt_min hδ (half_pos hε)
  obtain ⟨g,h,hgc,hhc,hg,hh,hgn,hhn,hg1,hh1,hn⟩ := exists_hcoords_tests ha hu hy hr
  refine ⟨g,h,hgc,hhc,?_,hgn,hhn,hg1,hh1,fun w hw he =>
    (hn w hw he).trans_le (by unfold r; linarith [min_le_right δ (ε/2)])⟩
  intro x hx z hz
  apply @hd (x,z)
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  obtain ⟨hx₀,hx₁⟩ := hg hx
  obtain ⟨hz₀,hz₁⟩ := hh hz
  have hrd : r ≤ δ := min_le_left _ _
  dsimp only
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

theorem Packet.zero (hP : Packet a u y R ε g h) (hε : ε ≤ ‖y‖) : g 0 * h 0 = 0 := by
  by_contra he
  have hn := hP.near 0 (by intro k; simp) (by simpa [hcoords] using he)
  rw [zero_sub,norm_neg] at hn
  exact hε.not_gt hn

theorem Packet.isolated (hP : Packet a u y R ε g h)
    (hi : ∀ w ∈ planeDual a b, ‖w - y‖ < ε → w = y)
    (w : E4) (hw : w ∈ planeDual a b) :
    g (hcoords u w 0) * h (hcoords u w 1) = if w = y then 1 else 0 := by
  by_cases he : w = y
  · subst w; rw [ite_eq_left rfl,hP.value₁,hP.value₂,one_mul]
  · rw [ite_eq_right he]
    exact not_ne_iff.mp fun hn => he (hi w hw (hP.near w hw.1 hn))

theorem dual_difference {w z : E4} (hw : w ∈ planeDual a b) (hz : z ∈ planeDual a b) :
    w-z ∈ planeDual a b := by
  refine ⟨fun i => by rw [inner_sub_right,hw.1 i,hz.1 i,sub_zero],?_⟩
  intro i
  obtain ⟨m,hm⟩ := hw.2 i
  obtain ⟨n,hn⟩ := hz.2 i
  exact ⟨m-n,by rw [Int.cast_sub,inner_sub_left,hm,hn]⟩

theorem Packet.unique (hP : Packet a u y R ε g h) (he : ε ≤ 1/4)
    (hm : ∀ w ∈ planeDual a b, w ≠ 0 → 1/4 ≤ ‖w‖^2)
    {w z : E4} (hw : w ∈ planeDual a b) (hz : z ∈ planeDual a b)
    (hw' : g (hcoords u w 0) * h (hcoords u w 1) ≠ 0)
    (hz' : g (hcoords u z 0) * h (hcoords u z 1) ≠ 0) :
    w = z := by
  by_contra hn
  have hmin := hm _ (dual_difference hw hz) (sub_ne_zero.mpr hn)
  have h₁ := hP.near w hw.1 hw'
  have h₂ := hP.near z hz.1 hz'
  have ht := norm_sub_le (w-y) (z-y)
  rw [sub_sub_sub_cancel_right] at ht
  have hlt : ‖w-z‖ < 1/2 := by linarith
  nlinarith [norm_nonneg (w-z)]

end Projected
