-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.RowIdentity
public import Projected.RowDisk
public import Projected.RowBasis
public import Projected.RowAffine
public import Projected.RowReduction
public import Projected.Planes
public import Projected.Enumerate

/-!
# Assembly along a row
Version 1.00. The first harmonic on each high-step row forces a common lattice with affine offsets.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line Filter
open scoped InnerProductSpace Matrix Topology Classical

theorem wave_limit {A : SeqC} {B : ℕ → SeqC} {q S b : ℝ} {s : ℕ → ℝ}
    (hb : ∀ n m, ‖B n m‖ ≤ 1) (hl : ∀ m, Tendsto (fun n => B n m) atTop (𝓝 (A m)))
    (hs : Tendsto s atTop (𝓝 S))
    (hgap : ∀ n t, Wave (B n) t → ∀ k : ℤ, 1 ≤ s n + q^2*(t-k)^2 + 1/(4*b^2))
    (t : ℝ) (ht : Wave A t) (k : ℤ) : 1 ≤ S + q^2*(t-k)^2 + 1/(4*b^2) := by
  by_contra! h
  have ho : IsOpen {z : ℝ × ℝ | z.1 + q^2*(z.2-k)^2 + 1/(4*b^2) < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp ho (S,t) h
  obtain ⟨φ,hc,hφ,hne⟩ := ht ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.eventually (Metric.ball_mem_nhds S hε))
  have hlim : Tendsto (fun n => n+N) atTop atTop := tendsto_add_atTop_nat N
  apply hne
  refine label_limit φ (fun n => B (n+N)) (fun n => hb _) (fun m => (hl m).comp hlim) ?_
  intro n
  refine wave_local ?_ φ hc hφ
  intro u hu hw
  have hmem : (s (n+N),u) ∈ Metric.ball (S,t) ε := by
    rw [← Real.ball_eq_Ioo] at hu
    exact Metric.mem_ball.mpr (by
      rw [Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp (hN _ (by omega))) (Metric.mem_ball.mp hu))
  exact (hgap (n+N) u hw k).not_gt (hsub hmem)

namespace Rows
variable {X : Config} (G : Rows X)

/-- A nonzero-frequency test in one specified plane basis and orientation. -/
def Signal : Prop :=
  ∀ (j : ℤ) (u : Pair), Axes G.a u → ∀ (g h : Test), HasCompactSupport g →
    HasCompactSupport h → ∀ S : ℝ, InDisk g h S → g 0 * h 0 = 0 →
    ∀ d : ℂ, d ≠ 0 → ∀ A : SeqC,
      (∀ m, HasSum (fun i : G.fiber m j => planarValue u g h (X.pos i.val)) (d*A m)) →
      ∀ t, Wave A t → ∀ k : ℤ, 1 ≤ S + (G.q j)^2 * (t-k)^2 + 1/(4*G.b^2)

theorem atom_arc (hS : G.Signal) (j : ℤ) {b : ℤ → Pair}
    (hb : ∀ m, Coset X (G.fiber m j) G.a (b m))
    (i : ∀ m, G.fiber m j)
    (hv : ∀ m, (area (b m))⁻¹ = G.density j)
    (hm : ∀ m, ∀ y ∈ planeDual G.a (b m), y ≠ 0 → 0.498 ≤ ‖y‖^2)
    (y : E4) (hy : horizontal G.a y) (hne : y ≠ 0) (hs : ‖y‖^2 < 0.670) :
    MiddleArc (fun m => if y ∈ planeDual G.a (b m) then phase4 (-y) (X.pos (i m).val) else 0) := by
  have ha := G.ortho.linearIndependent
  obtain ⟨u,hu⟩ := axes_exists ha
  let ε (k : ℕ) := min (min ‖y‖ (1/4)) (step k)
  let R (k : ℕ) := ‖y‖^2 + step k
  have ht (k : ℕ) : ∃ g h, Packet G.a u y (R k) (ε k) g h :=
    packet_exists ha hu hy (lt_add_of_pos_right _ (step_pos k))
      (lt_min (lt_min (norm_pos_iff.mpr hne) (by norm_num)) (step_pos k))
  choose g h hP using ht
  let B (n : ℕ) (m : ℤ) := planarTransform G.a (b m) u (X.pos (i m).val) (g n) (h n)
  have hR : Tendsto R atTop (𝓝 (‖y‖^2)) := by
    simpa [R] using (tendsto_const_nhds (x := ‖y‖^2)).add step_zero
  refine MiddleArc.of_row_gap (G.low j) (G.high j) G.ble hs.le ⟨1,fun m => ?_⟩ ?_
  · split
    · exact (phase_norm _ _).le
    · simp
  refine wave_limit (B := B) ?_ ?_ hR ?_
  · intro n m
    exact transform_bounded (by norm_num : (1:ℝ)/4 ≤ 0.498) (hP n)
      ((min_le_left _ _).trans (min_le_right _ _)) (hm m) _
  · intro m
    obtain ⟨δ,hδ,hiso⟩ := planeDual_isolate (b := b m) ha ⟨(hb m).1,(hb m).2.1⟩ hy
    apply tendsto_const_nhds.congr'
    filter_upwards [step_zero.eventually (gt_mem_nhds hδ)] with n hn
    exact (transform_isolated (hP n) (b := b m)
      (fun w hw hdist => hiso _ hw (hdist.trans_le ((min_le_right _ _).trans hn.le))) _).symm
  · intro n
    refine hS j u hu (g n) (h n) (hP n).compact₁ (hP n).compact₂ (R n) (hP n).disk
      ((hP n).zero ((min_le_left _ _).trans (min_le_left _ _))) _
      (Complex.ofReal_ne_zero.mpr (G.density_pos j).ne') (B n) ?_
    intro m
    have hsum := coset_sum (hb m) hu ha (i m) (g n) (h n)
    rw [hv m] at hsum
    exact hsum

theorem affine_row (hg : X.UnitGap) (hS : G.Signal)
    (hB : ∀ m j, Bravais X (G.fiber m j) G.a) (j : ℤ) :
    ∃ (o s : E4) (b : Pair), horizontal G.a s ∧ InPlane G.a b ∧
      (1 / G.q j) * area b = 2 * (1/G.b) ∧
      ∀ m : ℤ, ∃ e : Label ≃ G.fiber m j, ∀ z,
        X.pos (e z).val = o + ((m : ℝ) * (1 / G.q j)) • G.a 0 + (m : ℝ) • s + shift₂ b z := by
  have ha := G.ortho.linearIndependent
  have hq := G.qpos j
  have hp := G.bpos
  have hd := G.disk_gap (G.row_test_identity hg)
  have hr : 0 < G.radiusSq j := by linarith [G.radiusSq_gt j]
  choose b hb using fun m => hB m j
  let i (m : ℤ) := Classical.choice ((hd m j).nonempty (G.density_pos j) hr ha)
  have hv (m : ℤ) := coset_parameters hr (hb m) ha (hd m j) (i m)
  have hl (m : ℤ) (y) (hy : y ∈ planeDual G.a (b m)) (hn : y ≠ 0) : 0.498 ≤ ‖y‖^2 :=
    (G.radiusSq_gt j).le.trans ((hv m).2 y hy hn)
  obtain ⟨d,hdi,hvol,he,harc⟩ := row_common_of_short_atoms ha (b := b)
    (fun m => ⟨(hb m).1,(hb m).2.1⟩) (G.density_pos j) (row_covol_le (G.low j) G.ble)
    (fun m => (hv m).1) hl (fun m => X.pos (i m).val)
    (G.atom_arc hS j hb i (fun m => (hv m).1) hl)
  let p := G.p + G.t j • G.a 0
  have hf (x : X.Site) (hx : (G.f x).2 = j) :
      ⟪G.a 0, X.pos x - p⟫_ℝ = (1 / G.q j) * ((G.f x).1:ℝ) ∧
      ⟪G.a 1, X.pos x - p⟫_ℝ = G.b*j := by
    unfold p
    rw [sub_add_eq_sub_sub,inner_sub_right,G.first,inner_sub_right,G.second,hx]
    simp [real_inner_smul_right,G.ortho.norm_eq_one,G.ortho.inner_eq_zero
      (show (1:Fin 2) ≠ 0 by decide),div_eq_mul_inv,mul_comm]
  obtain ⟨o,s,b',hs,hi,harea,hpos⟩ := row_atom_affine (f := G.f) (t := fun m => X.pos (i m).val)
    G.ortho (by positivity : 0 < 1 / G.q j) hdi hf
    (fun m => ⟨i m,rfl⟩) (fun m => (hb m).enumerates ha hdi (he m) (i m)) harc
  refine ⟨o,s,b',hs,hi,?_,hpos⟩
  rw [hvol] at harea
  unfold density at harea
  field_simp at harea ⊢
  linarith

theorem affine (hg : X.UnitGap) (hS : G.Signal)
    (hB : ∀ m j, Bravais X (G.fiber m j) G.a) : AffineRows X (1/G.b) := by
  choose o s b hs hi hv he using G.affine_row hg hS hB
  refine AffineRows.of_fibers (fun i => (G.f i).swap) (p := o) (d := fun j => 1 / G.q j)
    (s := s) (b := b) G.ortho hs (fun j => (hi j).2) hv ?_
  intro j m
  have heq : {i | (G.f i).swap = (j,m)} = G.fiber m j := by
    ext i
    change (G.f i).swap = (j,m) ↔ G.f i = (m,j)
    exact ⟨fun h => by simpa using congrArg Prod.swap (show (G.f i).swap = (j,m) from h),
      fun h => by simpa using congrArg Prod.swap (show G.f i = (m,j) from h)⟩
  rw [heq]
  exact he j m

end Rows
end Projected
