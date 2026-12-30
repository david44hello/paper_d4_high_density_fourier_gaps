-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.MixedBasis
public import Projected.PeriodReduce
public import Projected.Planes
public import Projected.SharpDisk
public import Projected.BoxTB
public import Projected.TripleNorm
public import Projected.Aperture
public import Projected.Saturation

/-!
# The mixed-plane limit
Version 1.00. A non-Bravais fiber forces a short transverse basis and hence narrow spectral supports for all horizontal test sums.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps
open scoped InnerProductSpace Classical

structure Mixed (X : Config) where
  a : Pair
  p : E4
  f : X.Site → Label
  ha : LinearIndependent ℝ a
  hu : area a ≤ 1
  reduced : PlanePair.Reduced a
  ordered : ‖a 0‖^2 ≤ ‖a 1‖^2
  angle : 0 ≤ ⟪a 0,a 1⟫_ℝ
  coord : Coordinates X a p f
  allowed : ∀ z, FiberAllowed X {i | f i = z} a true 0
  tb : X.TranslationBounded
  gap : X.UnitGap

namespace Mixed
variable {X : Config} (D : Mixed X)

def fiber (z : Label) : Set X.Site := {i | D.f i = z}
def q := 1 / (2*area D.a)
def M := 1 - triangleRadiusSq (D.a 0) (D.a 1)

theorem flat (z : Label) : Flat X (D.fiber z) D.a :=
  fun i j => (D.coord.same _ _).mpr (i.property.trans j.property.symm)

theorem first_min : 1 ≤ ‖D.a 0‖^2 :=
  one_le_pow₀ (gap_minimum D.gap (D.ha.ne_zero 0) (integralOn_of_plane_coords D.coord 0))

theorem data : DiskData D.q D.M := by
  obtain ⟨_,h₁,h₂,hq⟩ := sharp_disk_bounds D.ha D.reduced D.ordered D.first_min D.hu D.angle
  refine ⟨?_,h₁,h₂,hq⟩
  have h := area_pos_iff.mpr D.ha
  unfold q
  positivity

theorem disk (z : Label) : DiskGap X (D.fiber z) D.a D.q D.M :=
  plane_disk_gap_sharp D.gap D.ha D.coord z

theorem nonempty (z : Label) : Nonempty (D.fiber z) :=
  (D.disk z).nonempty D.data.pos (by linarith [D.data.low]) D.ha

theorem rows (hend : EndpointGrid) (z : Label) (hb : ¬ Bravais X (D.fiber z) D.a) :
    Nonempty (FiberRows X (D.fiber z) D.a D.q D.M) := by
  rcases D.allowed z with he | h | ⟨_,hp|hp⟩
  · obtain ⟨i⟩ := D.nonempty z
    exact absurd i.property (Set.eq_empty_iff_forall_notMem.mp he _)
  · exact (hb h).elim
  · rw [add_zero] at hp
    exact rows_of_period D.ha D.tb (D.flat z) D.data (D.disk z) hp hend
  · rw [add_zero] at hp
    exact rows_of_grid D.ha D.tb (D.flat z) D.data (D.disk z) hp hend

theorem short_basis (z : Label) (hb : ¬ Bravais X (D.fiber z) D.a)
    (G : FiberRows X (D.fiber z) D.a D.q D.M) :
    (1 ≤ ‖D.a 0‖^2 ∧ ‖D.a 0‖^2 ≤ 1.02) ∧
      (1 ≤ ‖D.a 1‖^2 ∧ ‖D.a 1‖^2 ≤ 1.02) := by
  obtain ⟨hk,hk',_⟩ := G.length_bounds D.ha (D.flat z) hb (D.disk z) D.data
  have hm := G.low.trans_lt (hk.trans_lt hk')
  have hdet := (area_sq_det D.ha).trans_le (pow_le_one₀ (Real.sqrt_nonneg _) D.hu)
  have ht := grid_transverse_length_lt hm D.first_min D.ordered D.angle
    ((le_abs_self _).trans (D.reduced 0)) hdet (by unfold M; linarith)
  exact ⟨⟨D.first_min,D.ordered.trans ht.le⟩, D.first_min.trans D.ordered,ht.le⟩

def eval (u : Pair) (p : E4) (g h : Test) (z : Label) : ℂ :=
  (D.q:ℂ)⁻¹ * ∑' i : D.fiber z, planarValue u g h (X.pos i.val - p)

theorem eval_sum {u : Pair} (hu : Axes D.a u) (p : E4) (g h : Test) (z : Label) :
    HasSum (fun i : D.fiber z => planarValue u g h (X.pos i.val - p))
      ((D.q:ℂ)*D.eval u p g h z) := by
  obtain ⟨_,hK⟩ := planarValue_uniform_bound D.tb D.ha hu p g h
  unfold eval
  rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr D.data.pos.ne')]
  exact (hK _ (D.flat z)).1.hasSum

theorem eval_bound {u : Pair} (hu : Axes D.a u) (p : E4) (g h : Test) :
    ∃ B : ℝ, ∀ z, ‖D.eval u p g h z‖ ≤ B := by
  obtain ⟨K,hK⟩ := planarValue_uniform_bound D.tb D.ha hu p g h
  refine ⟨‖(D.q:ℂ)⁻¹‖ * K,fun z => ?_⟩
  unfold eval
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hK _ (D.flat z)).2 (norm_nonneg _)

theorem eval_gap {u : Pair} (hu : Axes D.a u) (p : E4) {g h : Test}
    (hg : HasCompactSupport g) (hh : HasCompactSupport h)
    {S : ℝ} (hd : InDisk g h S) (h0 : g 0*h 0 = 0) :
    BoxGap₂ (D.eval u p g h) (D.a 0) (D.a 1) (1-S) :=
  test_box_gap D.gap D.ha D.coord hu p hg hh hd h0 (Complex.ofReal_ne_zero.mpr D.data.pos.ne')
    (D.eval_sum hu p g h)

theorem all_bravais (hb : ∀ z, Bravais X (D.fiber z) D.a) : Single X :=
  bravais_classification X D.tb D.gap ⟨D.a,D.p,D.f,D.ha,D.hu,D.reduced,D.ordered,D.coord,hb⟩

end Mixed

end Projected
