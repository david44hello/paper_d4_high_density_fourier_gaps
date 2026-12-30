-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Array

/-!
# Compactness and limits of row arrays
Version 1.00. Each row and each fiber has its own compact set of coordinates.
-/

@[expose] public section
noncomputable section
namespace Projected.RowArray
open D4GaussianOptimality Filter
open scoped Topology InnerProductSpace

theorem compact_family (C D : ℝ) (K : Index → ℤ → ℝ) :
    IsCompact {F : Family | Bounded C D K F} := by
  let fibers (i : Index) (m : ℤ) : Set (E4 × Pair) :=
    Metric.closedBall (0 : E4) ((i.1 : ℝ) + D * |(m : ℝ)| + D + |C|) ×ˢ
      Metric.closedBall (0 : Pair) (K i m)
  let rows (i : Index) : Set Entry :=
    Set.univ ×ˢ (Metric.closedBall (0 : ℝ) (i.1 : ℝ) ×ˢ
      (Metric.closedBall (0 : ℝ) D ×ˢ Set.univ.pi (fibers i)))
  have he : {F : Family | Bounded C D K F} = Set.univ.pi rows := by
    ext F
    simp [Bounded, height, offset, point, basis, rows, fibers, Set.mem_pi,
      Metric.mem_closedBall, Real.norm_eq_abs]
  rw [he]
  exact isCompact_univ_pi fun i => isCompact_univ.prod
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      (isCompact_univ_pi fun m => (isCompact_closedBall _ _).prod (isCompact_closedBall _ _))))

theorem live_eventually {F : ℕ → Family} {G : Family} (hf : Tendsto F atTop (𝓝 G)) (i : Index) :
    ∀ᶠ n in atTop, (F n i).1 = (G i).1 :=
  (hf.apply_nhds i).fst_nhds.eventually
    ((isOpen_discrete {(G i).1}).eventually_mem (Set.mem_singleton _))

/-- Each live row in the limit is eventually live, so its geometric constraints
pass to the limit at every fixed integer position along the row. -/
theorem valid_limit {N : ℕ → ℕ} {C : ℝ} {F : ℕ → Family} {G : Family}
    {δ d : ℕ → ℝ} {δ' d' : ℝ} {a : ℕ → Pair} {a' : Pair}
    (hf : Tendsto F atTop (𝓝 G)) (hδt : Tendsto δ atTop (𝓝 δ'))
    (hdt : Tendsto d atTop (𝓝 d')) (ha : Tendsto a atTop (𝓝 a'))
    (hδ : 0 < δ') (hd : 0 < d') (h : ∀ n, Valid N C (δ n) (d n) (a n) (F n)) :
    Valid N C δ' d' a' G := by
  have hl (i : Index) (hi : live G i) : ∀ᶠ n in atTop, live (F n) i :=
    (live_eventually hf i).mono fun _ hn => hn.trans hi
  have hh (i : Index) : Tendsto (fun n => height (F n) i) atTop (𝓝 (height G i)) :=
    (hf.apply_nhds i).snd_nhds.fst_nhds
  have ho (i : Index) : Tendsto (fun n => offset (F n) i) atTop (𝓝 (offset G i)) :=
    (hf.apply_nhds i).snd_nhds.snd_nhds.fst_nhds
  have hp (i : Index) (m : ℤ) :
      Tendsto (fun n => point (F n) i m) atTop (𝓝 (point G i m)) :=
    ((hf.apply_nhds i).snd_nhds.snd_nhds.snd_nhds.apply_nhds m).fst_nhds
  have hb (i : Index) (m : ℤ) :
      Tendsto (fun n => basis (F n) i m) atTop (𝓝 (basis G i m)) :=
    ((hf.apply_nhds i).snd_nhds.snd_nhds.snd_nhds.apply_nhds m).snd_nhds
  refine ⟨?_, hδ, hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine orthonormal_iff_ite.mpr fun j k => ?_
    exact tendsto_nhds_unique_of_eventuallyEq
      ((ha.apply_nhds j).inner (ha.apply_nhds k)) tendsto_const_nhds
      (Eventually.of_forall fun n => orthonormal_iff_ite.mp (h n).ortho j k)
  · intro i hi
    obtain ⟨n, hn⟩ := (hl i hi).exists
    exact (h n).rank i hn
  · intro i hi
    exact le_of_tendsto (hh i).abs ((hl i hi).mono fun n hn => (h n).high i hn)
  · intro i hi
    exact ge_of_tendsto ((hh i).abs.add_const 1) ((hl i hi).mono fun n hn => (h n).low i hn)
  · intro i hi
    exact le_of_tendsto_of_tendsto (ho i).abs hdt ((hl i hi).mono fun n hn => (h n).shift i hn)
  · intro i hi m
    exact tendsto_nhds_unique_of_eventuallyEq ((ha.apply_nhds 0).inner (hp i m))
      ((hdt.mul_const (m : ℝ)).add (ho i)) ((hl i hi).mono fun n hn => (h n).across i hn m)
  · intro i hi m
    exact tendsto_nhds_unique_of_eventuallyEq ((ha.apply_nhds 1).inner (hp i m))
      (hh i) ((hl i hi).mono fun n hn => (h n).along i hn m)
  · intro i hi m k j
    exact tendsto_nhds_unique_of_eventuallyEq
      ((ha.apply_nhds j).inner ((hb i m).apply_nhds k)) tendsto_const_nhds
      ((hl i hi).mono fun n hn => (h n).hor i hn m k j)
  · intro i hi m
    exact tendsto_nhds_unique_of_eventuallyEq ((area_continuous.tendsto _).comp (hb i m))
      (hδt.const_mul 2) ((hl i hi).mono fun n hn => (h n).covol i hn m)
  · intro i hi m
    exact le_of_tendsto_of_tendsto (hp i m).norm
      ((((hh i).abs.add (hdt.mul_const |(m : ℝ)|)).add hdt).add_const |C|)
      ((hl i hi).mono fun n hn => (h n).near i hn m)

end Projected.RowArray
