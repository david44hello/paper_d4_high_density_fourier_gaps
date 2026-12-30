-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.LineLimit
public import Projected.PlaneCompact

/-!
# Compactness of transverse plane grids
Version 1.00. Pass reciprocal bases to a vague limit without imposing conditions on the fibers.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false

/-- A translated transverse lattice, specified by its reciprocal basis. -/
def PlaneGrid (B : ℝ) (X : Config) : Prop :=
  ∃ a : Pair, LinearIndependent ℝ a ∧ area a ≤ B ∧ ∀ k, IntegralOn X (a k)

theorem integralOn_of_plane_coords {X : Config} {a : Pair} {p : E4} {f : X.Site → Label}
    (h : ∀ i, ⟪a 0, X.pos i - p⟫_ℝ = ((f i).1 : ℝ) ∧
      ⟪a 1, X.pos i - p⟫_ℝ = ((f i).2 : ℝ)) (k : Fin 2) : IntegralOn X (a k) := by
  intro i j
  rw [← sub_sub_sub_cancel_right (X.pos i) (X.pos j) p, inner_sub_right]
  fin_cases k
  · exact ⟨(f i).1 - (f j).1, by rw [Int.cast_sub, ← (h i).1, ← (h j).1]; rfl⟩
  · exact ⟨(f i).2 - (f j).2, by rw [Int.cast_sub, ← (h i).2, ← (h j).2]; rfl⟩

theorem Planes.planeGrid {ext : Bool} {σ : ℝ} {X : Config} (h : Planes ext σ X) :
    PlaneGrid (1 + σ) X := by
  obtain ⟨a, p, f, hi, hc, hcoord, _⟩ := h
  exact ⟨a, hi, hc, integralOn_of_plane_coords hcoord⟩

theorem IntegralOn.shift₂ {X : Config} {a : Pair} (h : ∀ i, IntegralOn X (a i))
    (m : Label) : IntegralOn X (Projected.shift₂ a m) := by
  intro i j
  obtain ⟨u, hu⟩ := h 0 i j
  obtain ⟨v, hv⟩ := h 1 i j
  refine ⟨m.1 * u + m.2 * v, ?_⟩
  simp only [Projected.shift₂, inner_add_left, real_inner_smul_left, hu, hv,
    Int.cast_add, Int.cast_mul]

theorem plane_area_lower {Z : Config} (hg : Z.UnitGap) {a : Pair}
    (hi : LinearIndependent ℝ a) (ha : ∀ i, IntegralOn Z (a i)) :
    3 / 4 ≤ area a ^ 2 :=
  area_sq_lower hi fun m hm => gap_minimum hg (shift₂_ne_zero hi hm) (IntegralOn.shift₂ ha m)

/-- Both shear inequalities, without choosing signs or ordering the two lengths. -/
def PlanePair.Reduced (b : Pair) : Prop :=
  ∀ i, |⟪b 0, b 1⟫_ℝ| ≤ ‖b i‖ ^ 2 / 2

theorem PlanePair.Reduced.norm_le {b : Pair} {δ C : ℝ} (h : PlanePair.Reduced b)
    (hd : 0 < δ) (hl : ∀ i, δ ≤ ‖b i‖) (hc : area b ≤ C) :
    ‖b‖ ≤ Real.sqrt (C ^ 2 / (3 / 4 * δ ^ 2)) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (by positivity), mul_comm, mul_assoc]
  refine le_trans ?_ ((area_sq_of_reduced (h 0) (h 1)).trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2))
  fin_cases i
  · rw [mul_comm (δ ^ 2)]
    gcongr <;> first | exact le_rfl | apply hl
  · gcongr <;> first | exact le_rfl | apply hl

/-- First fix a positive limiting area by compactness. Rechoose representatives
with both shear inequalities and retain these inequalities in the limit. -/
theorem compactPairs_reduced (a : ℕ → Pair) (δ C : ℝ) (hd : 0 < δ)
    (hi : ∀ k, LinearIndependent ℝ (a k)) (hc : ∀ k, area (a k) ≤ C)
    (hmin : ∀ᶠ k in atTop, ∀ m : Label, m ≠ 0 → δ ≤ ‖shift₂ (a k) m‖) :
    ∃ (s : ℕ → ℕ) (b : ℕ → Pair) (A : Pair),
      StrictMono s ∧ Tendsto b atTop (𝓝 A) ∧ LinearIndependent ℝ A ∧
      (∀ k, area (b k) = area (a (s k))) ∧
      (∀ k, Set.range (shift₂ (b k)) = Set.range (shift₂ (a (s k)))) ∧
      (∀ k, PlanePair.Reduced (b k)) ∧ PlanePair.Reduced A := by
  obtain ⟨r, d, D, hr, hlim, _, hpos, harea, _⟩ := compactPairs a δ C hd hi hc hmin
  obtain ⟨u, hu, hm⟩ := extraction_of_frequently_atTop (hr.tendsto_atTop.eventually hmin).frequently
  choose b he hspan hl h₀ h₁ using fun k => exists_reduced_pair (hi (r (u k))) hd (hm k)
  have hred (k : ℕ) : PlanePair.Reduced (b k) := by
    intro i
    fin_cases i
    · exact h₀ k
    · exact h₁ k
  have hbound (k : ℕ) : ‖b k‖ ≤ Real.sqrt (C ^ 2 / (3 / 4 * δ ^ 2)) :=
    (hred k).norm_le hd (hl k) ((he k).trans_le (hc _))
  obtain ⟨A, _, v, hv, hb⟩ :=
    (isCompact_closedBall (0 : Pair) (Real.sqrt (C ^ 2 / (3 / 4 * δ ^ 2)))).tendsto_subseq
      (x := b) (fun k => by simpa [Metric.mem_closedBall] using hbound k)
  refine ⟨r ∘ u ∘ v, b ∘ v, A, hr.comp (hu.comp hv), hb, ?_, fun k => he (v k),
    fun k => hspan (v k), fun k => hred (v k), ?_⟩
  · have hAD : area A = area D := tendsto_nhds_unique_of_eventuallyEq
      ((area_continuous.tendsto A).comp hb)
      ((area_continuous.tendsto D).comp (hlim.comp (hu.comp hv).tendsto_atTop))
      (Eventually.of_forall fun k => (he (v k)).trans (harea (u (v k))).symm)
    exact area_pos_iff.mp (hAD.symm ▸ hpos)
  · intro i
    have h := tendsto_pi_nhds.mp hb
    exact le_of_tendsto_of_tendsto ((h 0).inner (𝕜 := ℝ) (h 1)).abs
      (((h i).norm.pow 2).div_const 2) (Eventually.of_forall fun k => hred (v k) i)

/-- On the subsequence `s`, each reduced pair `b k` generates the same lattice
as the original pair `a (s k)`. The limit `A` still has rank two. -/
structure PlaneGrid.BasisLimit (B : ℝ) (X : ℕ → Config) (Z : Config)
    (a : ℕ → Pair) (s : ℕ → ℕ) (b : ℕ → Pair) (A : Pair) : Prop where
  strictMono : StrictMono s
  tendsto : Tendsto b atTop (𝓝 A)
  area_eq : ∀ k, area (b k) = area (a (s k))
  range_eq : ∀ k, Set.range (shift₂ (b k)) = Set.range (shift₂ (a (s k)))
  independent : ∀ k, LinearIndependent ℝ (b k)
  integral : ∀ k i, IntegralOn (X (s k)) (b k i)
  reduced : ∀ k, PlanePair.Reduced (b k)
  limit_reduced : PlanePair.Reduced A
  limit_independent : LinearIndependent ℝ A
  area_le : area A ≤ B
  limit_integral : ∀ i, IntegralOn Z (A i)
  area_sq_ge : 3 / 4 ≤ area A ^ 2

/-- Keep the original bases as inputs so later arguments can follow the
individual plane labels through the change of basis. -/
theorem planeGrid_limit_basis {X : ℕ → Config} {Z : Config} {n : ℕ → ℕ} {t : ℕ → E4}
    {B : ℝ} {a : ℕ → Pair} (hn : Tendsto n atTop atTop)
    (hi : ∀ k, LinearIndependent ℝ (a k)) (hc : ∀ k, area (a k) ≤ B + step (n k))
    (ha : ∀ k i, IntegralOn (X k) (a k i))
    (hv : Config.Vague (fun k => (X k).translate (t k)) Z) (hg : Z.UnitGap) :
    ∃ s b A, PlaneGrid.BasisLimit B X Z a s b A := by
  have hbound (k : ℕ) : area (a k) ≤ B + 1 := by
    have hstep : step (n k) ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    exact (hc k).trans (add_le_add_right hstep _)
  have hmin : ∀ᶠ k in atTop, ∀ m : Label, m ≠ 0 → 1/4 ≤ ‖shift₂ (a k) m‖ := by
    filter_upwards [eventual_minimum hv hg] with k hk
    exact fun m hm => hk _ ((IntegralOn.shift₂ (ha k) m).translate (t k))
      (shift₂_ne_zero (hi k) hm)
  obtain ⟨s, b, A, hs, hb, hA, he, hr, hred, hredA⟩ :=
    compactPairs_reduced a (1/4) (B + 1) (by norm_num) hi hbound hmin
  have hbi (k : ℕ) : LinearIndependent ℝ (b k) := by
    rw [← area_pos_iff, he]
    exact area_pos_iff.mpr (hi _)
  have hba (k : ℕ) (i : Fin 2) : IntegralOn (X (s k)) (b k i) := by
    have hm := mem_range_shift₂ (b k) i
    rw [hr k] at hm
    obtain ⟨m, hm⟩ := hm
    rw [← hm]
    exact IntegralOn.shift₂ (ha (s k)) m
  have hlim (i : Fin 2) : IntegralOn Z (A i) :=
    reciprocal_closed (hv.comp hs.tendsto_atTop) (tendsto_pi_nhds.mp hb i)
      (Eventually.of_forall fun k => (hba k i).translate (t (s k)))
  refine ⟨s, b, A, hs, hb, he, hr, hbi, hba, hred, hredA, hA, ?_, hlim,
    plane_area_lower hg hA hlim⟩
  have hright : Tendsto (fun k => B + step (n (s k))) atTop (𝓝 (B + 0)) :=
    tendsto_const_nhds.add (step_zero.comp (hn.comp hs.tendsto_atTop))
  rw [add_zero] at hright
  exact le_of_tendsto_of_tendsto ((area_continuous.tendsto A).comp hb) hright
    (Eventually.of_forall fun k => (he k).trans_le (hc (s k)))

/-- A vanishing margin in the transverse area bound disappears in the limit. -/
theorem planeGrid_limit {X : ℕ → Config} {Z : Config} {n : ℕ → ℕ} {t : ℕ → E4} {B : ℝ}
    (hn : Tendsto n atTop atTop) (hx : ∀ k, PlaneGrid (B + step (n k)) (X k))
    (hv : Config.Vague (fun k => (X k).translate (t k)) Z) (hg : Z.UnitGap) :
    PlaneGrid B Z := by
  choose a hi hc ha using hx
  obtain ⟨_, _, A, h⟩ := planeGrid_limit_basis hn hi hc ha hv hg
  exact ⟨A, h.limit_independent, h.area_le, h.limit_integral⟩

end Projected
