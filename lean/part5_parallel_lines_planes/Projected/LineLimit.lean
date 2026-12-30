-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Definitions
public import Projected.Site
public import Projected.GapMin
public import FourierGaps.CompactFrame
public import FourierGaps.HermiteThree
public import FourierGaps.Reduction

/-!
# Compactness of the transverse lattice
Version 1.00. An annulus argument excludes arbitrarily short reciprocal vectors before compactness.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality Filter
open scoped InnerProductSpace Topology

theorem IntegralOn.translate {X : Config} {v : E4} (h : IntegralOn X v) (t : E4) :
    IntegralOn (X.translate t) v := by
  intro i j
  change ∃ m : ℤ, ⟪v, X.pos i + t - (X.pos j + t)⟫_ℝ = (m : ℝ)
  rw [add_sub_add_right_eq_sub]
  exact h i j

theorem IntegralOn.shift {X : Config} {b : Frame} (h : ∀ k, IntegralOn X (b k))
    (m : Fin 3 → ℤ) : IntegralOn X (FourierGaps.shift b m) := by
  intro i j
  choose n hn using fun k => h k i j
  refine ⟨∑ k, m k * n k, ?_⟩
  simp only [FourierGaps.shift, sum_inner, real_inner_smul_left, hn, Int.cast_sum, Int.cast_mul]

/-- If an annihilating vector is short we can move an integral multiple
into a fixed closed annulus strictly inside the unit frequency ball. -/
theorem multiple_in_annulus {X : Config} {v : E4} (ha : IntegralOn X v)
    (hv : v ≠ 0) (hl : ‖v‖ < 1/4) :
    ∃ w, IntegralOn X w ∧ 1/4 ≤ ‖w‖ ∧ ‖w‖ ≤ 1/2 := by
  have hp := norm_pos_iff.mpr hv
  let n := ⌊(1/2 : ℝ) / ‖v‖⌋₊
  refine ⟨(n : ℝ) • v, ?_, ?_⟩
  · intro i j
    obtain ⟨m, hm⟩ := ha i j
    exact ⟨(n : ℤ) * m, by rw [real_inner_smul_left, hm, Int.cast_mul, Int.cast_natCast]⟩
  · rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    have h₁ : (n : ℝ) ≤ (1/2 : ℝ) / ‖v‖ := Nat.floor_le (by positivity)
    have h₂ : (1/2 : ℝ) / ‖v‖ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    exact ⟨by linarith [(div_lt_iff₀ hp).mp h₂], (le_div_iff₀ hp).mp h₁⟩

theorem eventual_minimum {X : ℕ → Config} {Z : Config}
    (hv : Config.Vague X Z) (hg : Z.UnitGap) :
    ∀ᶠ n in atTop, ∀ v, IntegralOn (X n) v → v ≠ 0 → 1/4 ≤ ‖v‖ := by
  by_contra h
  have hf : ∃ᶠ n in atTop, ¬ ∀ v, IntegralOn (X n) v → v ≠ 0 → 1/4 ≤ ‖v‖ :=
    fun h' => h (h'.mono fun _ he => not_not.mp he)
  obtain ⟨s, hs, hh⟩ := extraction_of_frequently_atTop hf
  have he (k : ℕ) : ∃ w, IntegralOn (X (s k)) w ∧ 1/4 ≤ ‖w‖ ∧ ‖w‖ ≤ 1/2 := by
    have hh' := hh k
    push Not at hh'
    obtain ⟨v, ha, hn, hl⟩ := hh'
    exact multiple_in_annulus ha hn hl
  choose w hw hlow hhigh using he
  obtain ⟨u, hu, t, ht, hlim⟩ :=
    (isCompact_closedBall (0 : E4) (1/2)).tendsto_subseq (x := w)
      (fun k => by simpa [Metric.mem_closedBall] using hhigh k)
  have hmin : 1/4 ≤ ‖u‖ := ge_of_tendsto hlim.norm (Eventually.of_forall (fun k => hlow (t k)))
  have hmax : ‖u‖ ≤ 1/2 := by simpa [Metric.mem_closedBall] using hu
  have ha : IntegralOn Z u := reciprocal_closed
    (hv.comp (hs.tendsto_atTop.comp ht.tendsto_atTop)) hlim (Eventually.of_forall fun k => hw (t k))
  have hn := gap_minimum hg (norm_pos_iff.mp (by linarith : 0 < ‖u‖)) ha
  linarith

/-- Compactness with a vanishing density margin. No shape or local bound on
the approximating configurations is required beyond local finiteness. -/
theorem lines_limit {X : ℕ → Config} {Z : Config} {n : ℕ → ℕ} {t : ℕ → E4} {B : ℝ}
    (hn : Tendsto n atTop atTop) (hx : ∀ k, Lines (B + step (n k)) (X k))
    (hv : Config.Vague (fun k => (X k).translate (t k)) Z) (hg : Z.UnitGap) :
    Lines B Z := by
  choose b hi hc ha using hx
  have hbound (k : ℕ) : covol (b k) ≤ B + 1 := by
    have hstep : step (n k) ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    exact (hc k).trans (add_le_add_right hstep _)
  have hmin : ∀ᶠ k in atTop, ∀ m : Fin 3 → ℤ, m ≠ 0 → 1/4 ≤ ‖shift (b k) m‖ := by
    filter_upwards [eventual_minimum hv hg] with k hk
    intro m hm
    refine hk _ ((IntegralOn.shift (ha k) m).translate (t k)) ?_
    intro he
    exact hm (PeriodOrbits.shift_injective _ (hi k) (by rw [he]; simp [shift]))
  obtain ⟨s, d, a, hs, hd, hia, _, hvol, hr⟩ :=
    compactFrames b (1/4) (B+1) (by norm_num) hi hbound hmin
  refine ⟨a, hia, ?_, ?_⟩
  · have hlim := (covol_continuous.tendsto a).comp hd
    have hright : Tendsto (fun k => B + step (n (s k))) atTop (𝓝 (B + 0)) :=
      tendsto_const_nhds.add (step_zero.comp (hn.comp hs.tendsto_atTop))
    rw [add_zero] at hright
    exact le_of_tendsto_of_tendsto hlim hright (Eventually.of_forall fun k =>
      (hvol k).trans_le (hc (s k)))
  · intro i
    apply reciprocal_closed (hv.comp hs.tendsto_atTop) (tendsto_pi_nhds.mp hd i)
    refine Eventually.of_forall fun k => ?_
    have hm := LayerFrame.mem (d k) i
    rw [hr k] at hm
    obtain ⟨m, he⟩ := hm
    change IntegralOn ((X (s k)).translate (t (s k))) (d k i)
    rw [← he]
    exact (IntegralOn.shift (ha (s k)) m).translate _

theorem line_covol_lower {Z : Config} (hg : Z.UnitGap) {b : Frame}
    (hi : LinearIndependent ℝ b) (ha : ∀ i, IntegralOn Z (b i)) :
    1 / 2 ≤ covol b ^ 2 := by
  have hm : MinLength (Set.range (shift b)) 1 := by
    refine ⟨zero_lt_one, ?_⟩
    rintro _ ⟨m,rfl⟩ hn
    exact gap_minimum hg hn (IntegralOn.shift ha m)
  linarith [hermite_three hi hm]

end Projected
