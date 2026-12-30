-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.EvenGeometry
public import Annular.Foundation.Counting

/-!
# A volume bound for disjoint translates

For sites of density one half, a bounded measurable set that packs by translation
at the sites has volume at most two. Applying this first to a row of small balls
and then to a fundamental domain gives full rank and the covolume bound.
-/

@[expose] public section
noncomputable section

namespace Annular

open FourierGaps MeasureTheory Filter Real
open scoped InnerProductSpace Topology Classical

variable {X : Config}

/-- A volume inequality for bounded sets whose translates at distinct sites are disjoint. -/
def PackingBound (X : Config) : Prop :=
  ∀ U : Set V, MeasurableSet U → Bornology.IsBounded U →
    Pairwise (fun i j : X.Site =>
      Disjoint ((fun x => X.pos i + x) '' U) ((fun x => X.pos j + x) '' U)) →
    volume.real U ≤ 2

theorem packingBound_of_halfDensity (hd : X.HalfDensity) : PackingBound X := by
  intro U hm hb hp
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  let F : X.Site → Set V := fun i => (fun x => X.pos i + x) '' U
  have hmeas (i : X.Site) : MeasurableSet (F i) := by
    unfold F
    rw [Set.image_add_left]
    exact hm.preimage (by fun_prop)
  have hvol (i : X.Site) : volume (F i) = volume U := by
    simp [F, Set.image_add_left]
  have hcount (r : ℝ) : ((X.window r).card : ℝ) * volume.real U ≤
      volume.real (Metric.ball (0 : V) (r + R)) := by
    have hsub : (⋃ i ∈ X.window r, F i) ⊆ Metric.ball 0 (r + R) := by
      intro x hx
      obtain ⟨i, hi, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hx
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_add_le _ _).trans_lt
        (add_lt_add_of_lt_of_le (Config.mem_window.mp hi) (hR y hy))
    have hv := measureReal_mono (μ := volume) hsub measure_ball_lt_top.ne
    rw [measureReal_biUnion_finset (fun _ _ _ _ hij => hp hij)
      (fun i _ => hmeas i) (fun i _ => (hvol i).trans_ne hb.measure_lt_top.ne)] at hv
    simpa [measureReal_def, hvol] using hv
  have hle : 1 / 2 * volume.real U ≤ 1 := by
    apply le_of_tendsto_of_tendsto' (hd.mul_const (volume.real U)) (ball_volume_ratio R)
    intro r
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hcount r) measureReal_nonneg
  linarith

/-- Positive density ensures that an initial occurrence can be chosen. -/
theorem nonempty_of_halfDensity (hd : X.HalfDensity) : Nonempty X.Site := by
  obtain ⟨r, hr⟩ := (hd.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  by_contra he
  have hzero : X.window r = ∅ :=
    Finset.eq_empty_of_forall_notMem fun i _ => he ⟨i⟩
  simp [hzero] at hr

namespace EvenDistances

/-- In a missing direction we could pack as many disjoint half-radius balls
as we wish, while keeping the translates of their union disjoint. -/
theorem span_top (h : EvenDistances X) (o : X.Site) (hp : PackingBound X) :
    Submodule.span ℝ (siteSpan X o : Set V) = ⊤ := by
  let P := Submodule.span ℝ (siteSpan X o : Set V)
  change P = ⊤
  by_contra hne
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt (Submodule.orthogonal_eq_bot_iff (K := P)).mp hne)
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ Pᗮ := Pᗮ.smul_mem _ hv
  have hu1 : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)
  let B : ℕ → Set V := fun k => Metric.ball ((k : ℝ) • u) (1 / 2)
  have hballs : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm, ← sub_smul, norm_smul, hu1, mul_one, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      linarith [neg_le_abs ((i : ℝ) - j)]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
      linarith [le_abs_self ((i : ℝ) - j)]
  have hpos : 0 < volume.real (B 0) := by
    exact ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).ne'
      measure_ball_lt_top.ne
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / volume.real (B 0))
  let U := ⋃ k ∈ Finset.range n, B k
  have hmass : volume.real U = (n : ℝ) * volume.real (B 0) := by
    have hvb (k : ℕ) : volume.real (B k) = volume.real (B 0) := by
      simp only [B, measureReal_def, InnerProductSpace.volume_ball]
    rw [show U = ⋃ k ∈ Finset.range n, B k from rfl, measureReal_biUnion_finset
      (fun _ _ _ _ hij => hballs hij) (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne)]
    simp_rw [hvb]
    simp
  apply ((div_lt_iff₀ hpos).mp hn).not_ge
  rw [← hmass]
  refine hp U (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball)
    ((Bornology.isBounded_biUnion_finset _).mpr fun _ _ => Metric.isBounded_ball) ?_
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
  change X.pos j + b = X.pos i + a at he
  obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.mp ha
  obtain ⟨l, _, hl⟩ := Set.mem_iUnion₂.mp hb
  have hclose : dist (X.pos i + (k : ℝ) • u) (X.pos j + (l : ℝ) • u) < 1 / 2 + 1 / 2 := by
    apply Metric.dist_lt_add_of_nonempty_ball_inter_ball
    refine ⟨X.pos i + a, ?_, ?_⟩
    · rwa [Metric.mem_ball, dist_add_left]
    · rwa [← he, Metric.mem_ball, dist_add_left]
  have hd := sub_mem_siteSpan o i j
  have hmin := h.minimum o hd (sub_ne_zero.mpr (h.injective.ne hij))
  have hperp : ⟪X.pos i - X.pos j, (k : ℝ) • u - (l : ℝ) • u⟫_ℝ = 0 :=
    P.inner_right_of_mem_orthogonal (Submodule.subset_span hd)
      (Pᗮ.sub_mem (Pᗮ.smul_mem _ hu) (Pᗮ.smul_mem _ hu))
  rw [dist_eq_norm, add_sub_add_comm] at hclose
  have hsq := pow_lt_pow_left₀ hclose (norm_nonneg _) (by decide : 2 ≠ 0)
  rw [norm_add_sq_real, hperp] at hsq
  nlinarith [sq_nonneg ‖(k : ℝ) • u - (l : ℝ) • u‖, (Real.sqrt_le_iff.mp hmin).2]

theorem isZLattice (h : EvenDistances X) (o : X.Site) (hp : PackingBound X)
    [DiscreteTopology (siteSpan X o)] : IsZLattice ℝ (siteSpan X o) :=
  ⟨h.span_top o hp⟩

/-- A fundamental cell packs since all site differences belong to the lattice
and the list of sites has no repeated positions. -/
theorem covolume_le (h : EvenDistances X) (o : X.Site) (hp : PackingBound X) :
    ZLattice.covolume (siteSpan X o) ≤ 2 := by
  let := h.discrete o
  let := h.isZLattice o hp
  let b := Module.Free.chooseBasis ℤ (siteSpan X o)
  let B := b.ofZLatticeBasis ℝ
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (ZLattice.isAddFundamentalDomain b volume)]
  refine hp _ (ZSpan.fundamentalDomain_measurableSet B)
    (ZSpan.fundamentalDomain_isBounded B) ?_
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  change X.pos j + y = X.pos i + x at he
  have he' : -x + y = X.pos i - X.pos j := by
    calc
      -x + y = (X.pos j + y) - x - X.pos j := by abel
      _ = X.pos i - X.pos j := by rw [he, add_sub_cancel_right]
  have hxy : -x + y ∈ Submodule.span ℤ (Set.range B) := by
    unfold B
    rw [b.ofZLatticeBasis_span ℝ, he']
    exact sub_mem_siteSpan o i j
  have heq := (ZSpan.fract_eq_fract B x y).mpr hxy
  rw [ZSpan.fract_eq_self.mpr hx, ZSpan.fract_eq_self.mpr hy] at heq
  rw [heq] at he
  exact hij (h.injective (add_right_cancel he.symm))

theorem lattice_of_halfDensity (h : EvenDistances X) (hd : X.HalfDensity) (o : X.Site) :
    letI := h.discrete o
    IsZLattice ℝ (siteSpan X o) ∧ ZLattice.covolume (siteSpan X o) ≤ 2 := by
  let := h.discrete o
  exact ⟨h.isZLattice o (packingBound_of_halfDensity hd),
    h.covolume_le o (packingBound_of_halfDensity hd)⟩

end EvenDistances
end Annular
