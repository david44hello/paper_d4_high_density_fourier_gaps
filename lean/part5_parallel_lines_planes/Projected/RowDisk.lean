-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.RowModel
public import Projected.Narrow
public import Projected.RowBounds

/-!
# The horizontal disk gap on each row fiber
Version 1.00. Part III, §§6–7. Compact horizontal supports leave room to
select both integer labels with cardinal tests of width just above one.
-/

@[expose] public section
noncomputable section
namespace Projected
namespace Rows
open FourierGaps

set_option autoImplicit false

variable {X : Config} (G : Rows X)

theorem radiusSq_gt (j : ℤ) : 0.498 < G.radiusSq j :=
  row_min_sq_gt (G.low j) (G.high j) G.ble

-- Enlarge the two half-widths together, uniformly over both horizontal supports.
private theorem exists_region_width (j : ℤ) {g h : Test} (hg : HasCompactSupport g)
    (hh : HasCompactSupport h) (hD : InDisk g h (G.radiusSq j)) :
    ∃ w : ℝ, 1 / 2 < w ∧ ∀ l r : Test, tsupport l ⊆ Set.Ioo (-w) w →
      tsupport r ⊆ Set.Ioo (-w) w → G.Region j l r g h := by
  let S := {p : ℝ × ℝ × ℝ |
    G.q j ^ 2 * p.1 ^ 2 + p.1 ^ 2 / G.b ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1}
  have ho : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have hsub : ({1 / 2} : Set ℝ) ×ˢ (tsupport g ×ˢ tsupport h) ⊆ S := by
    rintro ⟨w, x, y⟩ ⟨hw, hx, hy⟩
    change w = 1 / 2 at hw
    subst w
    have hxy := hD x hx y hy
    rw [radiusSq, ← div_div] at hxy
    simp only [S, Set.mem_ofPred_eq, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    linarith only [hxy]
  obtain ⟨U, V, hU, _, hhalf, hV, hUV⟩ := generalized_tube_lemma
    isCompact_singleton (hg.isCompact.prod hh.isCompact) ho hsub
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hU.mem_nhds (hhalf (Set.mem_singleton _)))
  obtain ⟨w, hw, hw'⟩ := exists_between hb
  have hwU : w ∈ U := hab ⟨ha.trans hw, hw'⟩
  refine ⟨w, hw, ?_⟩
  intro l r hl hr s hs t ht x hx y hy
  have hs' := sq_le_sq' (hl hs).1.le (hl hs).2.le
  have ht' := sq_le_sq' (hr ht).1.le (hr ht).2.le
  have hst := add_le_add (mul_le_mul_of_nonneg_left hs' (sq_nonneg (G.q j)))
    (div_le_div_of_nonneg_right ht' (sq_nonneg G.b))
  rw [mul_pow, div_pow]
  exact (add_le_add (add_le_add hst le_rfl) le_rfl).trans_lt
    (@hUV (w, x, y) ⟨hwU, hV ⟨hx, hy⟩⟩)

/-- The row identity gives the horizontal disk gap at every label, with no
assumption that the selected fiber is occupied. -/
theorem disk_gap (h : G.TestIdentity) (m j : ℤ) :
    DiskGap X (G.fiber m j) G.a (G.density j) (G.radiusSq j) := by
  intro u hu p g k hg hk hD
  obtain ⟨w, hw, hregion⟩ := G.exists_region_width j hg hk hD
  obtain ⟨l, hl, hls, hl0, hlf⟩ := narrow_cardinal m hw
  obtain ⟨r, hr, hrs, hr0, hrf⟩ := narrow_cardinal j hw
  have hs := h j u hu p l r g k hl hr hg hk (hregion l r hls hrs) hr0 hrf
  rw [hl0, mul_one] at hs
  refine (hasSum_subtype_iff_indicator (s := G.fiber m j)
    (f := fun i : X.Site => planarValue u g k (X.pos i - p))).mpr ?_
  have hrow := (hasSum_subtype_iff_indicator (s := G.row j)
    (f := fun i : X.Site => atInt l (G.f i).1 * planarValue u g k (X.pos i - p))).mp hs
  refine hrow.congr_fun ?_
  intro i
  by_cases hi : (G.f i).1 = m <;> simp [Set.indicator, row, fiber, atInt, hlf, Prod.ext_iff, hi]

end Rows
end Projected
