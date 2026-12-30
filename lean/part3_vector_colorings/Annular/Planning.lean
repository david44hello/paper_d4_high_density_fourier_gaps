-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Plan

/-!
# Choosing the padded boxes for periodic approximation

The uniform local bound along the realizing windows lets us fix a side length
for each cutoff before selecting the window. The volume of the padded boxes
is then asymptotic to the window volume, so restoring density needs a dilation
tending to one.
-/

@[expose] public section
noncomputable section
namespace Annular.Grid

open Filter FourierGaps MeasureTheory
open scoped Classical Topology ENNReal

private theorem short_mass_bound {X : Config} {r : ℕ → ℝ} {C : ℝ}
    (hC : ∀ k y, framePairs X (r k) (Metric.ball y 1) ≤ ENNReal.ofReal C) (R : ℕ) :
    ∃ M : ℝ, ∀ k, (framePairs X (r k)).real (Metric.ball 0 R) ≤ M := by
  refine ⟨(ENNReal.ofReal C * ENNReal.ofReal (((R : ℝ) + 1) ^ 4)).toReal, fun k => ?_⟩
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (measure_ball_le_of_unitBall (hC k) 0 (Nat.cast_nonneg R))

/-- For fixed cutoff and padding both relative padding and the cut estimate
can be made arbitrarily small, uniformly over the choice of window. -/
private theorem exists_side (R : ℕ) (b M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, R ≤ L ∧ b / L ≤ ε ∧ (4 * R / (L : ℝ)) * M ≤ ε := by
  have hnat : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hcut := (hnat.const_div_atTop (4 * R)).mul_const M
  rw [zero_mul] at hcut
  have hpad := (hnat.const_div_atTop b).eventually (ge_mem_nhds hε)
  exact ((eventually_ge_atTop R).and (hpad.and (hcut.eventually (ge_mem_nhds hε)))).exists

private theorem small_limit {f : ℕ → ℝ} (h₀ : ∀ j, 0 ≤ f j)
    (h : ∀ j, f j ≤ 1 / ((j : ℝ) + 1)) : Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat h₀ h

private def ballVolume (r : ℝ) := volume.real (Metric.ball (0 : V) r)

private theorem ballVolume_pos {r : ℝ} (hr : 0 < r) : 0 < ballVolume r :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : V) hr).ne' measure_ball_ne_top

private theorem collar_volume {r L : ℝ} (hr : 0 < r) (hL : 0 < L) :
    ballVolume (r + 2 * L) = (1 + 2 * (L / r)) ^ 4 * ballVolume r := by
  have hp : 0 < 1 + 2 * (L / r) := by positivity
  have he : r + 2 * L = (1 + 2 * (L / r)) * r := by
    rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hr.ne']
  unfold ballVolume
  rw [he, measureReal_def, volume.addHaar_ball_mul_of_pos _ hp, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- The collar bounds control the unpadded volume. Padding contributes
the separate factor `(1 + b / L) ^ 4`. -/
private theorem padded_volume_limit {r L A b : ℕ → ℝ}
    (hr : ∀ j, 0 < r j) (hL : ∀ j, 0 < L j)
    (hLr : Tendsto (fun j => L j / r j) atTop (𝓝 0))
    (hbL : Tendsto (fun j => b j / L j) atTop (𝓝 0))
    (hlo : ∀ j, ballVolume (r j) ≤ A j * L j ^ 4)
    (hhi : ∀ j, A j * L j ^ 4 ≤ ballVolume (r j + 2 * L j)) :
    Tendsto (fun j => A j * (L j + b j) ^ 4 / ballVolume (r j)) atTop (𝓝 1) := by
  have houter : Tendsto (fun j => (1 + 2 * (L j / r j)) ^ 4) atTop (𝓝 1) := by
    simpa using ((hLr.const_mul 2).const_add 1).pow 4
  have hinner : Tendsto (fun j => A j * L j ^ 4 / ballVolume (r j)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds houter
      (fun j => (one_le_div (ballVolume_pos (hr j))).mpr (hlo j)) ?_
    intro j
    exact (div_le_iff₀ (ballVolume_pos (hr j))).mpr
      ((hhi j).trans_eq (collar_volume (hr j) (hL j)))
  have hpad : Tendsto (fun j => (1 + b j / L j) ^ 4) atTop (𝓝 1) := by
    simpa using (hbL.const_add 1).pow 4
  have h := hinner.mul hpad
  rw [one_mul] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  rw [div_mul_eq_mul_div, mul_assoc, ← mul_pow, mul_add, mul_one, mul_div_cancel₀ _ (hL j).ne']

/-- Normalize the point count and padded volume by the same ball volume,
then take the fourth root of their density correction. -/
private theorem exists_dilation {N W B : ℕ → ℝ} (hB : ∀ j, 0 < B j)
    (hN : Tendsto (fun j => N j / B j) atTop (𝓝 (1 / 2)))
    (hW : Tendsto (fun j => W j / B j) atTop (𝓝 1)) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 1) ∧
      ∀ᶠ j in atTop, 1 / 2 ≤ d j ∧ d j ^ 4 * W j = 2 * N j := by
  have hratio : Tendsto (fun j => 2 * N j / W j) atTop (𝓝 1) := by
    have h := (hN.const_mul 2).div hW one_ne_zero
    norm_num at h
    refine h.congr' (Eventually.of_forall fun j => ?_)
    rw [Pi.div_apply, ← mul_div_assoc, div_div_div_cancel_right₀ (hB j).ne']
  let d (j : ℕ) := Real.sqrt (Real.sqrt (2 * N j / W j))
  have hd : Tendsto d atTop (𝓝 1) := by simpa [d] using hratio.sqrt.sqrt
  refine ⟨d, hd, ?_⟩
  filter_upwards [hd.eventually (le_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
    hratio.eventually (lt_mem_nhds zero_lt_one)] with j hj hpos
  have hw : W j ≠ 0 := fun he => by simp [he] at hpos
  refine ⟨hj, ?_⟩
  unfold d
  rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt hpos.le, div_mul_cancel₀ _ hw]

private theorem loss_nonneg (X : Config) (r : ℝ) (R L s : ℕ) : 0 ≤ loss X r R L s := by
  unfold loss
  positivity

/-- Choose a subsequence of the realizing windows and padded grids on it.
The index of each window is chosen only after the corresponding side length
is fixed, so growing cutoffs require no rate of convergence for the radii. -/
theorem planning (hbox : BoxCount) (hcut : ShiftBound) : Planning := by
  intro X a ha hd hf σ η hl
  obtain ⟨t, ht, he, hv⟩ := hl.realization
  obtain ⟨C, hC⟩ := framePairs_uniform_bound ha hd ht he hf
  choose M hM using short_mass_bound hC
  let R (j : ℕ) := j + 1
  let b (j : ℕ) := (j : ℝ) + 4
  have hR (j) : 0 < R j := Nat.succ_pos j
  have hb (j) : 0 < b j := by
    unfold b
    positivity
  have hε (j : ℕ) : 0 < 1 / ((j : ℝ) + 1) := by positivity
  choose L hRL hpad hcost using fun j => exists_side (R j) (b j) (M (R j)) (hε j)
  have hL (j) := (hR j).trans_le (hRL j)
  have hL' (j) : 0 < (L j : ℝ) := by exact_mod_cast hL j
  have hbL := small_limit (fun j => div_nonneg (hb j).le (hL' j).le) hpad
  -- At each fixed side length, every sufficiently late window works.
  have hselect (j : ℕ) : ∀ᶠ k in atTop, 0 < t k ∧ (X.window (t k)).Nonempty ∧
      (L j : ℝ) / t k ≤ 1 / ((j : ℝ) + 1) :=
    (ht.eventually (eventually_gt_atTop 0)).and ((nonempty_windows hd ht).and
      ((ht.const_div_atTop (L j : ℝ)).eventually (ge_mem_nhds (hε j))))
  obtain ⟨n, hn, hn'⟩ := extraction_forall_of_eventually hselect
  let r (j : ℕ) := t (n j)
  have hr (j) : 0 < r j := (hn' j).1
  have hLr := small_limit (fun j => div_nonneg (hL' j).le (hr j).le)
    (fun j => (hn' j).2.2)
  choose s _ hs using fun j => hcut X (r j) (R j) (L j) (hR j) (hRL j)
  have hlost : Tendsto (fun j => loss X (r j) (R j) (L j) (s j)) atTop (𝓝 0) := by
    refine small_limit (fun j => loss_nonneg _ _ _ _ _) fun j => (hs j).trans ?_
    exact (mul_le_mul_of_nonneg_left (hM (R j) (n j)) (by positivity)).trans (hcost j)
  choose S hcover hlo hhi using fun j => hbox (r j) (L j) (s j) (hr j) (hL j)
  have hvol := padded_volume_limit (A := fun j => ((S j).card : ℝ))
    hr hL' hLr hbL hlo hhi
  obtain ⟨d, hdil, htail⟩ := exists_dilation
    (N := fun j => ((X.window (r j)).card : ℝ))
    (W := fun j => (S j).card * ((L j : ℝ) + b j) ^ 4)
    (fun j => ballVolume_pos (hr j)) (hd.comp (ht.comp hn.tendsto_atTop)) hvol
  -- Discard one common prefix for both the dilation bound and exact density.
  obtain ⟨m, hm⟩ := eventually_atTop.1 htail
  let k (j : ℕ) := j + m
  have hk : Tendsto k atTop atTop := tendsto_add_atTop_nat m
  have htail' (j) := hm (k j) (Nat.le_add_left m j)
  have hthick : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right atTop (4 : ℝ) tendsto_natCast_atTop_atTop
  refine ⟨{
    r := r ∘ k
    R := R ∘ k
    L := L ∘ k
    s := s ∘ k
    S := S ∘ k
    b := b ∘ k
    d := d ∘ k
    nonempty := fun j => (hn' (k j)).2.1
    length := fun j => hL (k j)
    pad := fun j => hb (k j)
    lower := fun j => (htail' j).1
    width := ?_
    covers := fun j i hi => hcover (k j) (X.pos i) (Config.mem_window.mp hi)
    density := fun j => (htail' j).2
    dil := hdil.comp hk
    thick := hthick.comp hk
    cutoff := (tendsto_add_atTop_nat 1).comp hk
    lost := hlost.comp hk
    bounded := ⟨C, fun j => hC (n (k j))⟩
    vague := fun f hcont hc => (hv f hcont hc).comp (hn.tendsto_atTop.comp hk)
  }⟩
  intro j
  have hfour : 4 ≤ b (k j) := le_add_of_nonneg_left (Nat.cast_nonneg _)
  calc
    (2 : ℝ) = 1 / 2 * 4 := by norm_num
    _ ≤ d (k j) * b (k j) :=
      mul_le_mul (htail' j).1 hfour (by norm_num) (le_trans (by norm_num) (htail' j).1)

end Annular.Grid
