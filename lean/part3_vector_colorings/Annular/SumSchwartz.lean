-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.DecayBound
public import Annular.IteratedSplit
public import Annular.Radial
public import Annular.VerticalDefs
public import Annular.Window
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Schwartz bounds for vertical lattice sums

The squared norm of a concatenated vector controls the squared norms of both
blocks. We reserve eight powers of decay for summation in the vertical block
and use the remaining powers for the horizontal Schwartz bounds.
-/

@[expose] public section
noncomputable section

namespace Annular

open D4GaussianOptimality FourierGaps FourierTransform MeasureTheory
open scoped SchwartzMap ContDiff

namespace SumSchwartz

/-- The unit-ball counting bound makes the eighth inverse power summable. -/
theorem summable_weight_D4 :
    Summable fun v : D4 => ((1 + ‖(v : V)‖) ^ 8)⁻¹ := by
  obtain ⟨N, hN⟩ := checkerboard_bounded
  obtain ⟨_, _, h⟩ := uniform_integral_inv_pow N 8 (by norm_num)
  let μ : Measure V := Measure.count.map (Subtype.val : D4 → V)
  have hμ (y : V) : μ (Metric.ball y 1) ≤ ENNReal.ofReal N := by
    let B : Finset D4 := (checkerboard.translate (-y)).window 1
    have he : (Subtype.val : D4 → V) ⁻¹' Metric.ball y 1 = (B : Set D4) := by
      ext v
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, Finset.mem_coe]
      exact (Config.mem_window (X := checkerboard.translate (-y)) (i := v) (r := 1)).symm
    unfold μ
    rw [Measure.map_apply measurable_subtypeVal measurableSet_ball, he,
      Measure.count_apply_finset, ENNReal.ofReal_natCast]
    exact_mod_cast (show B.card ≤ N from hN (-y))
  have hi := (h μ hμ).1.comp_measurable measurable_subtypeVal
  refine (integrable_count_iff.mp hi).congr fun v => ?_
  exact Real.norm_of_nonneg (by positivity : 0 ≤ ((1 + ‖(v : V)‖) ^ 8)⁻¹)

/-- Doubling sends both grids of the reciprocal lattice into the checkerboard. -/
theorem double_mem {v : V} (hv : v ∈ dualD4) : (2 : ℝ) • v ∈ D4 := by
  rcases hv with ⟨z, hz⟩ | ⟨z, hz⟩
  · refine ⟨fun i => 2 * z i, fun i => ?_, ∑ i, z i, ?_⟩
    · simp [PiLp.smul_apply, hz]
    · rw [← Finset.mul_sum, two_mul]
  · refine ⟨fun i => 2 * z i + 1, fun i => ?_, (∑ i, z i) + 2, ?_⟩
    · simp [PiLp.smul_apply, hz]
      ring
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
      ring

theorem summable_weight {S : Set V} (hS : S ⊆ dualD4) :
    Summable fun v : S => ((1 + ‖(v : V)‖) ^ 8)⁻¹ := by
  let d : S → D4 := fun v => ⟨(2 : ℝ) • v.val, double_mem (hS v.property)⟩
  have hd : Function.Injective d := by
    intro v w hvw
    exact Subtype.ext (smul_right_injective V (by norm_num : (2 : ℝ) ≠ 0)
      (congrArg Subtype.val hvw))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun v => ?_)
    ((summable_weight_D4.comp_injective hd).mul_left (2 ^ 8))
  change ((1 + ‖v.val‖) ^ 8)⁻¹ ≤ (2 : ℝ) ^ 8 * ((1 + ‖(2 : ℝ) • v.val‖) ^ 8)⁻¹
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
    inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

/-- The horizontal coordinate inclusion is an isometric linear map. -/
def horizontal : V →ₗᵢ[ℝ] W where
  toLinearMap := joinBlocks.comp (LinearMap.inl ℝ V V)
  norm_map' x := by
    change ‖joinBlocks (x, 0)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [norm_sq_joinBlocks]

theorem horizontal_add (x v : V) :
    horizontal x + joinBlocks (0, v) = joinBlocks (x, v) := by
  change joinBlocks (x, 0) + joinBlocks (0, v) = _
  rw [← map_add]
  simp

variable (f : 𝓢(W, ℂ))

def slice (v x : V) : ℂ := f (joinBlocks (x, v))

theorem smooth_slice (v : V) : ContDiff ℝ ∞ (slice f v) := by
  have he : slice f v = fun x => f (horizontal x + joinBlocks (0, v)) := by
    ext x
    rw [horizontal_add, slice]
  rw [he]
  fun_prop

/-- Restriction to an affine horizontal plane does not increase the derivative norm. -/
theorem norm_deriv_slice_le (n : ℕ) (v x : V) :
    ‖iteratedFDeriv ℝ n (slice f v) x‖ ≤
      ‖iteratedFDeriv ℝ n f (joinBlocks (x, v))‖ := by
  let L := horizontal.toContinuousLinearMap
  let φ := fun z : W => f (z + joinBlocks (0, v))
  have hφ : ContDiff ℝ n φ := by
    have hfn : ContDiff ℝ n f := by simpa using f.smooth n
    exact hfn.comp (contDiff_id.add contDiff_const)
  have he : slice f v = φ ∘ L := by
    funext y
    change f (joinBlocks (y, v)) = f (horizontal y + joinBlocks (0, v))
    rw [horizontal_add]
  rw [he, L.iteratedFDeriv_comp_right hφ x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuous_linearIsometry_le
    _ (fun _ => horizontal)).trans_eq ?_
  unfold φ
  rw [iteratedFDeriv_comp_add_right]
  change ‖iteratedFDeriv ℝ n f (horizontal x + joinBlocks (0, v))‖ = _
  rw [horizontal_add]

/-- For every horizontal degree and derivative order there is a summable
majorant independent of the horizontal point. -/
theorem slice_majorant {S : Set V} (hS : S ⊆ dualD4) (k n : ℕ) :
    ∃ b : S → ℝ, Summable b ∧ ∀ (v : S) (x : V),
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (slice f v.val) x‖ ≤ b v := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (8 + k, n)) le_rfl le_rfl f
  refine ⟨_, (summable_weight hS).mul_left
    (2 ^ (8 + k) * (Finset.Iic (8 + k, n)).sup
      (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f), fun v x => ?_⟩
  have hs : ‖joinBlocks (x, v.val)‖ ^ 2 = ‖x‖ ^ 2 + ‖v.val‖ ^ 2 :=
    norm_sq_joinBlocks _
  have hv : ‖v.val‖ ≤ ‖joinBlocks (x, v.val)‖ := by
    nlinarith [sq_nonneg ‖x‖, norm_nonneg (joinBlocks (x, v.val))]
  have hx : ‖x‖ ≤ 1 + ‖joinBlocks (x, v.val)‖ := by
    nlinarith [sq_nonneg ‖v.val‖, norm_nonneg (joinBlocks (x, v.val))]
  rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  refine le_trans ?_ (h (joinBlocks (x, v.val)))
  rw [← mul_assoc, pow_add]
  exact mul_le_mul (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hv 1) _)
    (pow_le_pow_left₀ (by positivity) hx _) (by positivity) (by positivity))
    (norm_deriv_slice_le f n v.val x) (by positivity) (by positivity)

variable {S : Set V}

/-- Absolute convergence at each horizontal point. -/
theorem summable_slice (hS : S ⊆ dualD4) (x : V) :
    Summable fun v : S => ‖slice f v.val x‖ := by
  obtain ⟨_, hb, h⟩ := slice_majorant f hS 0 0
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_) hb
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using h v x

/-- Summing the vertical slices of a Schwartz kernel preserves the
Schwartz class. The derivative of each order is computed term by term. -/
theorem schwartz_tsum (hS : S ⊆ dualD4) :
    ∃ a : 𝓢(V, ℂ), ∀ x, a x = ∑' v : S, slice f v.val x := by
  choose b hb hu using slice_majorant f hS
  let φ (v : S) := slice f v.val
  have hφ (v : S) : ContDiff ℝ (⊤ : ℕ∞) (φ v) := smooth_slice f v.val
  have hs (n : ℕ) (_ : (n : ℕ∞) ≤ ⊤) : Summable (b 0 n) := hb 0 n
  have hd (n : ℕ) (v : S) (x : V) (_ : (n : ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ n (φ v) x‖ ≤ b 0 n v := by
    simpa only [pow_zero, one_mul] using hu 0 n v x
  refine ⟨⟨fun x => ∑' v, φ v x, contDiff_tsum hφ hs hd, ?_⟩, fun _ => rfl⟩
  intro k n
  refine ⟨∑' v, b k n v, fun x => ?_⟩
  rw [iteratedFDeriv_tsum_apply hφ hs hd le_top x,
    ← norm_smul_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ k), ← tsum_const_smul'']
  refine tsum_of_norm_bounded (hb k n).hasSum fun v => ?_
  rw [norm_smul_of_nonneg (by positivity)]
  exact hu k n v x

theorem D4_subset : D4 ⊆ dualD4 := by
  rintro v ⟨z, hz, _⟩
  exact Or.inl ⟨z, hz⟩

variable {p : ℝ → ℝ}

/-- Apply the slice estimate to a real profile in squared length. -/
theorem summable_profile (hf : ∀ z, f z = (p (‖z‖ ^ 2) : ℂ)) (hS : S ⊆ dualD4) (x : V) :
    Summable fun v : S => p (‖x‖ ^ 2 + ‖v.val‖ ^ 2) := by
  apply Complex.summable_ofReal.mp
  simpa only [slice, hf, norm_sq_joinBlocks] using (summable_slice f hS x).of_norm

theorem schwartz_profile (hf : ∀ z, f z = (p (‖z‖ ^ 2) : ℂ)) (hS : S ⊆ dualD4) :
    ∃ a : 𝓢(V, ℂ), ∀ x, a x = ((∑' v : S, p (‖x‖ ^ 2 + ‖v.val‖ ^ 2)) : ℝ) := by
  obtain ⟨a, ha⟩ := schwartz_tsum f hS
  refine ⟨a, fun x => ?_⟩
  simp only [ha, slice, hf, norm_sq_joinBlocks, Complex.ofReal_tsum]

variable {g : Profiles}

/-- Both direct sums are Schwartz, with the factor of one third included in J. -/
theorem direct_schwartz (hg : RadialPair g) :
    ∃ a b : 𝓢(V, ℂ), (∀ x, a x = (F g (‖x‖ ^ 2) : ℂ)) ∧
      (∀ x, b x = (J g (‖x‖ ^ 2) : ℂ)) := by
  obtain ⟨f, hf, _⟩ := hg.schwartz
  obtain ⟨a, ha⟩ := schwartz_profile f hf D4_subset
  obtain ⟨b, hb⟩ := schwartz_profile f hf (show other ⊆ dualD4 from Set.sdiff_subset)
  refine ⟨a, (3 : ℂ)⁻¹ • b, ha, fun x => ?_⟩
  change (3 : ℂ)⁻¹ * b x = _
  rw [hb, J, Complex.ofReal_div, Complex.ofReal_ofNat, div_eq_inv_mul]

/-- The two dual sums are also Schwartz. -/
theorem dual_schwartz (hg : RadialPair g) :
    ∃ a b : 𝓢(V, ℂ), (∀ x, a x = (vertical g x : ℂ)) ∧
      (∀ x, b x = (remaining g x : ℂ)) := by
  obtain ⟨f, _, hf⟩ := hg.schwartz
  obtain ⟨a, ha⟩ := schwartz_profile (𝓕 f) hf D4_subset
  obtain ⟨b, hb⟩ := schwartz_profile (𝓕 f) hf (show other ⊆ dualD4 from Set.sdiff_subset)
  exact ⟨a, b, ha, hb⟩

/-- Restriction to a ray recovers continuity in squared length, including at zero. -/
theorem continuous_profile {a : 𝓢(V, ℂ)} (ha : ∀ x, a x = (p (‖x‖ ^ 2) : ℂ)) :
    ContinuousOn p (Set.Ici 0) := by
  let e : V := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have h : Continuous (fun t : ℝ => (a (Real.sqrt t • e)).re) :=
    Complex.continuous_re.comp (a.continuous.comp (Real.continuous_sqrt.smul continuous_const))
  refine h.continuousOn.congr fun t ht => ?_
  simp [ha, norm_smul, he, Real.norm_of_nonneg (Real.sqrt_nonneg t),
    Real.sq_sqrt (Set.mem_Ici.mp ht)]

/-- A horizontal Schwartz function is summable over any part of the reciprocal lattice. -/
theorem summable_restriction (a : 𝓢(V, ℂ)) (hS : S ⊆ dualD4) :
    Summable fun x : S => a x.val := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (8, 0)) le_rfl le_rfl a
  simp only [norm_iteratedFDeriv_zero] at h
  refine Summable.of_norm_bounded ((summable_weight hS).mul_left
    (2 ^ 8 * (Finset.Iic (8, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) a))
    fun x => ?_
  rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  exact h x.val

/-- The eight convergence conditions for the checkerboard identity follow
from the radial Schwartz representation alone. The equality is a separate input. -/
theorem shell_sums_of_identity (hg : RadialPair g)
    (heq : (∑' x : D4, F g (‖x.val‖ ^ 2)) + (∑' x : other, J g (‖x.val‖ ^ 2)) =
      (∑' x : D4, vertical g x.val) + (∑' x : other, remaining g x.val) / 3) :
    ShellSums g := by
  have ho : other ⊆ dualD4 := Set.sdiff_subset
  obtain ⟨f, hf, hd⟩ := hg.schwartz
  obtain ⟨a, b, ha, hb⟩ := direct_schwartz hg
  obtain ⟨c, d, hc, hd'⟩ := dual_schwartz hg
  refine ⟨?_, ?_, ?_, ?_, fun x => summable_profile f hf D4_subset x.val,
    fun x => summable_profile f hf ho x.val,
    fun x => summable_profile (𝓕 f) hd D4_subset x.val,
    fun x => summable_profile (𝓕 f) hd ho x.val, heq⟩
  · simpa only [ha, Complex.summable_ofReal] using summable_restriction a D4_subset
  · simpa only [hb, Complex.summable_ofReal] using summable_restriction b ho
  · simpa only [hc, Complex.summable_ofReal] using summable_restriction c D4_subset
  · simpa only [hd', Complex.summable_ofReal] using summable_restriction d ho

end SumSchwartz

variable {g : Profiles}

/-- The vertical series of the dual profile converges at every horizontal point. -/
theorem summable_vertical (hg : RadialPair g) (x : V) :
    Summable fun v : D4 => g.dual (‖x‖ ^ 2 + ‖v.val‖ ^ 2) := by
  obtain ⟨f, _, hf⟩ := hg.schwartz
  exact SumSchwartz.summable_profile (𝓕 f) hf SumSchwartz.D4_subset x

theorem summable_abs_vertical (hg : RadialPair g) (x : V) :
    Summable fun v : D4 => |g.dual (‖x‖ ^ 2 + ‖v.val‖ ^ 2)| :=
  (summable_vertical hg x).abs

/-- The two combinations appearing in the vertical Poisson identities. -/
theorem schwartz_sums (hg : RadialPair g) : Vertical.SchwartzSums g := by
  obtain ⟨a, b, ha, hb⟩ := SumSchwartz.direct_schwartz hg
  refine ⟨a + (3 : ℂ) • b, a - b, fun x => ?_, fun x => ?_⟩
  · change a x + 3 * b x = _
    rw [ha, hb, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  · change a x - b x = _
    rw [ha, hb, Complex.ofReal_sub]

/-- Continuity of both direct profiles on the nonnegative half-line. -/
theorem profile_continuity (hg : RadialPair g) : ProfileContinuity g := by
  obtain ⟨_, _, ha, hb⟩ := SumSchwartz.direct_schwartz hg
  exact ⟨SumSchwartz.continuous_profile ha, SumSchwartz.continuous_profile hb⟩

end Annular
