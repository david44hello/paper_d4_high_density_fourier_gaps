-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.FiberRows
import all FourierGaps.HeightCount
import all FourierGaps.LineWeights

/-!
# Uniform bounds for planar tests
Version 1.00. Unit boxes in the two horizontal coordinates have bounded
multiplicity on every flat fiber, independently of its transverse position.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierTransform
open scoped InnerProductSpace SchwartzMap Classical

set_option autoImplicit false

private theorem test_floor_bound (φ : Test) :
    ∃ w : ℤ → ℝ, Summable w ∧ 0 ≤ w ∧ ∀ x : ℝ, ‖φ x‖ ≤ w ⌊x⌋ := by
  let B := SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 2 0 φ
  have hdec (x : ℝ) : (1 + x ^ 2) * ‖φ x‖ ≤ B := by
    rw [add_mul, one_mul]
    refine add_le_add (SchwartzMap.norm_le_seminorm ℝ φ x) ?_
    simpa only [Real.norm_eq_abs, sq_abs] using
      SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 2 x
  have hB : 0 ≤ B := (hdec 0).trans' (by positivity)
  refine ⟨_, (lineWeight_int_summable.mul_left 3).mul_left B,
    fun k => by positivity, fun x => ?_⟩
  have hx : |x - (⌊x⌋ : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    linarith only [Int.lt_floor_add_one x]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lineWeight_le x _ hx) hB)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hdec x

variable {X : Config} {a u : Pair}

private def planarBox (u : Pair) (x : E4) : Label :=
  (⌊⟪u 0, x⟫_ℝ⌋, ⌊⟪u 1, x⟫_ℝ⌋)

private theorem planarBox_diameter (ha : LinearIndependent ℝ a) (hu : Axes a u)
    {x y : E4} (hxy : horizontal a (x - y)) (he : planarBox u x = planarBox u y) :
    ‖x - y‖ ≤ 2 := by
  have hcoord (k : Fin 2) (hk : ⌊⟪u k, x⟫_ℝ⌋ = ⌊⟪u k, y⟫_ℝ⌋) :
      ‖hcoords u (x - y) k • u k‖ ≤ 1 := by
    rw [norm_smul, hu.1.norm_eq_one, mul_one, Real.norm_eq_abs, hcoords, inner_sub_right]
    have hcast := congrArg (fun m : ℤ => (m : ℝ)) hk
    apply abs_le.mpr
    constructor <;> linarith only [hcast, Int.floor_le ⟪u k, x⟫_ℝ,
      Int.lt_floor_add_one ⟪u k, x⟫_ℝ, Int.floor_le ⟪u k, y⟫_ℝ,
      Int.lt_floor_add_one ⟪u k, y⟫_ℝ]
  rw [hu.eq_sum_hcoords ha hxy, Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ?_
  simpa only [one_add_one_eq_two] using
    add_le_add (hcoord 0 (congrArg Prod.fst he)) (hcoord 1 (congrArg Prod.snd he))

/-- The same bound works for all flat fibers, including the empty fiber.
Sites are counted with their multiplicities. -/
theorem planarValue_uniform_bound (ht : X.TranslationBounded)
    (ha : LinearIndependent ℝ a) (hu : Axes a u) (p : E4) (g h : Test) :
    ∃ K : ℝ, ∀ S : Set X.Site, Flat X S a →
      Summable (fun i : S => planarValue u g h (X.pos i.val - p)) ∧
      ‖∑' i : S, planarValue u g h (X.pos i.val - p)‖ ≤ K := by
  obtain ⟨N, hN⟩ := height_ball_sites ht 2
  obtain ⟨v, hv, hv0, hgv⟩ := test_floor_bound (𝓕 g)
  obtain ⟨w, hw, hw0, hhw⟩ := test_floor_bound (𝓕 h)
  let q (z : Label) := v z.1 * w z.2
  have hq : Summable q := hv.mul_of_nonneg hw hv0 hw0
  have hq0 (z : Label) : 0 ≤ q z := mul_nonneg (hv0 _) (hw0 _)
  refine ⟨∑' z, (N : ℝ) * q z, fun S hflat => ?_⟩
  let b (i : S) := planarBox u (X.pos i.val - p)
  let f (i : S) := planarValue u g h (X.pos i.val - p)
  have hf (i : S) : ‖f i‖ ≤ q (b i) := by
    unfold f planarValue
    rw [norm_mul]
    exact mul_le_mul (hgv _) (hhw _) (norm_nonneg _) (hv0 _)
  have hcard (z : Label) (t : Finset S) (hz : ∀ i ∈ t, b i = z) : t.card ≤ N := by
    rcases t.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp
    obtain ⟨s, hs, hmem⟩ := hN (X.pos j.val)
    refine le_trans (Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) hs
    intro i hi
    apply hmem
    have he : planarBox u (X.pos i.val - p) = planarBox u (X.pos j.val - p) :=
      (hz i hi).trans (hz j hj).symm
    simpa only [sub_sub_sub_cancel_right] using
      planarBox_diameter ha hu (by simpa only [sub_sub_sub_cancel_right] using hflat i j) he
  have hbound (s : Finset S) : (∑ i ∈ s, ‖f i‖) ≤ ∑' z, (N : ℝ) * q z := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := b)
      (fun i hi => Finset.mem_image_of_mem b hi)]
    refine le_trans ?_ ((hq.mul_left (N : ℝ)).sum_le_tsum (s.image b)
      (fun z _ => mul_nonneg (Nat.cast_nonneg _) (hq0 z)))
    refine Finset.sum_le_sum fun z _ => ?_
    let t := s.filter (fun i => b i = z)
    have hz (i) (hi : i ∈ t) : b i = z := (Finset.mem_filter.mp hi).2
    calc
      ∑ i ∈ t, ‖f i‖ ≤ ∑ _i ∈ t, q z :=
        Finset.sum_le_sum fun i hi => (hf i).trans_eq (congrArg q (hz i hi))
      _ = (t.card : ℝ) * q z := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * q z :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard z t hz)) (hq0 z)
  have hs := summable_of_sum_le (fun i => norm_nonneg (f i)) hbound
  exact ⟨hs.of_norm, (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le hbound)⟩

end Projected
