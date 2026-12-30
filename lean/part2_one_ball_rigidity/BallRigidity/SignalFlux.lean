-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SignalData
public import BallRigidity.Attenuation
public import BallRigidity.FixedIterate

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

private theorem flux_scalar {a b c d e P R L : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hp : 1 ≤ P) :
    a * spectralError P R + (b/P^280+c*L^2)*(d*(P*R)^4) ≤
      e * (((a+b*d+c*d)/e) * (P^4*L^2 + 1/P^270)*R^4) := by
  have hp0 : 0 < P := by linarith
  have hsmall : P^4/P^280 ≤ 1/P^270 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
    exact pow_le_pow_right₀ hp (by decide)
  have hlow := mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ b*d*R^4 by positivity)
  have hpos : 0 ≤ (a+b*d)*P^4*L^2*R^4 := by positivity
  have hpos' : 0 ≤ c*d*(1/P^270)*R^4 := by positivity
  rw [spectralError, ← mul_assoc e, ← mul_assoc e, mul_div_cancel₀ _ he.ne', mul_pow]
  simp only [div_eq_mul_inv] at hlow hpos' ⊢
  linarith only [hlow,hpos,hpos']

namespace Frame
variable {X : Config} {n : E4} (V : Frame n) (T : TimeProfile) (Q : Screen)

theorem flux (D : Fixed X n) (hgood : V.Positive T Q) (hrem : V.Remainder T Q)
    (hcontrol : V.SumControl T Q D) : D.Flux := by
  obtain ⟨e,b,he,hb,hpos⟩ := hgood
  obtain ⟨c,hc,hrm⟩ := hrem
  obtain ⟨a,ha,hsum⟩ := hcontrol
  obtain ⟨d,hd,hatt⟩ := atten_sum
  refine ⟨(a+b*d+c*d)/e, by positivity, ?_⟩
  filter_upwards [unitScale_top.eventually hsum, bigScale_top.eventually
    (eventually_ge_atTop 2)] with k hk hk'
  intro y hy R hR L hL hdeep F hF
  let P := unitScale k
  have hp : 1 ≤ P := unitScale_one k
  have hp0 : 0 < P := unitScale_pos k
  have hr : 2 ≤ R := hk'.trans hR
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  let f (i : X.Site) := V.effect T Q P R (X.pos i-y) (D.u i)
  let w (i : X.Site) := atten P R (X.pos i-y)
  let M := b/P^280+c*L^2
  have hm : 0 ≤ M := by unfold M; positivity
  obtain ⟨hf,hft⟩ := hk R hR y hy
  obtain ⟨hw,hwt⟩ := hatt X D.gap y P R hp hr1
  let g (i : X.Site) := f i + M*w i
  have hg : Summable g := hf.add (hw.mul_left M)
  have hw0 (i : X.Site) : 0 ≤ w i := by unfold w atten decay; positivity
  have hpoint (i : X.Site) : (if i ∈ F then e*‖D.u i‖^2 else 0) ≤ g i := by
    have hnearest : latticeDist (D.u i) = ‖D.u i‖ := by
      have hh := lattice_shift (D.u i) (D.label i)
      rw [show D.u i + (D.label i).val = X.pos i from sub_add_cancel _ _] at hh
      exact hh.symm.trans (D.nearest i)
    have hdist : coord n R (X.pos i-y) ≤ ‖X.pos i-y‖ / R := by
      apply div_le_div_of_nonneg_right _ hr0.le
      simpa only [D.unit,one_mul] using real_inner_le_norm n (X.pos i-y)
    by_cases h : coord n R (X.pos i-y) ≤ 1
    · refine le_trans ?_ ((hpos hp hr _ _ hnearest h).trans ?_)
      · split
        next hi => rw [if_pos (hF i hi)]
        next => split <;> positivity
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) (hw0 i))
    · have hin : R < ‖X.pos i-y‖ := by
        simpa only [one_mul] using (lt_div_iff₀ hr0).mp ((lt_of_not_ge h).trans_le hdist)
      rw [if_neg (fun hi => hin.not_ge (hF i hi))]
      have hi : R ≤ ⟪X.pos i,n⟫_ℝ := by
        have hcoord := (lt_div_iff₀ hr0).mp (lt_of_not_ge h)
        rw [one_mul, inner_sub_right, real_inner_comm (X.pos i) n, real_inner_comm y n] at hcoord
        linarith
      have hl := pow_le_pow_left₀ (norm_nonneg _) (hdeep i hi) 2
      have hcorr : c*‖D.u i‖^2 ≤ M :=
        (mul_le_mul_of_nonneg_left hl hc.le).trans (le_add_of_nonneg_left (by positivity))
      have hlower : |f i| ≤ M*w i :=
        (hrm hp hr1 _ _ (D.u_le i)).trans (mul_le_mul_of_nonneg_right hcorr (hw0 i))
      exact neg_le_iff_add_nonneg'.mp (neg_le_abs (f i) |>.trans hlower)
  have hg0 (i : X.Site) : 0 ≤ g i := by
    refine le_trans ?_ (hpoint i)
    split <;> positivity
  have hfinite : e*(∑ i ∈ F, ‖D.u i‖^2) ≤ ∑' i, g i := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (s := F) (g := g) ?_).trans (hg.sum_le_tsum F (fun i _ => hg0 i))
    intro i hi
    simpa only [if_pos hi] using hpoint i
  refine le_of_mul_le_mul_left (hfinite.trans ?_) he
  have htotal : (∑' i, g i) = (∑' i, f i) + M*(∑' i, w i) := by
    unfold g
    rw [Summable.tsum_add (show Summable f from hf) (show Summable (fun i => M*w i) from
      hw.mul_left M), tsum_mul_left]
  rw [htotal]
  exact (add_le_add hft (mul_le_mul_of_nonneg_left hwt hm)).trans
    (flux_scalar ha hb hc hd he hp)

end Frame

end BallRigidity
