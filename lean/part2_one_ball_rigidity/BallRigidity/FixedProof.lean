-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SignalFlux
public import BallRigidity.SignalPositive
public import BallRigidity.SignalSum
public import BallRigidity.SignalLabels
public import BallRigidity.ToneCone
public import BallRigidity.ToneCompare
public import BallRigidity.SignalShift
public import BallRigidity.PacketTaylor

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

namespace Frame
variable {X : Config} {n : E4} (V : Frame n) (T : TimeProfile) (Q : Screen)

theorem remainder (hn : ‖n‖ = 1) : V.Remainder T Q := by
  obtain ⟨C,hC,h⟩ := V.signal_shift T Q
  obtain ⟨B,hB,hb⟩ := packet_taylor hn T Q
  refine ⟨C+2*π*B,by positivity,?_⟩
  intro P R hp hr x u hu
  have hi := (Complex.abs_im_le_norm _).trans (hb hp hr x u hu)
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at hi
  have h₁ := abs_le.mp (h hp hr x u)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hi).1 (by positivity : 0 ≤ 2*π)
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hi).2 (by positivity : 0 ≤ 2*π)
  unfold effect
  exact abs_le.mpr (by constructor <;> linarith only [h₁.1,h₁.2,h₂,h₃])

theorem control (D : Fixed X n) : V.SumControl T Q D := by
  have h0 := cone_test D T.reg' Q.band Q.kernel_decay V.normal_form
  have hb (j : Fin 4) : coneSmall D (V.basis j) T.A (Q.partialK j) :=
    cone_test D T.reg (Q.deriv_band (gridBasis j)) (Q.grad_decay (gridBasis j)) (V.basis_form j)
  exact V.effect_sum T Q D (compare_test D T.reg Q.band Q.kernel_decay)
    (V.signal_sum T Q D h0 hb)

end Frame

theorem fixed_rigidity : FixedRigidity := by
  apply fixed_of_flux
  intro X n D
  obtain ⟨V⟩ := frame_exists D.unit
  obtain ⟨T⟩ := time_exists
  obtain ⟨Q⟩ := screen_exists
  exact V.flux T Q D (V.positive T Q D.unit) (V.remainder T Q D.unit) (V.control T Q D)

theorem half_space (hk : DLMK_Kissing24) : ∃ e : ℝ, 0 < e ∧ HalfSpace e :=
  half_from_fixed hk fixed_rigidity

end BallRigidity
