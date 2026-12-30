-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PacketData
public import BallRigidity.ConeCoercive
public import BallRigidity.ScreenExist
public import BallRigidity.TimeExist

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

structure Frame (n : E4) where
  normal : E4 → ℂ
  basis : Fin 4 → E4 → ℂ
  normal_form : ConeForm n n normal
  basis_form : ∀ j, ConeForm n (gridBasis j) (basis j)
  c : ℝ
  pos : 0 < c
  lower : ∀ u, c * latticeDist u ^ 2 ≤ (normal u).re

theorem frame_exists {n : E4} (hn : ‖n‖ = 1) : Nonempty (Frame n) := by
  obtain ⟨B,c,hB,hc,h⟩ := coercive_cone hn
  choose b hb using fun i => cone_lift hn (gridBasis i)
  exact ⟨B,b,hB,hb,c,hc,h⟩

def Screen.partialK (Q : Screen) (j : Fin 4) (z : E4) := fderiv ℝ Q.K z (gridBasis j)

namespace Frame
variable {n : E4} (V : Frame n) (T : TimeProfile) (Q : Screen)

def signal (P R : ℝ) (x u : E4) : ℂ :=
  V.normal u * packet n (amplDeriv T.A) Q.K P R x +
  ∑ j, ((P⁻¹ : ℝ):ℂ) * (V.basis j u * packet n T.A (Q.partialK j) P R x)

def effect (P R : ℝ) (x u : E4) : ℝ :=
  (V.signal T Q P R x u).re - 2*π*R *
    ((packet n T.A Q.K P R x).im - (packet n T.A Q.K P R (x-u)).im)

def Positive : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {P R : ℝ}, 1 ≤ P → 2 ≤ R → ∀ x u : E4,
    latticeDist u = ‖u‖ → coord n R x ≤ 1 →
    (if ‖x‖ ≤ R then c * ‖u‖^2 else 0) ≤
    V.effect T Q P R x u + (C/P^280)*atten P R x

def Remainder : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {P R : ℝ}, 1 ≤ P → 1 ≤ R → ∀ x u : E4,
    ‖u‖ ≤ 1 → |V.effect T Q P R x u| ≤ C * ‖u‖^2 * atten P R x

def SumControl {X : Config} (D : Fixed X n) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop, ∀ R : ℝ, P^64 ≤ R → ∀ y : E4, 0 ≤ ⟪y,n⟫_ℝ →
    let f := fun i => V.effect T Q P R (X.pos i-y) (D.u i)
    Summable f ∧ (∑' i, f i) ≤ C * spectralError P R

end Frame

end BallRigidity
