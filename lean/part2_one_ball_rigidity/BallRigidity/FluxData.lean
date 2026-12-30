-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.TimeData
public import BallRigidity.ConeData

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

def Bandlimited (K : E4 → ℂ) : Prop :=
  ∃ θ : Probe4, HasCompactSupport θ ∧ ∀ x, (𝓕 θ) x = K x

def realBand (Q : E4 → ℝ) : Prop := Bandlimited (fun x => (Q x : ℂ))

/-- A positive bandlimited cutoff with extra derivative control close to its zeros. -/
structure Screen where
  K : E4 → ℝ
  q : E4 → ℝ
  D : ℝ
  c : ℝ
  pos : 0 < D
  lower_pos : 0 < c
  lower : ∀ x, ‖x‖ ≤ 1 → c ≤ K x
  decay : SmoothDecay 1 D K
  q_nonneg : ∀ x, 0 ≤ q x
  power : ∀ x, K x = q x ^ 300
  slope : ∀ x, ‖fderiv ℝ K x‖ ≤ D * (q x)^299 * BallRigidity.decay 1 x 12
  band : realBand K
  deriv_band : ∀ v : E4, realBand (fun x => fderiv ℝ K x v)

structure TimeProfile where
  A : ℝ → ℂ
  reg : rapid A
  reg' : rapid (amplDeriv A)
  C : ℝ
  c : ℝ
  pos : 0 < C
  lower_pos : 0 < c
  value : ∀ t, ‖superpose A t‖ ≤ C
  slope : ∀ t, ‖superpose (amplDeriv A) t‖ ≤ C
  remainder : ∀ t h : ℝ,
    ‖superpose A (t-h) - superpose A t + (h:ℂ)*superpose (amplDeriv A) t‖ ≤ C*h^2
  late : ∀ t, t ≤ 3/2 → (superpose A t).im = 0 ∧ (superpose (amplDeriv A) t).im = 0
  small : ∀ t, t ≤ 1 → |(superpose A t).re| ≤ C / (2-t)^301
  lower : ∀ t, t ≤ 1 → c / (2-t)^302 ≤ (superpose (amplDeriv A) t).re

def loc (P R : ℝ) (x : E4) : E4 := (P*R)⁻¹ • x
def coord (n : E4) (R : ℝ) (x : E4) : ℝ := ⟪n,x⟫_ℝ / R

def packet (n : E4) (A : ℝ → ℂ) (Q : E4 → ℝ) (P R : ℝ) (x : E4) : ℂ :=
  superpose A (coord n R x) * (Q (loc P R x) : ℂ)

def packetGrad (n : E4) (A : ℝ → ℂ) (Q : E4 → ℝ) (P R : ℝ) (x u : E4) : ℂ :=
  packet n (amplDeriv A) Q P R x * (⟪n,u⟫_ℝ : ℂ) +
  superpose A (coord n R x) * ((P⁻¹ * fderiv ℝ Q (loc P R x) u : ℝ) : ℂ)

def atten (P R : ℝ) (x : E4) : ℝ := decay 1 (loc P R x) 12

end BallRigidity
