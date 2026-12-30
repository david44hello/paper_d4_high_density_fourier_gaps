-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Directions
public import BallRigidity.ShellBound

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical SchwartzMap InnerProductSpace

theorem root_estimate {e δ f h b : ℝ} {N : ℕ} (D : Normalized e δ f N)
    (hh : 0 < h) (h1 : h ≤ 1/10) (hδ : 0 ≤ δ) (hd : δ ≤ h)
    {θ : 𝓢(E4, ℂ)} {A : Tensor} (hp : ProbeAt h θ) (he : StrainEstimate D h b θ A) :
    f < 12*δ + 12*h^2 + 47*b := by
  obtain ⟨hc, hs, h0, hpos⟩ := hp
  have hdir (v : E4) (hv : frequency v) : quad A v ≤ δ + h^2 + 2*b := by
    have hm : moment D.X v θ ≤ (δ + h^2)/2 + 10*h*loss D.X v θ :=
      (inward_moment hh h1 hδ hd D.gap v hv.1 θ hc hs h0 hpos).2
    linarith only [hm, he.phaseLoss v hv, he.direction v hv]
  have hq : |quad A D.root.val| ≤ 6*δ + 6*h^2 + 22*b := by
    linarith only [shell_bound he.symm he.trace hdir D.root.property]
  have hr : ‖D.root.val‖^2 = 2 := by
    simpa using (mem_d4Shell_iff.mp D.root.property).2
  have hx : D.X.pos (D.label D.vertex) = D.u D.vertex + D.root.val := by
    rw [Normalized.u, D.vertex_eq, sub_add_cancel]
  obtain ⟨hql, hqu⟩ := abs_le.mp hq
  obtain ⟨hel, heu⟩ := abs_le.mp he.edge
  refine lt_of_lt_of_le D.near ?_
  rw [hx, norm_add_sq_real, hr]
  apply abs_le.mpr
  constructor
  · linarith only [hql, hel, he.square, sq_nonneg ‖D.u D.vertex‖]
  · linarith only [hqu, heu, he.square]

end BallRigidity
