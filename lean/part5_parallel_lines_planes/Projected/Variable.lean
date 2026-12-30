-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.VarClose
public import Projected.RowSignal
public import Projected.RowAssembly

/-!
# Independent row steps
Version 1.00. The integer heights persist without any area bound. Every limiting fiber is a full planar coset.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps Filter
open scoped InnerProductSpace Classical Topology

theorem Rows.signal {X : Config} (G : Rows X) (hg : X.UnitGap) : G.Signal :=
  fun j _ hu _ _ hgc hhc _ hD h0 _ hd _ hA =>
    G.row_signal (G.row_test_identity hg) j hu hgc hhc hD h0 hd hA

theorem Rows.affine_layers {X : Config} (G : Rows X) (hg : X.UnitGap)
    (hb : ∀ m j, Bravais X (G.fiber m j) G.a) : AffineRows X (1/G.b) :=
  G.affine hg (G.signal hg) hb

def VariableGrid.asRows (G : VariableGrid) {X : Config} {f : X.Site → Label}
    (hf : G.Coordinates X f) : Rows X where
  a := G.a
  p := G.p
  f := f
  t := G.t
  q := G.q
  b := 1
  ortho := G.orthonormal
  bpos := zero_lt_one
  ble := le_rfl
  low j := (G.bounds j).1
  high j := (G.bounds j).2
  first i := (hf i).1
  second i := by rw [one_mul]; exact (hf i).2

theorem variable_limit : VariableStep := by
  intro _ X t Z _ hx hv _ hg
  obtain ⟨s,g,G,l,f,hs,hg',hY,hB,hf,_,_⟩ := variableGrid_limit_subseq
    (fun n => (hx n).2) hv
  let R := G.asRows hf
  have full (z : Label) : FullFiber Z {i | f i = z} G.a ∧ Nonempty {i // f i = z} := by
    rcases z with ⟨m,j⟩
    have hp : 0 < R.radiusSq j := by linarith [R.radiusSq_gt j]
    exact (R.disk_gap (R.row_test_identity hg) m j).fullFiber_and_nonempty (R.density_pos j)
      hp G.orthonormal.linearIndependent
  have hb := hg'.bravais_of_full (hv.comp hs.tendsto_atTop) hY hB hf full
  have h := R.affine_layers hg (fun m j => hb (m,j))
  change AffineRows Z (1 / 1) at h
  rwa [div_one] at h

/-- Theorem 2, second class. The bounds are absolute, including the
endpoint 24/25 and arbitrary horizontal Bravais lattices or empty fibers. -/
theorem variable_rows : Stable (competitors VariableRows) := by
  have h := Limiting.gap variable_limit
    (fun _ ht hg hr => hr.rigid zero_lt_one (by norm_num) ht hg)
  exact (stable_at_some_step h).choose_spec

theorem comparison_two_of_fixed (h : FixedStep) : MainTwo :=
  comparison_two_of_steps h variable_limit

end Projected
