-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.RowLabels
public import Projected.RowEntry
public import Projected.ArrayCompact
public import Projected.ArrayIdentify

/-!
# Compact arrays of rows
Version 1.10. Normalize each shift once and keep all translated columns and all repeated row labels.
-/
@[expose] public section
noncomputable section
namespace Projected.RowArray
open D4GaussianOptimality FourierGaps Filter
open scoped Topology InnerProductSpace Classical

private def reindex {I : Type} (r : I → ℤ) : I × ℤ ≃ I × ℤ where
  toFun u := (u.1,u.2 + r u.1)
  invFun u := (u.1,u.2 - r u.1)
  left_inv u := by simp
  right_inv u := by simp

private theorem assemble {X : Config} {F : Family} {I : Type} (f : X.Site → I × ℤ)
    (l : I ≃ Live F) (r : I → ℤ)
    (h : ∀ i m, ∃ e : Label ≃ {x // f x = (i,m+r i)},
      ∀ z, X.pos (e z).val = site F (l i).val m z) : Represents F X := by
  have hs (z : I × ℤ) : ∃ e : Label ≃ {x // f x = z},
      ∀ w, X.pos (e w).val = site F (l z.1).val (z.2 - r z.1) w := by
    obtain ⟨i,m⟩ := z
    have hw := h i (m-r i)
    rw [sub_add_cancel] at hw
    exact hw
  choose d hd using hs
  let T := (Equiv.sigmaEquivProdOfEquiv (fun z => (d z).symm)).symm.trans (Equiv.sigmaFiberEquiv f)
  let U := (Equiv.prodCongr l.symm (Equiv.refl (ℤ × Label))).trans
    ((Equiv.prodAssoc I ℤ Label).symm.trans
      ((Equiv.prodCongr (reindex r) (Equiv.refl Label)).trans T))
  refine ⟨U,fun i m z => ?_⟩
  change X.pos (d (l.symm i,m+r (l.symm i)) z).val = _
  rw [hd]
  simp

theorem encode {Y : ℕ → Config} (R : ∀ n, RawRows (Y n))
    {C D : ℝ} {N : ℕ → ℕ} (hC : ∀ n, (R n).C = C) (hD : ∀ n, (R n).d ≤ D)
    (hN : ∀ n j : ℕ, ((Y n).window (j:ℝ)).card ≤ N j) :
    ∃ (M : ℕ → ℕ) (K : Index → ℤ → ℝ) (F : ℕ → Family),
      (∀ n, Bounded C D K (F n)) ∧
      (∀ n, Valid M C (R n).δ (R n).d (R n).a (F n)) ∧
      ∀ n, Represents (F n) (Y n) := by
  obtain ⟨M,hM⟩ := RawRows.labels R hC hD hN
  obtain ⟨K,hK,hEntry⟩ := RawRows.rowEntry R hC hD hN
  suffices h : ∀ n, ∃ F : Family, Bounded C D K F ∧
      Valid M C (R n).δ (R n).d (R n).a F ∧ Represents F (Y n) by
    choose F hb hv he using h
    exact ⟨M,K,F,hb,hv,he⟩
  intro n
  obtain ⟨l,r,hl⟩ := hM n
  let H (i : (R n).I) := ⟪(R n).a 1,(R n).p⟫_ℝ + (R n).h i
  let T (i : (R n).I) := ⟪(R n).a 0,(R n).p⟫_ℝ + (R n).t i + (R n).d * (r i:ℝ)
  choose p b hp hk hx hy hh hv he using fun i m =>
    hEntry n i (l i) (r i) m (hl i).2.1 (hl i).2.2.2
  let F : Family := fun w => if h : w ∈ Set.range l then
    (true,H h.choose,T h.choose,fun m => (p h.choose m,b h.choose m))
    else (false,0,0,fun _ => (0,0))
  have heq (i : (R n).I) :
      F (l i) = (true,H i,T i,fun m => (p i m,b i m)) := by
    have hi := Set.mem_range_self (f := l) i
    unfold F
    rw [dite_eq_left hi,l.injective hi.choose_spec]
  have hmem (w) (hw : live F w) : w ∈ Set.range l := by
    by_contra h
    unfold live F at hw
    rw [dite_eq_right h] at hw
    contradiction
  have hpos := (R n).dpos.trans_le (hD n)
  have hbound : Bounded C D K F := by
    intro w
    by_cases h : w ∈ Set.range l
    · obtain ⟨i,rfl⟩ := h
      refine ⟨?_,?_,fun m => ⟨?_,?_⟩⟩
      · rw [height,heq]; exact (hl i).2.1
      · rw [offset,heq]; exact (hl i).2.2.2.trans (hD n)
      · rw [point, heq]
        change ‖p i m‖ ≤ _
        exact (hp i m).trans (by gcongr; exact (hl i).2.1; exact hD n; exact hD n)
      · rw [basis,heq]; exact hk i m
    · simp only [height,offset,point,basis,F,dite_eq_right h,abs_zero,norm_zero]
      exact ⟨Nat.cast_nonneg _, hpos.le, fun m => ⟨by positivity,hK _ _⟩⟩
  have hvalid : Valid M C (R n).δ (R n).d (R n).a F := by
    refine ⟨(R n).ortho,(R n).δpos,(R n).dpos,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      intro w hw
      obtain ⟨i,rfl⟩ := hmem w hw
      try simp only [height,offset,point,basis,heq]
    · exact (hl i).1
    · exact (hl i).2.1
    · exact (hl i).2.2.1
    · exact (hl i).2.2.2
    · exact hx i
    · exact hy i
    · exact hh i
    · exact hv i
    · exact hp i
  let L : (R n).I ≃ Live F := Equiv.ofBijective
    (fun i => ⟨l i, by simp [live,heq]⟩)
    ⟨fun _ _ h => l.injective (congrArg Subtype.val h),fun w => by
      obtain ⟨i,hi⟩ := hmem _ w.property
      exact ⟨i,Subtype.ext hi⟩⟩
  refine ⟨F,hbound,hvalid,assemble (R n).f L r ?_⟩
  intro i m
  obtain ⟨e,h⟩ := he i m
  refine ⟨e,fun z => ?_⟩
  change _ = site F (l i) m z
  rw [site,point,basis,heq]
  exact h z

end Projected.RowArray
