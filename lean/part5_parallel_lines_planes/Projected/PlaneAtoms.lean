-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Horizontal
public import Projected.PlaneGap
public import Projected.BoxArc
public import Projected.AffinePlane
public import FourierGaps.SliceMode

/-!
# Horizontal atoms and the affine offsets they determine
Version 1.00. The frequency is in ambient coordinates. Each origin is a site of its fiber.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line
open scoped InnerProductSpace Classical Matrix

def atomValue (b : Label → Pair) (a : Pair) (p : Label → E4) (y : E4) (z : Label) : ℂ :=
  if y ∈ planeDual a (b z) then phase4 (-y) (p z) else 0

variable {a d : Pair} {b : Label → Pair} {p : Label → E4} {X : Config} {f : X.Site → Label}

theorem atomValue_norm (z : Label) (y : E4) : ‖atomValue b a p y z‖ ≤ 1 := by
  unfold atomValue
  split
  · exact (phase_norm _ _).le
  · simp

theorem atomValue_nonzero (z : Label) (y : E4) :
    atomValue b a p y z ≠ 0 ↔ y ∈ planeDual a (b z) := by
  unfold atomValue
  split <;> simp_all only [phase4_nz, not_false_eq_true, ne_eq, not_true_eq_false]

/-- The character gives the two slopes and a separate integral correction at each site. -/
theorem phase_to_slope {y : E4} (h : ArcBox (fun z => phase4 (-y) (p z))) :
    ∃ r s : ℝ, ∀ z : Label, ∃ n : ℤ, ⟪y,p z - p (0,0)⟫_ℝ =
      (n:ℝ) + r*(z.1:ℝ) + s*(z.2:ℝ) := by
  obtain ⟨r,_,s,_,he⟩ := h.character (fun _ => phase_norm _ _)
  refine ⟨-r,-s,fun z => ?_⟩
  have hi : ∃ n : ℤ, ⟪-y,p z⟫_ℝ - (⟪-y,p (0,0)⟫_ℝ + r*(z.1:ℝ) + s*(z.2:ℝ)) = (n : ℝ) := by
    rw [← exp_two_pi_I_mul_real_eq_one_iff, Complex.ofReal_sub, mul_sub,
      Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    change phase4 (-y) (p z) = _
    rw [he]
    unfold phase4 freq
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  obtain ⟨n,hn⟩ := hi
  refine ⟨-n,?_⟩
  rw [inner_sub_right,Int.cast_neg,← hn,inner_neg_left,inner_neg_left]
  ring

theorem atom_affine {p₀ : E4} (ha : LinearIndependent ℝ a) (hd : InPlane a d)
    (hvol : area a * area d = 1/2) (hf : Coordinates X a p₀ f)
    (ho : ∀ z, ∃ i : {j // f j = z}, X.pos i.val = p z)
    (hen : ∀ z, Enumerates X {i | f i = z} (p z) d)
    (hbox : ∀ i, ArcBox (fun z => phase4 (-(d i)) (p z))) : Single X := by
  choose r s n hn using fun i => phase_to_slope (hbox i)
  have ht : horizontal a (p (0,0) - p₀) := by
    obtain ⟨i,hi⟩ := ho (0,0)
    rw [← hi]
    intro k
    fin_cases k
    · simpa [i.property] using (hf i.val).1
    · simpa [i.property] using (hf i.val).2
  refine single_of_affine_plane ha hd.1 hd.2 hvol hf (p (0,0)) ht (fun k => ![r k, s k]) ?_
  intro z
  obtain ⟨e,he⟩ := hen z
  let w : Label := (n 0 z,n 1 z)
  refine ⟨(Equiv.subRight w).trans e, fun l => ?_⟩
  change ⟪d 0,X.pos (e (l-w)).val - p (0,0)⟫_ℝ = (l.1:ℝ) + r 0 * z.1 + s 0 * z.2 ∧
    ⟪d 1,X.pos (e (l-w)).val - p (0,0)⟫_ℝ = (l.2:ℝ) + r 1 * z.1 + s 1 * z.2
  rw [← sub_add_sub_cancel (X.pos _) (p z) (p (0,0)), inner_add_right, inner_add_right,
    (he _).1,(he _).2,hn,hn]
  simp only [w, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  constructor <;> ring

/-- A common point of two occurrence sets, without assuming full occupancy for either label. -/
theorem atom_intersection {x y : E4} (hx : ArcBox (atomValue b a p x))
    (hy : ArcBox (atomValue b a p y)) (i j : Label) (hi : x ∈ planeDual a (b i))
    (hj : y ∈ planeDual a (b j)) :
    ∃ k, x ∈ planeDual a (b k) ∧ y ∈ planeDual a (b k) := by
  obtain ⟨z,hu,hv⟩ := hx.intersection hy
    ⟨i,(atomValue_nonzero i x).mpr hi⟩ ⟨j,(atomValue_nonzero j y).mpr hj⟩
  exact ⟨z, (atomValue_nonzero _ _).mp hu, (atomValue_nonzero _ _).mp hv⟩

end Projected
