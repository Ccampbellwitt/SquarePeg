import SquarePeg.TransportAngle

/-! Compare paths that avoid one connected set of test points. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {W : I → ℂ}

open Encounter
open scoped ComplexConjugate

variable {V : I → ℂ} {S : Set ℂ} {R : ℂ}

theorem same_delta (c : Continuous W) (v : Continuous V)
    (e : W 0 = V 0) (f : W 1 = V 1) (b : IsPreconnected S)
    (p : Disjoint S (range W)) (q : Disjoint S (range V))
    {x y : ℂ} (m : x ∈ S) (n : y ∈ S) :
    around W x - around W y = around V x - around V y := by
  haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp b
  have g (t : S) : t.val ∉ range W := fun z => disjoint_left.mp p t.property z
  have h (t : S) : t.val ∉ range V := fun z => disjoint_left.mp q t.property z
  have a := move c continuous_subtype_val g
  have d := move v continuous_subtype_val h
  have k := same_shift a d (fun t => by
    rw [Mirror.inside_exp c (g t),Mirror.inside_exp v (h t),e,f]) ⟨x,m⟩ ⟨y,n⟩
  change around W x - around V x = around W y - around V y at k
  linarith

theorem symmetric (u : ‖R‖ = 1) (c : Continuous W) (e : W 0 = P) (f : W 1 = P*R)
    (b : IsPreconnected S) (p : Disjoint S (range W)) (q : MapsTo (swap R) S S)
    (m : Complex.I ∈ S) : around W R = around W Complex.I := by
  haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp b
  have g (t : S) : t.val ∉ range W := fun z => disjoint_left.mp p t.property z
  have h (t : S) : swap R t.val ∉ range W := fun z => disjoint_left.mp p (q t.property) z
  have a := move c continuous_subtype_val g
  have d := move c (continuous_const.mul (Complex.continuous_conj.comp continuous_subtype_val)) h
  have o (t : S) : Off R t.val :=
    ⟨fun z => g t ⟨0,e.trans z.symm⟩,fun z => g t ⟨1,f.trans z.symm⟩⟩
  have l (t : S) : Circle.exp (around W t.val) = Circle.exp (around W (swap R t.val)) := by
    rw [Mirror.inside_exp c (g t),Mirror.inside_exp c (h t),e,f,← inv_div,← cross_bearing (o t),
      ← inv_div (bearing (P - swap R t.val)),← cross_bearing (swap_off u (o t)),swap_cross u]
  have k := same_shift a d l ⟨Complex.I,m⟩ ⟨_,q m⟩
  change around W Complex.I - around W (swap R Complex.I) =
    around W (swap R Complex.I) - around W (swap R (swap R Complex.I)) at k
  rw [swap_twice u,swap_C] at k
  linarith

end SquarePeg.Transport
