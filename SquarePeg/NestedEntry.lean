import SquarePeg.NestedDescent

/-! # The original bracketing alternative supplies one step -/
noncomputable section
namespace SquarePeg.Nested
open Set SidePasting Transport Exchange Mirror

variable {γ : ℝ → ℂ} {a : Sectors γ} {j o : Test} {K L : Set Plane}
  {d e b r c s z l u : ℝ}

theorem Shields.layer (t : Shields (project j a d e K) (project o a d e L))
    (sign : e = 1 ∨ e = -1) (w : Opposing j o)
    (i : Protected j a K) (v : Protected o a L) : Layer a e j o K L := by
  have ne : e ≠ 0 := by rcases sign with rfl|rfl <;> norm_num
  have zero {l : Test} {U : Set Plane} (p : U) (h : (project l a d e U p).re = 0) :
      base l p.val = d := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ne)
  obtain ⟨p,x,⟨_,⟨r,rfl⟩,y,hi⟩,⟨_,⟨q,rfl⟩,z,lo⟩⟩ := t.wall
  exact ⟨sign,w,i,v,d,fun p hp => t.gx ⟨p,hp⟩,fun q hq => t.fy ⟨q,hq⟩,
    _,p.property,zero p x,_,q.property,zero q z,lo,_,r.property,zero r y,hi⟩

/-- An existing pair of covering families gives one of the two directions.
It does not assert that the next family attaches to its outer member. -/
theorem Families.layer {T : Set Triple} (f : Families a b r c s d e z l u K L)
    (v : Parents a T) (m : (b,c,d) ∈ T) (n : (r,s,d) ∈ T)
    (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ)) :
    Layer a e Test.F Test.E K L ∨ Layer a e Test.E Test.F L K := by
  rcases f.position v m n h miss with t|t
  · exact .inl (t.layer f.sign (.inl ⟨rfl,rfl⟩) f.first.1 f.second.1)
  exact .inr (t.layer f.sign (.inr ⟨rfl,rfl⟩) f.second.1 f.first.1)

end SquarePeg.Nested
end
