import SquarePeg.NestedProjection
import SquarePeg.NestedBrackets

/-! One child projection surrounds the other in the same real chart. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Exchange
variable {j o : Test} {K L : Set Plane} {p q : Plane} {b r c s l u : ℝ}

theorem bracket (e : ℝ) {S : Set Plane} (w : Transport.Joined j a p q d S)
    (f : Covers j a p q l u K) (m : z ∈ Ioo l u) :
    Brackets (project j a d e K) z := by
  obtain ⟨x,_,hx,v⟩ := f.2.1
  obtain ⟨y,_,hy,t⟩ := f.2.2.1
  have at0 (r : I) (h : Path.segment p q r ∈ K) :
      (project j a d e K ⟨_,h⟩).re = 0 := by
    change e * (base j (Path.segment p q r) - d) = 0
    rw [w.constant,sub_self,mul_zero]
  exact ⟨⟨⟨_,hx⟩,at0 _ hx,v.trans m.1⟩,⟨⟨_,hy⟩,at0 _ hy,m.2.trans t⟩⟩

theorem Families.position {T : Set Triple} (f : Families a b r c s d e z l u K L)
    (v : Parents a T) (m : (b,c,d) ∈ T) (n : (r,s,d) ∈ T)
    (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ)) :
    Shields (project Test.F a d e K) (project Test.E a d e L) ∨
    Shields (project Test.E a d e L) (project Test.F a d e K) := by
  have ne : e ≠ 0 := by rcases f.sign with rfl|rfl <;> norm_num
  obtain ⟨x,y⟩ := v.both h m n
  have i := f.first.1.actual
  have j := f.second.1.actual
  exact brackets (project_cont h _ _ _ i) (project_cont h _ _ _ j)
    (project_inj h (.inl rfl) ne i) (project_inj h (.inr rfl) ne j)
    (fun p => f.upper p.property) (fun p => f.lower p.property)
    (avoid h miss ne i j) (bracket e x f.first f.central) (bracket e y f.second f.central)

end SquarePeg.Nested
