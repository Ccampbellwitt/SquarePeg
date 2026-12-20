import SquarePeg.NestedShield

/-! Two bracketing continua in a closed half-plane must place a wall point of one behind the other. -/
noncomputable section
namespace SquarePeg.Nested
open Set
open scoped unitInterval

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {g : X → ℂ} {f : Y → ℂ}

def Brackets (g : X → ℂ) (z : ℝ) :=
  (∃ x, (g x).re = 0 ∧ (g x).im < z) ∧ (∃ x, (g x).re = 0 ∧ z < (g x).im)

theorem brackets {z : ℝ} (cg : Continuous g) (cf : Continuous f)
    (ig : Function.Injective g) (i : Function.Injective f)
    (r : ∀ x, 0 ≤ (g x).re) (s : ∀ x, 0 ≤ (f x).re)
    (h : ∀ x y, g x ≠ f y) (u : Brackets g z) (v : Brackets f z) :
    Shields g f ∨ Shields f g := by
  obtain ⟨⟨a,x,m⟩,⟨b,y,n⟩⟩ := u
  obtain ⟨⟨p,t,l⟩,⟨q,w,j⟩⟩ := v
  have ne : (g a).im ≠ (f p).im := fun e =>
    h a p (Complex.ext (x.trans t.symm) e)
  rcases lt_or_gt_of_ne ne with k|k
  · refine .inr ⟨cf,cg,ig,s,r,?_,p,t,⟨_,⟨b,rfl⟩,y,l.trans n⟩,⟨_,⟨a,rfl⟩,x,k⟩⟩
    rintro d ⟨c,e⟩
    exact h c d e
  refine .inl ⟨cg,cf,i,r,s,?_,a,x,⟨_,⟨q,rfl⟩,w,m.trans j⟩,⟨_,⟨p,rfl⟩,t,k⟩⟩
  rintro c ⟨d,e⟩
  exact h c d e.symm

end SquarePeg.Nested
