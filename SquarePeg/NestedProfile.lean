import SquarePeg.NestedSimultaneous

/-! One connected matching for the three outer witnesses, over the entire inner continuum. -/
noncomputable section
namespace SquarePeg.Nested
open Set
open scoped unitInterval

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {g : X → ℂ} {f : Y → ℂ}

structure Profile (p q lo hi : ℂ) : Prop where
  far : p.re < q.re
  exact_height : p.im = q.im
  left : p.re = lo.re
  below : lo.im < p.im
  right : p.re = hi.re
  above : p.im < hi.im

theorem profile {p q lo hi : ℂ} (a : Beyond p q 1)
    (b : Beyond p lo (-Complex.I)) (c : Beyond p hi Complex.I) :
    Profile p q lo hi := by
  obtain ⟨x,hx,rfl⟩ := a
  obtain ⟨y,hy,rfl⟩ := b
  obtain ⟨z,hz,rfl⟩ := c
  constructor <;> simp [Complex.mul_re,Complex.mul_im] <;> linarith

abbrev Four (X Y : Type*) := X × Y × Y × Y

theorem Shields.profile [CompactSpace X] [ConnectedSpace X] [CompactSpace Y] [ConnectedSpace Y]
    (s : Shields g f) :
    ∃ S : Set (Four X Y), Projects S ∧
      ∀ p ∈ S, Profile (g p.1) (f p.2.1) (f p.2.2.1) (f p.2.2.2) := by
  obtain ⟨A,i,a⟩ := s.ray_hits (w := fun _ => Complex.I) continuous_const
    (by simp) (fun _ => Complex.I_ne_zero)
  obtain ⟨B,j,b,_⟩ := i.extend s (w := -Complex.I) (by simp) (neg_ne_zero.mpr Complex.I_ne_zero)
  obtain ⟨S,k,c,_⟩ := j.extend s (w := 1) (by simp) one_ne_zero
  refine ⟨S,k,fun p m => ?_⟩
  obtain ⟨q,t⟩ := c p m
  obtain ⟨r,v⟩ := b _ q
  exact Nested.profile t v (a _ r)

end SquarePeg.Nested
