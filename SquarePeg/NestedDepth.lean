import SquarePeg.NestedProfile

/-! One strict maximum-depth order for all paired projections of the same two sets. -/
noncomputable section
namespace SquarePeg.Nested
open Set
open scoped unitInterval

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [CompactSpace X] [ConnectedSpace X] [CompactSpace Y] [ConnectedSpace Y]
  {g : X → ℂ} {f w : Y → ℂ}

theorem Shields.beyond (s : Shields g f) (x : X) : ∃ y, (g x).re < (f y).re := by
  obtain ⟨S,k,p⟩ := s.profile
  obtain ⟨y,v⟩ := k.onto x
  exact ⟨_,(p _ v).far⟩

theorem Shields.no_reverse (s : Shields g f)
    (c : Continuous w) (e : ∀ y, (w y).re = (f y).re)
    (i : Function.Injective g) (h : ∀ y, w y ∉ range g)
    (y : Y) : ¬ Wall (range g) (w y) := by
  intro m
  have t : Shields w g := ⟨c,s.inner,i,fun y => (e y).symm ▸ s.fy y,s.gx,h,y,m⟩
  obtain ⟨x,_,v⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (Complex.continuous_re.comp s.inner).continuousOn
  obtain ⟨a,b⟩ := s.beyond x
  obtain ⟨u,l⟩ := t.beyond a
  rw [e] at l
  exact not_lt.mpr (v (mem_univ u)) (b.trans l)

end SquarePeg.Nested
