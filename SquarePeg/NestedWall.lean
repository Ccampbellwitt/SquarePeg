import SquarePeg.NestedFour

/-! Right vertices at the original wall and the order forced by a central reading. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Exchange
variable {j o : Test} {K L : Set Plane} {p q : Plane} {b r c s l u : ℝ}

theorem plus_leg (b r d : ℝ) (x : I) :
    leg Test.F (Path.segment (d,b) (d,r) x) = seg b r x := by
  norm_num [leg,Test.sign,Path.segment_apply,AffineMap.lineMap_apply_module,seg]
  ring

theorem minus_leg (c s d : ℝ) (x : I) :
    leg Test.E (Path.segment (c,d+1) (s,d+1) x) = seg c s x := by
  norm_num [leg,Test.sign,Path.segment_apply,AffineMap.lineMap_apply_module,seg]
  ring

def Directed (a : Sectors γ) (K L : Set Plane) :=
  (∀ p ∈ K, leg Test.F p < reading Test.F a p) ∧
  (∀ p ∈ L, reading Test.E a p < leg Test.E p)

theorem Families.directed (f : Families a b r c s d e z l u K L)
    (br : b < r) (cs : c < s) (m : z ∈ Icc r c) : Directed a K L := by
  constructor
  · rcases f.first.1.order with h|h
    · obtain ⟨x,hx,v,t⟩ := f.first.2.2.1
      have i := h _ v
      rw [plus_leg] at i
      linarith [(seg_strict br hx).2,m.1,f.central.2]
    exact h
  rcases f.second.1.order with h|h
  · exact h
  obtain ⟨x,hx,v,t⟩ := f.second.2.1
  have i := h _ v
  rw [minus_leg] at i
  linarith [(seg_strict cs hx).1,m.2,f.central.1]

def LegRange (j : Test) (K : Set Plane) (d b r : ℝ) :=
  ∀ p ∈ K, base j p = d → leg j p ∈ Ioo b r

theorem Families.wall {T : Set Triple} (f : Families a b r c s d e z l u K L)
    (br : b < r) (cs : c < s)
    (v : Parents a T) (m : (b,c,d) ∈ T) (n : (r,s,d) ∈ T) (h : Calibrated a) :
    LegRange Test.F K d b r ∧ LegRange Test.E L d c s := by
  obtain ⟨w,t⟩ := v.both h m n
  constructor
  · intro p i k
    obtain ⟨x,rfl⟩ := f.edgeF p i k
    rw [plus_leg]
    exact seg_strict br (w.interior ((a.boundary _).mpr (f.first.1.actual i).2))
  intro p i k
  obtain ⟨x,rfl⟩ := f.edgeE p i k
  rw [minus_leg]
  exact seg_strict cs (t.interior ((a.boundary _).mpr (f.second.1.actual i).2))

end SquarePeg.Nested
