import Mathlib

/-! Scalar three-cut exclusions. Geometric support, true-angle clearance
and ordinary localized degree invariance remain paper inputs. -/
namespace SquarePeg.ThreeSupport

inductive Cell where
  | first | second | third
  deriving DecidableEq

def inCell (a b : ℝ) (k : Cell) (x : ℝ) : Prop :=
  match k with
  | .first => 0<x ∧ x<a
  | .second => a<x ∧ x<b
  | .third => b<x ∧ x<1

def forward (x y h : ℝ) : Prop :=
  y-x=h ∨ y-x=h-1

theorem no_two_rows {a b δ : ℝ}
    (hd : 0<δ) (ha : δ<a) (hb : δ<b-a) (hc : δ<1-b)
    (k l : Cell) {x0 y0 x1 y1 : ℝ}
    (hx0 : inCell a b k x0) (hy0 : inCell a b l y0)
    (hx1 : inCell a b k x1) (hy1 : inCell a b l y1)
    (ord : x0<y0 ↔ x1<y1)
    (lo : forward x0 y0 δ) (hi : forward x1 y1 (1-δ)) : False := by
  have dlt : δ<1 := by linarith
  unfold forward at lo hi
  rcases lo with h0 | h0 <;> rcases hi with h1 | h1
  · cases k <;> cases l <;>
      simp only [inCell] at hx0 hy0 hx1 hy1 <;>
      linarith [hx0.1,hx0.2,hy0.1,hy0.2,hx1.1,hx1.2,hy1.1,hy1.2]
  · have h : x0<y0 := by linarith
    have h' := ord.mp h
    linarith
  · have h : x1<y1 := by linarith
    have h' := ord.mpr h
    linarith
  · cases k <;> cases l <;>
      simp only [inCell] at hx0 hy0 hx1 hy1 <;>
      linarith [hx0.1,hx0.2,hy0.1,hy0.2,hx1.1,hx1.2,hy1.1,hy1.2]

theorem sector_omits {a b δ : ℝ}
    (hd : 0<δ) (ha : δ<a) (hb : δ<b-a) (hc : δ<1-b)
    (k l : Cell) (up : Bool) :
    (¬ ∃ x y, inCell a b k x ∧ inCell a b l y ∧
      (if up then x<y else y<x) ∧ forward x y δ) ∨
    (¬ ∃ x y, inCell a b k x ∧ inCell a b l y ∧
      (if up then x<y else y<x) ∧ forward x y (1-δ)) := by
  classical
  by_cases low : ∃ x y, inCell a b k x ∧ inCell a b l y ∧
      (if up then x<y else y<x) ∧ forward x y δ
  · right
    rintro ⟨x1,y1,hx1,hy1,o1,h1⟩
    obtain ⟨x0,y0,hx0,hy0,o0,h0⟩ := low
    apply no_two_rows hd ha hb hc k l hx0 hy0 hx1 hy1 _ h0 h1
    cases up
    · simp at o0 o1
      constructor <;> intro t <;> linarith
    · simp at o0 o1
      exact ⟨fun _ => o1,fun _ => o0⟩
  · exact Or.inl low

theorem other_role {d0 d1 d2 : ℤ}
    (h : (d0+d1+d2)%2=0) (h0 : d0%2=1) :
    (d1%2=1 ∧ d2%2=0) ∨ (d1%2=0 ∧ d2%2=1) := by omega

theorem positive_zero_middle {a b c : ℤ}
    (h : a+b+c=0) (hb : b=0) (avoid : ¬(a≠0 ∧ c≠0)) :
    a=0 ∧ b=0 ∧ c=0 := by omega

end SquarePeg.ThreeSupport
