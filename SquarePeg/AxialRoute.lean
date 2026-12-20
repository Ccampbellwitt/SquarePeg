import SquarePeg.AxialSum

/-! A reduced stretch of far hits is the monotone route between
its two cells. It has length exactly their integer distance. -/
namespace SquarePeg.Axial

def edge (i : ℤ) (b : Bool) : Hit := ((if b then i+1 else i,false),b)

def flight (i : ℤ) (b : Bool) : ℕ → Row
  | 0 => []
  | n+1 => edge i b :: flight (i + sign b) b n

def route (i j : ℤ) : Row := flight i (decide (i < j)) (j-i).natAbs

variable {i j : ℤ} {x : Hit} {w : Row}

theorem near_empty (x : Hit) (w : Row) :
    near (x :: w) = [] ↔ x.1.2 = false ∧ near w = [] := by
  by_cases f : x.1.2 = true <;> simp [near, f]

private theorem from_edge (h : i = src x) (f : x.1.2 = false) :
    x = edge i x.2 ∧ dst x = i + sign x.2 := by
  rcases x with ⟨⟨k,a⟩,_ | _⟩ <;> simp_all [src,dst,edge,sign]; omega

theorem Walk.flight (h : Walk i j (x :: w)) (c : Clean (x :: w))
    (n : near (x :: w) = []) :
    x :: w = Axial.flight i x.2 (w.length+1) ∧
    j = i + ((w.length : ℤ)+1) * sign x.2 := by
  induction w generalizing i x with
  | nil =>
    rw [Walk,Walk] at h
    have e := from_edge h.1 ((near_empty x []).mp n).1
    simp only [List.length_nil, Axial.flight, List.cons.injEq, and_true]
    exact ⟨e.1,by simpa [← h.2] using e.2⟩
  | cons y w ih =>
    rw [Walk] at h
    obtain ⟨f,n'⟩ := (near_empty x _).mp n
    obtain ⟨eq,d⟩ := from_edge h.1 f
    obtain ⟨q,r⟩ := ih h.2 c.tail n'
    have k := h.2
    rw [Walk] at k
    have g := same_class c k.1 (f.trans ((near_empty y _).mp n').1.symm)
    rw [← g,d] at q r
    refine ⟨?_,?_⟩
    · rw [Axial.flight,List.length_cons]
      exact congrArg₂ List.cons eq q
    · rw [r, List.length_cons]
      push_cast
      ring

theorem Walk.route (h : Walk i j w) (c : Clean w) (n : near w = []) :
    w = Axial.route i j := by
  cases w with
  | nil =>
    rw [Walk] at h
    subst j
    simp [Axial.route,Axial.flight]
  | cons x w =>
    obtain ⟨eq,d⟩ := h.flight c n
    have q : decide (i < j) = x.2 ∧ (j-i).natAbs = w.length+1 := by
      cases g : x.2 <;> simp [sign,g] at d ⊢ <;> omega
    rw [Axial.route,q.1,q.2]
    exact eq

theorem empty (h : Walk i i w) (c : Clean w) (n : near w = []) : w = [] := by
  rw [h.route c n]
  simp [route,flight]

end SquarePeg.Axial
