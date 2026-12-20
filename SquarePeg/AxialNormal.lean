import SquarePeg.AxialRoute

/-! The exact reduced list when the signed count on QP is zero or one. -/
namespace SquarePeg.Axial
open FreeGroup

variable {i j : ℤ} {x : Hit} {w v : Row}

theorem Walk.split (h : Walk i j (w ++ x :: v)) :
    Walk i (src x) w ∧ Walk (dst x) j v := by
  induction w generalizing i with
  | nil => simpa only [List.nil_append,Walk] using h
  | cons y w ih =>
    rw [List.cons_append,Walk] at h
    obtain ⟨l,r⟩ := ih h.2
    exact ⟨by rw [Walk]; exact ⟨h.1,l⟩,r⟩

theorem Clean.left (c : Clean (w ++ v)) : Clean w := by
  intro p q z b e
  exact c p (q ++ v) z b (by rw [e];simp)

theorem Clean.right (c : Clean (w ++ v)) : Clean v := by
  intro p q z b e
  exact c (w ++ p) q z b (by rw [e];simp)

theorem single_cut (h : near w = [x]) :
    ∃ l r : Row, w = l ++ x :: r ∧ near l = [] ∧ near r = [] := by
  induction w with
  | nil => simp [near] at h
  | cons a w ih =>
    by_cases e : a.1.2 = true
    · have t : a = x ∧ near w = [] := by simpa [near,e] using h
      exact ⟨[],w, by simp [t.1],rfl,t.2⟩
    have hw : near w = [x] := by simpa [near,e] using h
    obtain ⟨l,r,f,g,k⟩ := ih hw
    exact ⟨a :: l,r,by rw [f,List.cons_append], (near_empty a l).mpr ⟨by simpa using e,g⟩,k⟩

def normal (k : ℤ) : Row := route 0 (k-1) ++ ((k,true),true) :: route k 0

theorem zero_case (h : Walk 0 0 w) (p : Peak (reduce w)) (t : credit w = 0) :
    reduce w = [] := by
  rw [credit_reduce] at t
  exact empty h.reduced (clean_reduce w) ((aligned_reduce h p).none t)

theorem unit_case (h : Walk 0 0 w) (p : Peak (reduce w)) (t : credit w = 1) :
    ∃ k, reduce w = normal k := by
  rw [credit_reduce] at t
  obtain ⟨k,e⟩ := (aligned_reduce h p).one t
  obtain ⟨l,r,g,nl,nr⟩ := single_cut e
  have a := h.reduced
  have c := clean_reduce w
  rw [g] at a c
  obtain ⟨a₁,a₂⟩ := a.split
  have l' : l = route 0 (k-1) := a₁.route c.left nl
  have r' : r = route k 0 := a₂.route c.right.tail nr
  exact ⟨k,by rw [g,l',r']; rfl⟩

/-- The same ordered test with nonzero coefficient witnesses the
entire normal form. Only this one test needs the peak condition. -/
theorem unit_test (h : Walk 0 0 w) (t : credit w = 1)
    (peak : ∀ v : Row, v = reduce w →
      (v.map Prod.fst).Chain' (· ≠ ·) → ordered w (v.map Prod.fst) ≠ 0 → Peak v) :
    ∃ k, reduce w = normal k ∧
      ((normal k).map Prod.fst).Chain' (· ≠ ·) ∧
      (ordered w ((normal k).map Prod.fst) = 1 ∨ ordered w ((normal k).map Prod.fst) = -1) := by
  obtain ⟨c,n⟩ := h.test
  have p : Peak (reduce w) := @peak _ rfl c (by rcases n with e | e <;> omega)
  obtain ⟨k,g⟩ := unit_case h p t
  exact ⟨k,g,by rw [← g]; exact ⟨c,n⟩⟩

end SquarePeg.Axial
