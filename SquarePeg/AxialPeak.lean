import SquarePeg.AxialWalk

/-!
# The effect of excluding a strict radial peak

The hypothesis applies only to the retained list. X occupies the
near segment and Z the far segment, so an X,Z,X triple forces
three equal levels by the geometric peak test.
-/
namespace SquarePeg.Axial

def Peak (w : Row) := ∀ {a b c : Hit}, [a,b,c].Sublist w →
  a.1.2 = true → b.1.2 = false → c.1.2 = true →
    a.1.1 = b.1.1 ∧ b.1.1 = c.1.1

def Aligned (w : Row) := ∀ a ∈ w, a.1.2 = true →
  ∀ b ∈ w, b.1.2 = true → a.2 = b.2

variable {w : Row} {i j : ℤ} {x y : Hit}

theorem Peak.tail (p : Peak (x :: w)) : Peak w :=
  fun h => p (h.cons x)

theorem same_class (c : Clean (x :: y :: w)) (d : dst x = src y)
    (e : x.1.2 = y.1.2) : x.2 = y.2 :=
  (same_iff d).mpr (fun h => c.adjacent d (Prod.ext h e))

private theorem two_flips {a b c : Bool} (e : a ≠ b) (f : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem next_same (h : Walk i j (x :: w)) (c : Clean (x :: w))
    (p : Peak (x :: w)) (a : x.1.2 = true) (m : y ∈ w) (b : y.1.2 = true) :
    ∃ z ∈ w, z.1.2 = true ∧ x.2 = z.2 := by
  cases w with
  | nil => cases m
  | cons t w =>
    rw [Walk,Walk] at h
    by_cases r : t.1.2 = true
    · exact ⟨t,by simp,r,same_class c h.2.1 (a.trans r.symm)⟩
    have f : t.1.2 = false := by simpa using r
    have my : y ∈ w := (List.mem_cons.mp m).resolve_left (by rintro rfl; contradiction)
    have z := p (((List.singleton_sublist.mpr my).cons₂ t).cons₂ x) a f b
    cases w with
    | nil => cases my
    | cons u w =>
      rw [Walk] at h
      by_cases q : u.1.2 = true
      · have eq := p (((List.singleton_sublist.mpr
          (show u ∈ u :: w by simp)).cons₂ t).cons₂ x) a f q
        have d : x.2 ≠ t.2 := fun g => (same_iff h.2.1).mp g eq.1
        have e : t.2 ≠ u.2 := fun g => (same_iff h.2.2.1).mp g eq.2
        exact ⟨u,by simp,q,two_flips d e⟩
      have my' : y ∈ w := (List.mem_cons.mp my).resolve_left (by rintro rfl; contradiction)
      have fu : u.1.2 = false := by simpa using q
      have zu := p ((((List.singleton_sublist.mpr my').cons₂ u).cons t).cons₂ x) a fu b
      exact (c.tail.adjacent h.2.2.1 (Prod.ext (z.2.trans zu.2.symm)
        (f.trans fu.symm))).elim

theorem Walk.aligned (h : Walk i j w) (c : Clean w) (p : Peak w) : Aligned w := by
  induction w generalizing i with
  | nil => simp [Aligned]
  | cons x w ih =>
    have hw := h
    rw [Walk] at hw
    have atail := ih hw.2 c.tail p.tail
    have head (y : Hit) (m : y ∈ w) (a : x.1.2 = true) (b : y.1.2 = true) :
        x.2 = y.2 := by
      obtain ⟨t,mt,f,e⟩ := next_same h c p a m b
      exact e.trans (atail t mt f y m b)
    intro a ha fa b hb fb
    rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
    · rfl
    · exact head b mb fa fb
    · exact (head a ma fb fa).symm
    · exact atail a ma fa b mb fb

/-- A peak condition on the one simultaneous test suffices.
There is no peak assumption on the unreduced walk. -/
theorem aligned_reduce (h : Walk i j w) (p : Peak (FreeGroup.reduce w)) :
    Aligned (FreeGroup.reduce w) :=
  h.reduced.aligned (clean_reduce w) p

end SquarePeg.Axial
