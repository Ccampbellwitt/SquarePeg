import SquarePeg.AxialCount

/-!
# A lifted walk on the unit intervals

An upward step through level k leaves cell k−1 and enters cell k.
The flag distinguishes the two open axial segments. The sign bit
is separate from this flag.
-/
namespace SquarePeg.Axial
open FreeGroup

abbrev Label := ℤ × Bool
abbrev Hit := Label × Bool
abbrev Row := Word Label

def src (a : Hit) : ℤ := if a.2 then a.1.1 - 1 else a.1.1
def dst (a : Hit) : ℤ := if a.2 then a.1.1 else a.1.1 - 1

def Walk (i j : ℤ) : Row → Prop
  | [] => i = j
  | a :: w => i = src a ∧ Walk (dst a) j w

variable {i j : ℤ} {w v : Row} {x y : Hit}

theorem Walk.step (h : Walk i j w) (r : Red.Step w v) : Walk i j v := by
  cases r with
  | @not p q a b =>
    induction p generalizing i with
    | nil =>
      rw [List.nil_append,Walk,Walk] at h
      rw [h.1]
      have e : src (a,b) = dst (a,!b) := by cases b <;> rfl
      rw [e]
      exact h.2.2
    | cons z p ih =>
      rw [List.cons_append,Walk] at h ⊢
      exact ⟨h.1,ih h.2⟩

theorem Walk.red (h : Walk i j w) (r : Red w v) : Walk i j v := by
  induction r with
  | refl => exact h
  | tail _ r ih => exact ih.step r

theorem Walk.reduced (h : Walk i j w) : Walk i j (reduce w) :=
  h.red reduce.red

def Clean (w : Row) := ∀ (p q : Row) (z : Label) (b : Bool),
  w ≠ p ++ (z,b) :: (z,!b) :: q

theorem clean_reduce (w : Row) : Clean (reduce w) :=
  fun _ _ _ _ h => reduce.not h

theorem Clean.tail (c : Clean (x :: w)) : Clean w := by
  intro p q z b e
  exact c (x :: p) q z b (by rw [e,List.cons_append])

theorem same_iff (h : dst x = src y) : x.2 = y.2 ↔ x.1.1 ≠ y.1.1 := by
  rcases x with ⟨⟨i,a⟩,_ | _⟩ <;> rcases y with ⟨⟨j,b⟩,_ | _⟩ <;>
    simp [src,dst] at h ⊢ <;> omega

theorem Clean.adjacent (c : Clean (x :: y :: w)) (h : dst x = src y) :
    x.1 ≠ y.1 := by
  intro e
  have diff : x.2 ≠ y.2 := fun eq => (same_iff h).mp eq (congrArg Prod.fst e)
  rcases x with ⟨z,b⟩
  rcases y with ⟨t,d⟩
  change z = t at e
  subst t
  have neg : d = !b := by cases d <;> cases b <;> simp_all
  subst d
  exact c [] w z b rfl

theorem Walk.distinct (h : Walk i j w) (c : Clean w) :
    (w.map Prod.fst).Chain' (· ≠ ·) := by
  induction w generalizing i with
  | nil => simp
  | cons a w ih =>
    cases w with
    | nil => simp
    | cons b w =>
      rw [Walk] at h
      have h' := h.2
      rw [Walk] at h'
      exact List.chain'_cons.mpr ⟨c.adjacent h'.1,ih h.2 c.tail⟩

theorem Walk.test (h : Walk i j w) :
    let l := (reduce w).map Prod.fst
    l.Chain' (· ≠ ·) ∧ (ordered w l = 1 ∨ ordered w l = -1) := by
  have c := h.reduced.distinct (clean_reduce w)
  exact ⟨c,ordered_unit w c⟩

end SquarePeg.Axial
