import SquarePeg.AxialPeak

/-! The total signed count of the near axial hits determines
their number in the reduced walk. -/
namespace SquarePeg.Axial
open FreeGroup

def near (w : Row) : Row := w.filter fun x => x.1.2

def credit (w : Row) : ℤ := ((near w).map fun x => sign x.2).sum

variable {w v : Row} {i j : ℤ} {x : Hit}

theorem credit_cons (x : Hit) (w : Row) :
    credit (x :: w) = (if x.1.2 then sign x.2 else 0) + credit w := by
  by_cases h : x.1.2 = true <;> simp [credit,near,h]

theorem credit_step (r : Red.Step w v) : credit w = credit v := by
  cases r with
  | @not p q z b =>
    induction p with
    | nil =>
      simp only [List.nil_append,credit_cons,sign_not]
      split <;> omega
    | cons a p ih => rw [List.cons_append,List.cons_append,credit_cons,credit_cons,ih]

theorem credit_reduce (w : Row) : credit w = credit (reduce w) := by
  have h : Red w (reduce w) := reduce.red
  generalize reduce w = v at *
  induction h with
  | refl => rfl
  | tail _ s ih => exact ih.trans (credit_step s)

private theorem sum_dir (x : Hit) (v : Row) (h : ∀ y ∈ v, y.2 = x.2) :
    (v.map fun y => sign y.2).sum = (v.length : ℤ) * sign x.2 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    have t := ih (fun y m => h y (by simp [m]))
    simp [t, h a (by simp),add_mul,add_comm]

theorem Aligned.cost (a : Aligned w) (m : x ∈ near w) :
    credit w = ((near w).length : ℤ) * sign x.2 := by
  apply sum_dir
  obtain ⟨f,g⟩ := List.mem_filter.mp m
  intro y n
  obtain ⟨e,t⟩ := List.mem_filter.mp n
  exact a y e t x f g

theorem Aligned.none (a : Aligned w) (z : credit w = 0) : near w = [] := by
  cases h : near w with
  | nil => rfl
  | cons x v =>
    rw [a.cost (x := x) (by simp [h]), h] at z
    cases e : x.2 <;> simp [e,sign] at z <;> omega

theorem Aligned.one (a : Aligned w) (z : credit w = 1) :
    ∃ k : ℤ, near w = [((k,true),true)] := by
  cases h : near w with
  | nil => simp [credit,h] at z
  | cons x v =>
    have m : x ∈ near w := by simp [h]
    have f : x.1.2 = true := (List.mem_filter.mp m).2
    rw [a.cost m,h] at z
    have b : x.2 = true := by
      by_contra nb
      simp [sign,nb] at z
      omega
    have e : v = [] := by
      simp [sign,b] at z
      exact z
    exact ⟨x.1.1,by rw [e]; exact congrArg List.singleton (Prod.ext (Prod.ext rfl f) b)⟩

end SquarePeg.Axial
