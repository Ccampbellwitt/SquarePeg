import SquarePeg.PairedDepthsLatticeBox
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Connectivity via coordinate rectangles and monotone rank paths -/

namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Finset

def onEdge (n : ℕ) (v : Node) := ∃ i : Axis, v i = 0 ∨ v i = n

private def Between (x y z : Node) :=
  ∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)

private theorem between_box {n : ℕ} {x y z : Node} (hx : x ∈ box n) (hy : y ∈ box n)
    (h : Between x y z) : z ∈ box n := by
  apply mem_box.mpr
  intro i
  have a := mem_box.mp hx i
  have b := mem_box.mp hy i
  have c := h i
  omega

private theorem between_eq {x y z : Node} (h : Between x y z) {i : Axis}
    (e : y i = x i) : z i = x i := by
  have a := h i
  omega

variable {S : Set Node} {P : Node → Prop}
private def Along (S : Set Node) (P : Node → Prop) :=
  ∀ x ∈ S, ∀ i, x + dir i ∈ S → (P x ↔ P (x + dir i))

private theorem along_step (a : Along S P) {x y : Node}
    (hx : x ∈ S) (hy : y ∈ S) (h : Adjoins x y) : P x ↔ P y := by
  obtain ⟨i,rfl|rfl⟩ := h
  · exact a _ hx i hy
  exact (a _ hy i hx).symm

private theorem rect (a : Along S P) (x y : Node)
    (inside : ∀ z, Between x y z → z ∈ S) : P x ↔ P y := by
  classical
  by_cases eq : x = y
  · rw [eq]
  obtain ⟨i,ne⟩ := Function.ne_iff.mp eq
  let d : ℤ := if x i < y i then 1 else -1
  let w := move x i d
  have wi : w i = x i + d := by simp [w]
  have rest (j : Axis) (e : j ≠ i) : w j = x j := move_ne _ _ e
  have bw : Between x y w := by
    intro j
    by_cases e : j = i
    · subst j
      rw [wi]
      unfold d
      split <;> omega
    rw [rest j e]
    omega
  have hx := inside x (by intro j; omega)
  have hw := inside w bw
  refine (along_step a hx hw (move_adjoins x i (by unfold d; split <;> simp))).trans ?_
  apply rect a w y
  intro z hz
  apply inside
  intro j
  have b := bw j
  have c := hz j
  omega
termination_by ∑ j, (x j - y j).natAbs
decreasing_by
  apply sum_lt_sum
  · intro j _
    have b := bw j
    change (w j - y j).natAbs ≤ (x j - y j).natAbs
    omega
  refine ⟨i,mem_univ _,?_⟩
  change (w i - y i).natAbs < (x i - y i).natAbs
  rw [wi]
  unfold d
  split <;> omega

private def base : Node := fun _ => -1

private theorem outside {X : Finset Node} {n : ℕ} (sub : X ⊆ box n)
    (a : Along (X : Set Node)ᶜ P) (x : Node) (hx : x ∉ box n) : P x ↔ P base := by
  rw [mem_box] at hx
  obtain ⟨i,hi⟩ := not_forall.mp hx
  let w : Node := fun j => if j = i then x i else -1
  refine (rect a x w ?_).trans (rect a w base ?_)
  · intro z hz h
    apply hi
    rw [← between_eq hz (i := i) (by simp [w])]
    exact mem_box.mp (sub h) i
  intro z hz h
  obtain ⟨j,ne⟩ : ∃ j : Axis, j ≠ i := exists_ne i
  have t := hz j
  simp [base,w,ne] at t
  have b := mem_box.mp (sub h) j
  omega

theorem linked_low {n : ℕ} {X : Finset Node} (sub : X ⊆ box n) (r : Node → ℕ)
    (descend : ∀ v ∈ box n, v ∉ X → ¬ onEdge n v →
      (∃ w ∈ box n, w ∉ X ∧ Adjoins v w ∧ r w < r v) ∨
      (∀ w ∈ box n, (∀ i : Axis, i ≠ 0 → w i = v i) → w 0 ≤ v 0 → w ∉ X)) :
    Linked (X : Set Node)ᶜ := by
  intro P a
  have edge (v : Node) (hv : v ∉ X) (he : onEdge n v) : P v ↔ P base := by
    obtain ⟨i,e⟩ := he
    let d : ℤ := if v i = 0 then -1 else 1
    have no : move v i d ∉ box n := by
      intro h
      have t := mem_box.mp h i
      simp only [move,d,if_true] at t
      split at t <;> omega
    have step := move_adjoins (d := d) v i (by unfold d; split <;> simp)
    exact (along_step a hv (fun h => no (sub h)) step).trans (outside sub a _ no)
  have reach (v : Node) (hv : v ∉ X) : P v ↔ P base := by
    induction v using (measure r).wf.induction with
    | h v ih =>
      by_cases inb : v ∈ box n
      · by_cases he : onEdge n v
        · exact edge v hv he
        rcases descend v inb hv he with ⟨w,_,hw,adj,lt⟩|line
        · exact (along_step a hv hw adj).trans (ih w lt hw)
        let w := move v 0 (-v 0)
        have zero : w 0 = 0 := by simp [w]
        have wb : w ∈ box n := move_mem_box inb (by omega) (by omega)
        have seg (z : Node) (hz : Between v w z) : z ∉ X := by
          apply line z (between_box inb wb hz)
          · exact fun i ne => between_eq hz (move_ne _ _ ne)
          have b := mem_box.mp inb 0
          have c := hz 0
          omega
        exact (rect a v w seg).trans (edge w (seg w (by intro j; omega)) ⟨0,Or.inl zero⟩)
      exact outside sub a v inb
  intro x hx y hy
  exact ((reach x hx).trans (reach y hy).symm).mp

theorem linked_high {n : ℕ} {X : Finset Node} (sub : X ⊆ box n) (r : Node → ℕ)
    (b : ℤ) (bn : 0 ≤ b) (bh : b ≤ n)
    (slabs : ∀ v ∈ box n, v 2 = 0 ∨ v 2 = n → v ∈ X)
    (bridge : ∀ v ∈ box n, v 0 = n → v 1 = b → v ∈ X)
    (ascent : ∀ v ∈ X, v 2 ≠ 0 → v 2 ≠ n →
      (∃ w ∈ X, Adjoins v w ∧ r v < r w) ∨
      (v 0 = n ∧ b ≤ v 1 ∧ ∀ w ∈ box n, w 0 = n → w 2 = v 2 →
        b ≤ w 1 → w 1 ≤ v 1 → w ∈ X)) : Linked (X : Set Node) := by
  intro P a
  let c : Node := fun i => if i = 0 then n else if i = 1 then b else 0
  have cb : c ∈ box n := by
    apply mem_box.mpr
    intro i
    unfold c
    split_ifs <;> omega
  have reach (v : Node) (hv : v ∈ X) : P v ↔ P c := by
    induction v using (measure (fun x => X.sup r - r x)).wf.induction with
    | h v ih =>
      have vb := sub hv
      let w := move c 2 (v 2)
      have w0 : w 0 = n := by simp [w,move,c]
      have w1 : w 1 = b := by simp [w,move,c]
      have w2 : w 2 = v 2 := by simp [w,c]
      have wb : w ∈ box n := by
        have t := mem_box.mp vb 2
        apply move_mem_box cb <;> simp [c,t.1,t.2]
      have path : P w ↔ P c := by
        apply rect a
        intro z hz
        apply bridge z (between_box wb cb hz)
        · exact (between_eq hz (i := 0) (by simp [c,w0])).trans w0
        exact (between_eq hz (i := 1) (by simp [c,w1])).trans w1
      by_cases ends : v 2 = 0 ∨ v 2 = n
      · refine (rect a v w ?_).trans path
        intro z hz
        apply slabs z (between_box vb wb hz)
        rw [between_eq hz w2]
        exact ends
      rcases ascent v hv (fun e => ends (.inl e)) (fun e => ends (.inr e)) with
        ⟨u,hu,adj,lt⟩|⟨top,le,line⟩
      · have bound := le_sup (f := r) hu
        exact (along_step a hv hu adj).trans (ih u (show X.sup r - r u < X.sup r - r v by omega) hu)
      refine (rect a v w ?_).trans path
      intro z hz
      have t := hz 1
      exact line z (between_box vb wb hz) ((between_eq hz (w0.trans top.symm)).trans top)
        (between_eq hz w2) (by omega) (by omega)
  intro x hx y hy
  exact ((reach x hx).trans (reach y hy).symm).mp

end SquarePeg.ArcReturn.PairedDepths.Lattice
