import SquarePeg.PairedDepthsEulerBase
import Mathlib.Tactic.LinearCombination

/-! ## Integration of a closed lattice field from a lower plane

A square is indexed by its lower vertex and its normal. The coefficient
of a closed collection of squares is a difference of two cube potentials.
The potential vanishes on missing cubes by exterior connectivity. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Finset Module
namespace Cubical

abbrev Flux := Axis → Node → ℚ

def diff (i : Axis) (u : Node → ℚ) (x : Node) : ℚ := u x - u (x-dir i)

variable {X : Finset Node} {F : Flux} {P : Node → ℚ} {x : Node}

private def descend (F : Flux) : ℕ → Node → ℚ
  | 0, _ => 0
  | n+1, x => F 0 x + descend F n (x-dir 0)

private theorem integral (L : ℤ) (below : ∀ i x, x 0 < L → F i x = 0)
    (cl : ∀ i x, diff i (F 0) x = diff 0 (F i) x) :
    ∃ P : Node → ℚ, (∀ x, x 0 < L → P x = 0) ∧ ∀ i, diff i P = F i := by
  let n (x : Node) := (x 0 - L + 1).toNat
  let P (x : Node) := descend F (n x) x
  have bot (x : Node) (h : x 0 < L) : P x = 0 := by
    unfold P
    rw [show n x = 0 by unfold n; omega]
    rfl
  have step (x : Node) (h : L ≤ x 0) : n x = n (x-dir 0) + 1 := by
    simp only [n,Pi.sub_apply,dir,if_true]
    omega
  have recu (x : Node) : P x = F 0 x + P (x-dir 0) := by
    by_cases l : x 0 < L
    · have l' : (x-dir 0) 0 < L := by simp [dir]; omega
      rw [bot x l,bot _ l',below _ x l,zero_add]
    · unfold P
      rw [step x (le_of_not_gt l)]
      rfl
  refine ⟨P,bot,fun i => funext fun x => ?_⟩
  suffices ∀ k : ℕ, ∀ z : Node, n z ≤ k → diff i P z = F i z from this (n x) x le_rfl
  intro k
  induction k with
  | zero =>
    intro z hz
    have h : z 0 < L := by unfold n at hz; omega
    have g : (z-dir i) 0 < L := by simp [dir]; split <;> omega
    rw [diff,bot z h,bot _ g,below _ _ h,sub_zero]
  | succ k ih =>
    intro z hz
    have g : n (z-dir 0) ≤ k := by
      simp only [n,Pi.sub_apply,dir,if_true] at hz ⊢
      omega
    have e := ih _ g
    have d := cl i z
    unfold diff at e d ⊢
    rw [recu z, recu (z-dir i), sub_right_comm z (dir i) (dir 0)]
    linear_combination e + d

private theorem miss_step (support : ∀ x i, (x,i) ∉ faces X → F i x = 0)
    (hp : ∀ i, diff i P = F i) (v : Node) (hv : v ∉ X)
    (i : Axis) (c : Corner (x,faceMask i) v) : P x = P (x-dir i) := by
  have m : (x,i) ∉ faces X := fun e => hv (mem_cellsOn.mp ((layer_iff _).mp e) v c)
  exact sub_eq_zero.mp ((congrFun (hp i) x).trans (support x i m))

private theorem miss (support : ∀ x i, (x,i) ∉ faces X → F i x = 0)
    (hp : ∀ i, diff i P = F i) (v : Node) (hv : v ∉ X)
    (c : Corner (x,univ) v) : P x = P v := by
  suffices ∀ s : Finset Axis, ∀ z : Node, Corner (z,univ) v →
      (∀ j ∉ s, v j = z j) → P z = P v from this univ x c (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z _ h
    rw [show v = z from funext fun j => h j (by simp)]
  | @insert i s hi ih =>
    intro z hz h
    rcases hz i with l|g
    · apply ih z hz
      intro j hj
      by_cases e : j = i
      · subst j; exact l
      exact h j (by simp [e,hj])
    · have face : Corner (z+dir i,faceMask i) v := by
        intro j
        by_cases e : j = i
        · subst j; left; simpa [dir] using g.2
        simpa [faceMask,dir,e] using hz j
      have cube : Corner (z+dir i,univ) v := by
        intro j
        rcases face j with u|u
        · exact Or.inl u
        exact Or.inr ⟨mem_univ _,u.2⟩
      have eq := miss_step support hp v hv i face
      rw [add_sub_cancel_right] at eq
      rw [← eq]
      apply ih _ cube
      intro j hj
      by_cases e : j = i
      · subst j; simpa [dir] using g.2
      simpa [dir,e] using h j (by simp [hj,e])

theorem fill (lo : Linked (X : Set Node)ᶜ)
    (support : ∀ x i, (x,i) ∉ faces X → F i x = 0)
    (cl : ∀ i x, diff i (F 0) x = diff 0 (F i) x) :
    ∃ P : Node → ℚ, (∀ x, x ∉ cubes X → P x = 0) ∧ ∀ i, diff i P = F i := by
  obtain ⟨L,b⟩ := (X.image fun x => x 0).finite_toSet.bddBelow
  have outside (x : Node) (h : x 0 < L) : x ∉ X :=
    fun m => (not_le.mpr h) (b (show x 0 ∈ X.image (fun z => z 0) from mem_image_of_mem _ m))
  have below (i : Axis) (x : Node) (h : x 0 < L) : F i x = 0 :=
    support x i (fun m => outside x h (mem_product.mp (mem_filter.mp m).1).1)
  obtain ⟨P,bot,hp⟩ := integral L below cl
  have linked (x : Node) (_ : x ∈ (X : Set Node)ᶜ) (i : Axis)
      (k : x+dir i ∈ (X : Set Node)ᶜ) : P x = 0 ↔ P (x+dir i) = 0 := by
    have e := miss_step support hp _ k i (lower_corner _)
    rw [add_sub_cancel_right] at e
    rw [e]
  let z : Node := fun _ => L-1
  have low : z 0 < L := by unfold z; omega
  refine ⟨P,?_,hp⟩
  intro x hx
  rw [cube_iff,mem_cellsOn] at hx
  obtain ⟨v,hv⟩ := not_forall.mp hx
  obtain ⟨c,m⟩ := Classical.not_imp.mp hv
  rw [miss support hp v m c]
  exact lo (fun w => P w = 0) linked z (outside z low) v m (bot z low)

end Cubical
end SquarePeg.ArcReturn.PairedDepths.Lattice
end
