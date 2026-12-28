import SquarePeg.PairedDepthsEulerFill

/-! ## Rational boundary maps for a finite induced complex -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Finset Module
namespace Cubical


variable {X : Finset Node}

def spread (S : Finset (Node × Axis)) (f : S → ℚ) : Flux :=
  fun i x => if h : (x,i) ∈ S then f ⟨(x,i),h⟩ else 0

theorem spread_out {S : Finset (Node × Axis)} (f : S → ℚ)
    (x : Node) (i : Axis) (h : (x,i) ∉ S) : spread S f i x = 0 := dif_neg h

@[simp] theorem spread_add {S : Finset (Node × Axis)} (f g : S → ℚ) :
    spread S (f+g) = spread S f + spread S g := by
  funext i x
  simp only [spread, Pi.add_apply]
  split <;> simp

@[simp] theorem spread_smul {S : Finset (Node × Axis)} (f : S → ℚ) (r : ℚ) :
    spread S (r • f) = r • spread S f := by
  funext i x
  simp only [spread, Pi.smul_apply]
  split <;> simp

def curl (F : Flux) : Flux :=
  fun k x =>
    if k = 0 then diff 2 (F 1) x - diff 1 (F 2) x
    else if k = 1 then diff 0 (F 2) x - diff 2 (F 0) x
    else diff 1 (F 0) x - diff 0 (F 1) x

def divg (E : Flux) (x : Node) :=
  diff 0 (E 0) x + diff 1 (E 1) x + diff 2 (E 2) x

theorem cancel (F : Flux) (x : Node) : divg (curl F) x = 0 := by
  simp [divg,diff,curl]
  rw [sub_right_comm x (dir 0) (dir 1),sub_right_comm x (dir 0) (dir 2),
    sub_right_comm x (dir 1) (dir 2)]
  ring

def faceBoundary (X : Finset Node) : (faces X → ℚ) →ₗ[ℚ] (edges X → ℚ) where
  toFun f e := curl (spread (faces X) f) e.1.2 e.1.1
  map_add' := by
    intro f g
    funext e
    simp only [spread_add,curl,diff,Pi.add_apply]
    split_ifs <;> ring
  map_smul' := by
    intro r f
    funext e
    simp only [spread_smul,curl,diff,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    split_ifs <;> ring

def edgeBoundary (X : Finset Node) : (edges X → ℚ) →ₗ[ℚ] (X → ℚ) where
  toFun f v := divg (spread (edges X) f) v.1
  map_add' := by
    intro f g
    funext e
    simp only [spread_add,divg,diff,Pi.add_apply]
    ring
  map_smul' := by
    intro r f
    funext e
    simp only [spread_smul,divg,diff,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

def cubeBoundary (X : Finset Node) : (cubes X → ℚ) →ₗ[ℚ] (faces X → ℚ) where
  toFun f e := diff e.1.2 (fun x => if h : x ∈ cubes X then f ⟨x,h⟩ else 0) e.1.1
  map_add' := by
    intro f g
    funext e
    simp only [diff,Pi.add_apply]
    split_ifs <;> ring
  map_smul' := by
    intro r f
    funext e
    simp only [diff,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    split_ifs <;> ring

private theorem missing (f : faces X → ℚ) (x : Node) (i j k : Axis)
    (hi : j ≠ i) (hk : k ≠ i) (hj : j ≠ k) (m : (x,k) ∉ edges X) :
    diff j (spread (faces X) f i) x = 0 := by
  have h : (x,i) ∉ faces X := fun a => m (faces_edges hi hk hj a).1
  have g : (x-dir j,i) ∉ faces X := by
    intro a
    have v := (faces_edges hi hk hj a).2
    rw [sub_add_cancel] at v
    exact m v
  rw [diff,spread_out _ _ _ h,spread_out _ _ _ g,sub_zero]

theorem global_curl (f : faces X → ℚ) :
    spread (edges X) (faceBoundary X f) = curl (spread (faces X) f) := by
  funext i x
  by_cases h : (x,i) ∈ edges X
  · rw [spread,dif_pos h]
    rfl
  rw [spread_out _ _ _ h]
  fin_cases i
  · exact (sub_eq_zero.mpr ((missing f x 1 2 0 (by decide) (by decide) (by decide) h).trans
      (missing f x 2 1 0 (by decide) (by decide) (by decide) h).symm)).symm
  · exact (sub_eq_zero.mpr ((missing f x 2 0 1 (by decide) (by decide) (by decide) h).trans
      (missing f x 0 2 1 (by decide) (by decide) (by decide) h).symm)).symm
  · exact (sub_eq_zero.mpr ((missing f x 0 1 2 (by decide) (by decide) (by decide) h).trans
      (missing f x 1 0 2 (by decide) (by decide) (by decide) h).symm)).symm

theorem chain (X : Finset Node) :
    LinearMap.range (faceBoundary X) ≤ LinearMap.ker (edgeBoundary X) := by
  rintro _ ⟨f,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext v
  change divg (spread _ (faceBoundary X f)) v.1 = 0
  rw [global_curl,cancel]

theorem exact_faces (lo : Linked (X : Set Node)ᶜ) :
    LinearMap.ker (faceBoundary X) ≤ LinearMap.range (cubeBoundary X) := by
  intro f hf
  let F := spread (faces X) f
  have z : curl F = 0 := by
    unfold F
    rw [← global_curl,LinearMap.mem_ker.mp hf]
    funext i x
    simp [spread]
  have cl (i : Axis) (x : Node) : diff i (F 0) x = diff 0 (F i) x := by
    fin_cases i
    · rfl
    · exact sub_eq_zero.mp (congrFun (congrFun z 2) x)
    · exact (sub_eq_zero.mp (congrFun (congrFun z 1) x)).symm
  obtain ⟨P,m,hp⟩ := fill lo (spread_out f) cl
  refine ⟨fun e => P e.1,?_⟩
  have e : (fun x => if h : x ∈ cubes X then P x else 0) = P := by
    funext x
    split
    · rfl
    · exact (m x (by assumption)).symm
  funext c
  change diff c.1.2 (fun x => if h : x ∈ cubes X then P x else 0) c.1.1 = f c
  rw [e,hp]
  exact dif_pos c.2

end Cubical
end SquarePeg.ArcReturn.PairedDepths.Lattice
end
