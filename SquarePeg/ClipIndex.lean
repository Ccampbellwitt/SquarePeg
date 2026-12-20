import SquarePeg.ClipExtension

/-! Transfer the index along a comparison through the cut. -/
noncomputable section
namespace SquarePeg.LocalDegree.Potential
open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f q : X → ℝ}
    (P : Potential f) (R : Potential q)

def clipped (x : X) : ℤ :=
  if q x ≤ 0 then P.value x - R.neg x else -R.pos x

theorem compare (cf : Continuous f) (cq : Continuous q)
    {u : Y → X} (cu : Continuous u) {S : Set Y} (h : IsPreconnected S)
    {a b : Y} (ma : a ∈ S) (mb : b ∈ S)
    (away : ∀ z : Zeros f, z.val ∈ u '' S → q z = 0 → P.jump z = 0)
    (edge : ∀ z : Zeros q, z.val ∈ u '' S → R.jump z = P.value z)
    (T : Potential (f ∘ u))
    (j : ∀ z : Zeros (f ∘ u), z.val ∈ S →
      T.jump z = if q (u z) ≤ 0 then P.jump ⟨u z,z.property⟩ else 0) :
    T.index a b = P.clipped R (u a) - P.clipped R (u b) := by
  let v : S → X := fun x => u x
  have cv : Continuous v := cu.comp continuous_subtype_val
  have off : ∀ z : Zeros (f ∘ v), (q ∘ v) z = 0 → (P.pull v cv).jump z = 0 :=
    fun z => away ⟨_,z.property⟩ ⟨_,z.val.property,rfl⟩
  have m : ∀ z : Zeros (q ∘ v), (R.pull v cv).jump z = (P.pull v cv).value z :=
    fun z => edge ⟨_,z.property⟩ ⟨_,z.val.property,rfl⟩
  let A := (P.pull v cv).cut (R.pull v cv) (cq.comp cv) off m
  have hA (z : S) : A.value z = P.clipped R (v z) := by
    simp only [value,A,cut,clipped,pull,Function.comp_apply]
    split_ifs <;> rfl
  haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp h
  have eq : (T.restriction S).index ⟨a,ma⟩ ⟨b,mb⟩ = A.index ⟨a,ma⟩ ⟨b,mb⟩ := by
    apply Potential.unique _ _ (cf.comp cv)
    intro z
    exact (j ⟨_,z.property⟩ z.val.property).trans
      ((P.pull v cv).cut_jump (R.pull v cv) (cq.comp cv) off m z).symm
  rw [index,index,hA,hA] at eq
  exact eq

theorem free_clipped (cf : Continuous f) (cq : Continuous q)
    {S : Set X} (h : IsPreconnected S) {a b : X} (ma : a ∈ S) (mb : b ∈ S)
    (away : ∀ z : Zeros f, z.val ∈ S → P.jump z = 0)
    (edge : ∀ z : Zeros q, z.val ∈ S → R.jump z = P.value z) :
    P.clipped R a - P.clipped R b = 0 := by
  have e := P.compare R cf cq continuous_id h ma mb
    (by rw [image_id]; exact fun z m _ => away z m)
    (by rw [image_id]; exact edge) P (by
      intro z m
      change P.jump z = if q z ≤ 0 then P.jump z else 0
      rw [away z m,ite_self])
  exact e.symm.trans (P.index_zero cf h ma mb away)

end SquarePeg.LocalDegree.Potential
