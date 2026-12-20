import SquarePeg.RunJoint

/-!
# Cutting a scalar crossing by a second scalar level

An auxiliary potential with the correct jump on the cut makes the
clipped index an ordinary jump index even at tangencies and intervals
of zeros. Its prescribed jump is only needed on the comparison.
-/
noncomputable section
namespace SquarePeg.LocalDegree.Potential
open Set

variable {X : Type*} [TopologicalSpace X] {f q : X → ℝ}
    (P : Potential f) (R : Potential q)

theorem value_neg {x : X} (a : f x ≤ 0) : P.value x = P.neg x :=
  if_pos a

theorem value_pos {x : X} (a : 0 ≤ f x)
    (hz : ∀ e : f x = 0, P.jump ⟨x,e⟩ = 0) : P.value x = P.pos x := by
  by_cases h : f x ≤ 0
  · exact (P.value_neg h).trans (sub_eq_zero.mp (hz (le_antisymm h a)))
  exact if_neg h

theorem continuous_value (cf : Continuous f) (hz : ∀ z : Zeros f, P.jump z = 0) :
    Continuous P.value := by
  apply continuous_if_le cf continuous_const P.cn P.cp
  exact fun x h => sub_eq_zero.mp (hz ⟨x,h⟩)

def restriction (S : Set X) : Potential (f ∘ (Subtype.val : S → X)) :=
  P.pull Subtype.val continuous_subtype_val

theorem value_on (cf : Continuous f) {S : Set X}
    (hz : ∀ z : Zeros f, z.val ∈ S → P.jump z = 0) : ContinuousOn P.value S := by
  rw [continuousOn_iff_continuous_restrict]
  exact (P.restriction S).continuous_value (cf.comp continuous_subtype_val)
    fun z => hz ⟨_,z.property⟩ z.val.property

private theorem splice {w : X → ℤ} {A : Set X} (cq : Continuous q)
    (cw : ContinuousOn w A) (eq : ∀ z : Zeros q, z.val ∈ A → R.jump z = w z) :
    ContinuousOn (fun x => if q x ≤ 0 then w x - R.neg x else -R.pos x) A := by
  rw [continuousOn_iff_continuous_restrict]
  let T := R.restriction A
  apply continuous_if_le (cq.comp (continuous_subtype_val (p := fun x => x ∈ A)))
    continuous_const ((continuousOn_iff_continuous_restrict.mp cw).continuousOn.sub T.cn)
      T.cp.neg
  intro x e
  have h : T.neg x - T.pos x = w x := eq ⟨_,e⟩ x.property
  change w x - T.neg x = -T.pos x
  omega

def cut (cq : Continuous q) (off : ∀ z : Zeros f, q z = 0 → P.jump z = 0)
    (matchLevel : ∀ z : Zeros q, R.jump z = P.value z) : Potential f where
  neg x := if q x ≤ 0 then P.neg x - R.neg x else -R.pos x
  pos x := if q x ≤ 0 then P.pos x - R.neg x else -R.pos x
  cn := R.splice cq P.cn fun z h => (matchLevel z).trans (P.value_neg h)
  cp := R.splice cq P.cp fun z h =>
    (matchLevel z).trans (P.value_pos h fun e => off ⟨_,e⟩ z.property)

theorem cut_jump (cq : Continuous q) (off : ∀ z : Zeros f, q z = 0 → P.jump z = 0)
    (matchLevel : ∀ z : Zeros q, R.jump z = P.value z) (z : Zeros f) :
    (P.cut R cq off matchLevel).jump z = if q z ≤ 0 then P.jump z else 0 := by
  simp only [jump,cut]
  split <;> omega

end SquarePeg.LocalDegree.Potential
