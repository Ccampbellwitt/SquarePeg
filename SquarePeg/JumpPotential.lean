import SquarePeg.BandLift
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Integer potentials on the two closed sides of a scalar test

At a zero the potential has two readings. The jump is their difference.
Two potentials with equal jumps on a connected set have the same endpoint
difference there. This includes intervals of zeros and endpoints on the test.
-/
noncomputable section
namespace SquarePeg.LocalDegree
open Set

abbrev Zeros {X : Type*} (r : X → ℝ) := {x : X // r x = 0}

structure Potential {X : Type*} [TopologicalSpace X] (r : X → ℝ) where
  neg : X → ℤ
  pos : X → ℤ
  cn : ContinuousOn neg {x | r x ≤ 0}
  cp : ContinuousOn pos {x | 0 ≤ r x}

namespace Potential
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {r : X → ℝ}
  (P Q : Potential r)

def jump (z : Zeros r) := P.neg z - P.pos z

def value (x : X) := if r x ≤ 0 then P.neg x else P.pos x

def index (p q : X) := P.value p - P.value q

def pull (f : Y → X) (c : Continuous f) : Potential (r ∘ f) :=
  ⟨P.neg ∘ f, P.pos ∘ f, P.cn.comp c.continuousOn (fun _ h => h),
    P.cp.comp c.continuousOn (fun _ h => h)⟩

def add : Potential r :=
  ⟨fun x => P.neg x + Q.neg x, fun x => P.pos x + Q.pos x,
    P.cn.add Q.cn, P.cp.add Q.cp⟩

def sub : Potential r :=
  ⟨fun x => P.neg x - Q.neg x, fun x => P.pos x - Q.pos x,
    P.cn.sub Q.cn, P.cp.sub Q.cp⟩

theorem continuous_jump : Continuous P.jump :=
  (P.cn.comp_continuous continuous_subtype_val (fun z => z.property.le)).sub
    (P.cp.comp_continuous continuous_subtype_val (fun z => z.property.ge))

theorem index_add (p q : X) :
    (P.add Q).index p q = P.index p q + Q.index p q := by
  simp only [index,value,add]
  split <;> split <;> omega

theorem index_sub (p q : X) :
    (P.sub Q).index p q = P.index p q - Q.index p q := by
  simp only [index,value,sub]
  split <;> split <;> omega

theorem index_zero (hr : Continuous r) {S : Set X} (h : IsPreconnected S)
    {p q : X} (hp : p ∈ S) (hq : q ∈ S)
    (hz : ∀ z : Zeros r, z.val ∈ S → P.jump z = 0) : P.index p q = 0 := by
  let L := P.pull (Subtype.val : S → X) continuous_subtype_val
  have c : Continuous L.value := by
    apply continuous_if_le (hr.comp continuous_subtype_val) continuous_const L.cn L.cp
    intro x hx
    exact sub_eq_zero.mp (hz ⟨x,hx⟩ x.property)
  have k : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp h
  exact sub_eq_zero.mpr (k.constant (x := ⟨p,hp⟩) (y := ⟨q,hq⟩) c)

theorem index_eq (hr : Continuous r) {S : Set X} (h : IsPreconnected S)
    {p q : X} (hp : p ∈ S) (hq : q ∈ S)
    (hz : ∀ z : Zeros r, z.val ∈ S → P.jump z = Q.jump z) : P.index p q = Q.index p q := by
  rw [← sub_eq_zero, ← index_sub]
  apply index_zero _ hr h hp hq
  intro z m
  have e := hz z m
  simp only [jump,sub] at *
  omega

theorem unique [PreconnectedSpace X] (hr : Continuous r) (p q : X)
    (e : ∀ z, P.jump z = Q.jump z) : P.index p q = Q.index p q :=
  P.index_eq Q hr isPreconnected_univ (mem_univ p) (mem_univ q) (fun z _ => e z)

end Potential
end SquarePeg.LocalDegree
