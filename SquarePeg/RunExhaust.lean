import SquarePeg.RunWindow

/-!
# A single increasing sequence of genuine connected components

The weight of a component need never be defined. At every stage it
is the component of an actual zero, supported by the jump index on
clopens. In particular every point on the connected union carries a
nonzero jump.
-/
noncomputable section
namespace SquarePeg.Run
open Set LocalDegree

variable {r : Plane → ℝ} {j : Plane → ℤ} {p q : Plane}

namespace Window
variable (w v : Window r j p q)

def inc (h : w.D ⊆ v.D) (z : w.Z) : v.Z := ⟨⟨w.position z,h z.val.property⟩,z.property⟩

theorem inc_cont (h : w.D ⊆ v.D) : Continuous (w.inc v h) :=
  (w.continuous_position.subtype_mk _).subtype_mk _

theorem compatible (h : w.D ⊆ v.D) (U : Set v.Z) (c : IsClopen U) :
    v.test.weight.val U = w.test.weight.val (w.inc v h ⁻¹' U) :=
  w.test.compatible v.test (fun z => ⟨z.val,h z.property⟩)
    (continuous_subtype_val.subtype_mk _) (fun _ => rfl) rfl rfl (w.inc v h)
    (w.inc_cont v h) (fun _ => rfl) (fun _ => rfl) U c

def carries (K : Set Plane) : Prop :=
  ∃ x ∈ w.test.weight.support, K = w.position '' connectedComponent x

theorem facts {K : Set Plane} (c : w.carries K) :
    IsCompact K ∧ IsConnected K ∧ ∀ z ∈ K, z ∈ w.D ∧ r z = 0 ∧ j z ≠ 0 := by
  obtain ⟨x,hx,rfl⟩ := c
  refine ⟨isClosed_connectedComponent.isCompact.image w.continuous_position,
    isConnected_connectedComponent.image _ w.continuous_position.continuousOn,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨y.val.property,y.property,w.test.active (w.test.weight.saturated hx hy)⟩

theorem nested (V : ℕ → Window r j p q) (grow : ∀ n, (V n).D ⊆ (V (n+1)).D)
    (nonzero : (V 0).test.weight.val univ ≠ 0) :
    ∃ K : ℕ → Set Plane, Monotone K ∧ (∀ n, (V n).carries (K n)) ∧
      IsConnected (⋃ n, K n) ∧ ∀ z ∈ ⋃ n, K n, r z = 0 ∧ j z ≠ 0 := by
  let L : Stages (fun n => (V n).Z) ℤ :=
    ⟨fun n => (V n).inc _ (grow n),fun n => (V n).inc_cont _ (grow n),
      fun n => (V n).test.weight,nonzero,fun n => (V n).compatible _ (grow n)⟩
  obtain ⟨x,hx⟩ := L.common_support
  let K := fun n => (V n).position '' connectedComponent (L.up n x)
  have hc (n) : (V n).carries (K n) := ⟨_,hx n,rfl⟩
  have mono : Monotone K := by
    apply monotone_nat_of_le_succ
    rintro n _ ⟨z,hz,rfl⟩
    exact ⟨L.step n z,(L.cont n).mapsTo_connectedComponent (L.up n x) hz,rfl⟩
  obtain ⟨z,hz⟩ := ((V 0).facts (hc 0)).2.1.nonempty
  refine ⟨K,mono,hc,⟨⟨z,mem_iUnion.mpr ⟨0,hz⟩⟩,?_⟩,?_⟩
  · exact isPreconnected_iUnion ⟨z,mem_iInter.mpr fun n => mono (Nat.zero_le n) hz⟩
      fun n => ((V n).facts (hc n)).2.1.isPreconnected
  intro y hy
  obtain ⟨n,yn⟩ := mem_iUnion.mp hy
  exact (((V n).facts (hc n)).2.2 y yn).2

end Window
end SquarePeg.Run
