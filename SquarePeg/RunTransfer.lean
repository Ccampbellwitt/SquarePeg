import SquarePeg.RunNeutral

/-!
# Recording a local count on a larger contact space

Keep the zero sets of both windows, including zeros ignored by the local
jump. A supported component of the larger window must receive a supported
component from the smaller window.
-/
noncomputable section
namespace SquarePeg.Run
open Set LocalDegree

variable {r : Plane → ℝ} {j k : Plane → ℤ} {p q : Plane}

namespace Window
variable (w : Window r j p q) (v : Window r k p q)

def embed (s : w.D ⊆ v.D) (x : w.Z) : v.Z :=
  ⟨⟨w.position x,s x.val.property⟩,x.property⟩

theorem embed_cont (s : w.D ⊆ v.D) : Continuous (w.embed v s) :=
  (w.continuous_position.subtype_mk _).subtype_mk _

def send (s : w.D ⊆ v.D) : Weight v.Z ℤ where
  val U := w.test.weight.val (w.embed v s ⁻¹' U)
  empty := w.test.weight.empty
  add _ _ a b d := w.test.weight.add _ _
    (a.preimage (w.embed_cont v s)) (b.preimage (w.embed_cont v s))
    (d.preimage (w.embed v s))

theorem agree (s : w.D ⊆ v.D) (u : Window r j p q)
    (a : w.D ⊆ u.D) (b : u.D ⊆ v.D) (U : Set v.Z) (h : IsClopen U) :
    (w.send v s).val U = (u.send v b).val U :=
  (w.compatible u a _ (h.preimage (u.embed_cont v b))).symm

def receives (K : Set Plane) := ∃ L ⊆ K, w.carries L

theorem receives_mono {K L : Set Plane} (h : w.receives K) (s : K ⊆ L) :
    w.receives L := by
  obtain ⟨M,t,c⟩ := h
  exact ⟨M,t.trans s,c⟩

theorem receive (s : w.D ⊆ v.D) (d : Weight v.Z ℤ)
    (h : ∀ U, IsClopen U → d.val U = (w.send v s).val U) {x : v.Z} (hx : x ∈ d.support) :
    w.receives (v.position '' connectedComponent x) := by
  obtain ⟨y,hy,m⟩ := w.test.weight.lift_component d (w.embed_cont v s) h hx
  refine ⟨_,?_,y,hy,rfl⟩
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨w.embed v s t, (connectedComponent_eq m).symm.subset
    ((w.embed_cont v s).mapsTo_connectedComponent y ht),rfl⟩

end Window
end SquarePeg.Run
