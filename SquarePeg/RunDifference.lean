import SquarePeg.RunTransfer

/-!
# Subtracting a global index from a local count

If the endpoints are connected off the global jump, the pushed local
weight is unchanged by subtracting that jump. This holds on each
global clopen separately, even when a local component has cancellation.
-/
noncomputable section
namespace SquarePeg.Run.Window
open Set LocalDegree

variable {r : Plane → ℝ} {j k : Plane → ℤ} {p q : Plane}
  (w : Window r j p q) (v : Window r k p q)

def difference (s : w.D ⊆ v.D) : Window r (j-k) p q where
  D := w.D
  compact := w.compact
  convex := w.convex
  left := w.left
  right := w.right
  cont := w.cont
  charge := w.charge.sub (v.charge.mono (fun _ m => ⟨s m.1,m.2⟩))

theorem free_val (f : Free r k v.D p q) {U : Set v.Z} (c : IsClopen U) :
    v.test.weight.val U = 0 := by
  obtain ⟨S,h,x,y,g⟩ := v.move (a := v.test.p) (b := v.test.q) f
  exact v.test.off c h x y (fun a b _ => g a b)

theorem subtract (s : w.D ⊆ v.D) (U : Set v.Z) (c : IsClopen U) :
    ((w.difference v s).send v s).val U =
    (w.send v s).val U - v.test.weight.val U := by
  let f : w.D → v.D := fun x => ⟨x,s x.property⟩
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  let V := w.embed v s ⁻¹' U
  have a : IsClopen V := c.preimage (w.embed_cont v s)
  let A := w.test.piece V a
  let B := (v.test.piece U c).pull f cf
  have h (z : w.Z) : (A.sub B).jump z = V.indicator (w.difference v s).test.j z := by
    have e : (A.sub B).jump z = A.jump z - (v.test.piece U c).jump (w.embed v s z) := by
      change _ = A.jump z - B.jump z
      unfold Potential.jump Potential.sub
      dsimp
      omega
    rw [e,v.test.prescribed]
    rw [show A.jump z = V.indicator w.test.j z from w.test.prescribed V a z]
    by_cases m : w.embed v s z ∈ U
    · rw [indicator_of_mem (show z ∈ V from m),indicator_of_mem m,indicator_of_mem (show z ∈ V from m)]
      rfl
    rw [indicator_of_notMem (show z ∉ V from m),indicator_of_notMem m,
      indicator_of_notMem (show z ∉ V from m),sub_zero]
  change (w.difference v s).test.count V = w.test.count V - v.test.count U
  rw [(w.difference v s).test.evaluate a (A.sub B) h, Potential.index_sub,
    w.test.evaluate a A (w.test.prescribed V a),v.test.evaluate c _ (v.test.prescribed _ c)]
  rfl

theorem translate (s : w.D ⊆ v.D) (f : Free r k v.D p q)
    (U : Set v.Z) (c : IsClopen U) :
    (w.send v s).val U = ((w.difference v s).send v s).val U := by
  rw [w.subtract v s U c,v.free_val f c,sub_zero]

end SquarePeg.Run.Window
