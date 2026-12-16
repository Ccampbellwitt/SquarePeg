import SquarePeg.GridEdges
import SquarePeg.GridLocal
import SquarePeg.GridSeparation
import SquarePeg.SupportSweep

/-!
# A connected zero set from one boundary winding

Coordinates are (angle, radius, mark). A nonzero change of argument
along the edge at radius zero forces a connected set of zeros from
angle zero to angle one. On the other three edges we use the cut
along the positive real axis. The boundary exclusions may fail at
the two limiting angles.
-/

namespace SquarePeg.Grid
open Set Support AlignedIncidence
open scoped unitInterval

def OffRay (z : ℂ) : Prop := z ≠ 0 ∧ bearing z ≠ 1

private theorem span_closed {G : Cube → ℂ} (cg : Continuous G)
    (base : ∀ t s, G (t,0,s) ≠ 0)
    (far : ∀ t s, OffRay (G (t,1,s)))
    (bot : ∀ t r, OffRay (G (t,r,0)))
    (top : ∀ t r, OffRay (G (t,r,1)))
    (change : Changes (fun s => bearing (G (0,0,s))) 0 1) : Spans G 0 1 := by
  by_contra miss
  obtain ⟨h,ch,sep⟩ := grid_separation cg miss
  have nz (x : Cube) (e : G x = 0) :
      x.2.1 ≠ 0 ∧ x.2.1 ≠ 1 ∧ x.2.2 ≠ 0 ∧ x.2.2 ≠ 1 := by
    obtain ⟨t,r,s⟩ := x
    change G (t,r,s) = 0 at e
    exact ⟨fun eq => base t s (eq ▸ e), fun eq => (far t s).1 (eq ▸ e),
      fun eq => (bot t r).1 (eq ▸ e),fun eq => (top t r).1 (eq ▸ e)⟩
  obtain ⟨δ,hδ,loc⟩ := uniform_local cg ch nz sep
  obtain ⟨l,cl,el,diff⟩ := change
  have all (x : I) : x ∈ Icc (0:I) 1 := ⟨bot_le,le_top⟩
  have cont : Continuous l :=
    continuous_iff_continuousOn_univ.mpr (cl.mono (fun x _ => all x))
  have e := cube_edges cg (far 0) (bot 0) (top 0) cont (fun s => el s (all s)) ⟨δ,hδ,h,loc⟩
  apply diff
  dsimp only
  linarith

private theorem map_span {G : Cube → ℂ} {H : Cube → Cube} {a b : I}
    (ch : Continuous H) (l : ∀ x : Cube, x.1 = 0 → (H x).1 = a)
    (r : ∀ x : Cube, x.1 = 1 → (H x).1 = b)
    (hs : Spans (G ∘ H) 0 1) : Spans G a b := by
  obtain ⟨S,conn,z,⟨x,hx,left⟩,⟨y,hy,right⟩⟩ := hs
  refine ⟨H '' S,conn.image _ ch.continuousOn,?_,⟨H x,mem_image_of_mem _ hx,l x left⟩,
      H y,mem_image_of_mem _ hy,r y right⟩
  rintro _ ⟨u,hu,rfl⟩
  exact z u hu

private theorem clipped_span {G : Cube → ℂ} (cg : Continuous G)
    (base : ∀ t s, G (t,0,s) ≠ 0)
    (far : ∀ t s, OffRay (G (t,1,s)))
    (bot : ∀ t ∈ Ioo (0:I) 1, ∀ r, OffRay (G (t,r,0)))
    (top : ∀ t ∈ Ioo (0:I) 1, ∀ r, OffRay (G (t,r,1)))
    (change : ∀ t ∈ Ioo (0:I) 1, Changes (fun s => bearing (G (t,0,s))) 0 1)
    (k : I → I) (ck : Continuous k) (inner : ∀ t, k t ∈ Ioo (0:I) 1) :
    Spans G (k 0) (k 1) := by
  let H : Cube → Cube := fun x => (k x.1,x.2)
  have ch : Continuous H := (ck.comp continuous_fst).prodMk continuous_snd
  apply map_span ch (fun x e => congrArg k e) (fun x e => congrArg k e)
  exact span_closed (G := G ∘ H) (cg.comp ch)
    (fun t => base (k t)) (fun t => far (k t)) (fun t => bot (k t) (inner t))
    (fun t => top (k t) (inner t)) (change (k 0) (inner 0))

/-- Interior exclusions suffice, including when the zero set touches
an end of the mark interval at a limiting angle. -/
theorem span {G : Cube → ℂ} (cg : Continuous G)
    (base : ∀ t s, G (t,0,s) ≠ 0)
    (far : ∀ t s, OffRay (G (t,1,s)))
    (bot : ∀ t ∈ Ioo (0:I) 1, ∀ r, OffRay (G (t,r,0)))
    (top : ∀ t ∈ Ioo (0:I) 1, ∀ r, OffRay (G (t,r,1)))
    (change : ∀ t ∈ Ioo (0:I) 1, Changes (fun s => bearing (G (t,0,s))) 0 1) :
    Spans G 0 1 := by
  apply spans_of_interior cg
  intro a b ha ab hb
  let k : I → I := fun t => max a (min b t)
  have ck : Continuous k := by unfold k; fun_prop
  have inner (t : I) : k t ∈ Ioo (0:I) 1 :=
    ⟨ha.trans_le (le_max_left _ _),lt_of_le_of_lt
      (max_le ab.le (min_le_left _ _)) hb⟩
  have kl : k 0 = a := max_eq_left ((min_le_right b (0:I)).trans ha.le)
  have kr : k 1 = b :=
    (congrArg (max a) (min_eq_left hb.le)).trans (max_eq_right ab.le)
  have hs := clipped_span cg base far bot top change k ck inner
  rw [kl, kr] at hs
  exact hs

end SquarePeg.Grid
