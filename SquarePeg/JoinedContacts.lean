import SquarePeg.MotionEdges

/-! One compact connected set of separated four-point configurations,
with exits on opposite sides of the common support parameter. -/

noncomputable section
namespace SquarePeg.Oblique.Setup
open Set Grid Support Exchange SideIndex AlignedIncidence FluxBridge GapDeformation
open scoped unitInterval
variable (W : Setup)

theorem bridge (missing : ¬ Located W.G W.B W.U W.η) :
    Bridges (Active W.F W.g) (W.zone W.lo) (W.zone W.hi) := by
  have cm (t : I → I) (ct : Continuous t) : Continuous (motion t) := by
    unfold motion
    fun_prop
  have side (t : I → I) (last : ∀ p : Cube, p.1 = t 1 → p ∈ Active W.F W.g → W.g p ≤ 0) :
      Exit W.F W.g (motion t) (W.zone t) := by
    intro p act e
    refine ⟨?_,p.1,rfl⟩
    rcases e with e|e|e
    · exact e
    · exact le_antisymm (last _ (congrArg t e) act) act.2
    · exact False.elim (e (W.interior missing (p := motion t p) act))
  have compact : IsCompact (Active W.F W.g) :=
    ((isClosed_eq W.contF continuous_const).inter (isClosed_le continuous_const W.contg)).isCompact
  refine join_motions W.F W.g _ _ W.contF W.contg (cm _ W.cl) (cm _ W.ch) compact
    (fun p => by simp [motion,W.seam]) (W.initial missing) W.circulation_ne
    _ _ (W.closed_zone _ W.cl) (W.closed_zone _ W.ch) (side _ ?_) (side _ ?_)
  · intro p h _
    apply min_le_of_right_le
    rw [h]
    exact sub_nonpos.mpr (W.bottom p.2.1)
  · intro p h act
    have m := W.top _ (W.hits act.1).1
    rw [← h] at m
    unfold cornerP at m
    have e := (coords (W.B p.1) (W.U p.2.1) (W.a p) (W.b p)).2.1
    have b := (W.split p).1.trans (W.split p).2
    exact min_le_of_left_le (by linarith)

def Crossing : Prop :=
  ∃ S ⊆ Active W.F W.g, IsCompact S ∧ IsConnected S ∧
    (∃ x ∈ S, x.1 < W.lo 0 ∧ W.g x = 0) ∧
    (∃ z ∈ S, z.1 = W.lo 0 ∧ 0 < W.g z) ∧
    (∃ y ∈ S, W.lo 0 < y.1 ∧ W.g y = 0) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ S, ε ≤ W.a p + W.b p)

theorem square_or_crossing : Located W.G W.B W.U W.η ∨ W.Crossing := by
  by_cases h : Located W.G W.B W.U W.η
  · exact .inl h
  obtain ⟨S,sub,cp,con,⟨x,hx,ex,t,et⟩,⟨y,hy,ey,u,eu⟩⟩ := W.bridge h
  have initial_pos (p : Cube) (hp : p ∈ S) (eq : p.1 = W.lo 0) : 0 < W.g p := by
    have e := (sub hp).1
    obtain ⟨v,q⟩ := p
    dsimp only at eq
    subst v
    exact (W.initial h q e).2
  have left : x.1 ≤ W.lo 0 := et ▸ W.down t
  have right : W.lo 0 ≤ y.1 := eu ▸ W.up u
  obtain ⟨z,hz,ez⟩ := con.isPreconnected.intermediate_value hx hy
    (continuous_fst.continuousOn : ContinuousOn (fun p : Cube => p.1) S) ⟨left,right⟩
  refine .inr ⟨S,sub,cp,con,⟨x,hx,left.lt_of_ne (fun e => (initial_pos x hx e).ne' ex),ex⟩,
    ⟨z,hz,ez,initial_pos z hz ez⟩,
    ⟨y,hy,right.lt_of_ne (fun e => (initial_pos y hy e.symm).ne' ey),ey⟩,?_⟩
  obtain ⟨p,hp,low⟩ := cp.exists_isMinOn con.nonempty (W.ca.add W.ce).continuousOn
  have a := W.strict p (W.nonzero h (sub hp).1)
  exact ⟨_,add_pos a (a.trans_le (W.split p).2),fun _ hq => low hq⟩

end SquarePeg.Oblique.Setup
