import SquarePeg.MotionData

/-! Read the jump at the shared anchor and exclude all unintended exits. -/

noncomputable section
namespace SquarePeg.Oblique.Setup
open Set Grid Support Exchange SideIndex AlignedIncidence FluxBridge GapDeformation
open scoped unitInterval
variable (W : Setup)

private theorem clear_width (p : Cube)
    (h : W.D < (W.U p.2.1).re - (W.B p.1).re + W.a p + W.b p) :
    Safe (W.F p) := by
  rw [Safe,(W.readings p).1,(W.readings p).2]
  by_contra! bad
  have x := (W.strip _ bad.1).1
  have y := (W.strip _ (le_of_eq bad.2.symm)).2
  unfold cornerP at x
  unfold cornerQ at y
  obtain ⟨p1,_,q1,_⟩ := coords (W.B p.1) (W.U p.2.1) (W.a p) (W.b p)
  linarith

theorem circulation_ne :
    DiagonalMeans.circulation (fun p => W.F (W.lo 0,p)) ≠ 0 := by
  have cf := W.contF
  refine jump_flux _ (by fun_prop) ?_ ?_ ?_
  · simpa only [W.origin (p := (W.lo 0,_,0)) rfl] using W.jump
  · intro u hu t
    by_cases e : t = 0
    · rw [W.origin (p := (W.lo 0,u,t)) e]
      exact W.clear u hu
    apply W.clear_width
    have pos := W.strict (W.lo 0,u,t) e
    have ord := (W.split (W.lo 0,u,t)).2
    dsimp only
    rw [W.left,W.ends u hu]
    linarith
  · intro u
    apply W.clear_width
    dsimp only
    rw [W.left]
    linarith [W.finish (W.lo 0,u,1) rfl,W.right u]

theorem nonzero (missing : ¬ Located W.G W.B W.U W.η)
    {p : Cube} (e : W.F p = 0) : p.2.2 ≠ 0 := by
  intro z
  obtain ⟨x,y⟩ := W.hits e
  obtain ⟨a,b⟩ := W.start p z
  have v : (⟨0,0⟩ : ℂ) = 0 := rfl
  simp only [cornerP,cornerQ,P,Q,a,b,neg_zero,v,add_zero] at x y
  exact missing ⟨p.2.1,p.1,W.base _,W.arc _,x,y,W.sep _ _⟩

theorem interior (missing : ¬ Located W.G W.B W.U W.η)
    {p : Cube} (h : p ∈ Active W.F W.g) : DiagonalMeans.Inside p.2 := by
  obtain ⟨s,d⟩ := le_min_iff.mp h.2
  have z := W.nonzero missing h.1
  have a := W.strict p z
  have b := (W.split p).2
  have notend (e : p.2.1 = 0 ∨ p.2.1 = 1) : False := by
    have r := W.ends _ e
    have y := (W.strip _ (le_of_eq ((W.readings p).2.symm.trans
      (congrArg Complex.im h.1)).symm)).2
    unfold cornerQ at y
    have m := (coords (W.B p.1) (W.U p.2.1) (W.a p) (W.b p)).2.2.1
    linarith
  refine ⟨fun e => notend (.inl e),fun e => notend (.inr e),z,?_⟩
  intro one
  have safe := W.clear_width p (by linarith [W.finish p one])
  simp [Safe,h.1] at safe

theorem initial (missing : ¬ Located W.G W.B W.U W.η)
    (p : DiagonalMeans.Box) (e : W.F (W.lo 0,p) = 0) :
    DiagonalMeans.Inside p ∧ 0 < W.g (W.lo 0,p) := by
  have x := (W.strip _ (le_of_eq ((W.zero _).mpr (W.hits e).1).symm)).1
  have a := W.strict _ (W.nonzero missing e)
  have y := (coords (W.B (W.lo 0)) (W.U p.1) (W.a (W.lo 0,p)) (W.b (W.lo 0,p))).1
  have g : 0 < W.g (W.lo 0,p) := by
    unfold cornerP at x
    dsimp only [g] at x ⊢
    exact lt_min (by rw [W.left,sub_zero]; exact W.right _) (by linarith [W.left])
  exact ⟨W.interior missing (p := (W.lo 0,p)) ⟨e,g.le⟩,g⟩

end SquarePeg.Oblique.Setup
