import SquarePeg.JumpRange

/-! The entire intermediate range occurs on one compact connected contact set. -/
noncomputable section
namespace SquarePeg.SidePasting
open Set

variable {T X : Type*} [MetricSpace T] [MetricSpace X]
  [CompactSpace T] [CompactSpace X] [ConnectedSpace T] [ConnectedSpace X]
  {R F M : T × X → ℝ} {p q : X} {s t : T} {δ : ℝ}

theorem Reading.crossing (h : Reading R F M s δ)
    (rp : R (s,p) < 0) (rq : R (s,q) < 0)
    (fp : 1/2 < F (s,p)) (fq : F (s,q) < 1/2)
    (sides : ∀ u, ∀ x ∈ ({p,q} : Set X), R (u,x) ≠ 0) (top : ∀ x, R (t,x) ≠ 0) :
    ∃ S : Set (T × X), IsCompact S ∧ IsConnected S ∧
      (∀ y ∈ S, R y = 0 ∧ M y = 0 ∧ 0 < F y) ∧
      (∃ x, (s,x) ∈ S ∧ 1-δ < F (s,x)) ∧
      (∃ x, (s,x) ∈ S ∧ F (s,x) < δ) ∧
      Icc δ (1-δ) ⊆ F '' S := by
  have ep : 1 ≤ near (F (s,p)) := Int.le_floor.mpr (by push_cast; linarith)
  have eq : near (F (s,q)) < 1 := Int.floor_lt.mpr (by push_cast; linarith)
  have lo : p ∉ right (fun x => R (s,x)) (fun x => near (F (s,x))) (fun x => near (M (s,x))) := by
    simp [right,show ¬ near (F (s,p)) ≤ 0 by omega,not_le.mpr rp]
  have hi : q ∉ left (fun x => R (s,x)) (fun x => near (F (s,x))) (fun x => near (M (s,x))) := by
    simp [left,not_le.mpr eq,not_le.mpr rq]
  obtain ⟨S,cs,cn,z,⟨u,⟨_,a,b⟩,hu⟩,⟨v,no,hv⟩⟩ := paired h.cont h.data lo hi sides top
  have eb (x : X) (hx : (s,x) ∈ S) : |F (s,x) - near (F (s,x))| < δ :=
    near_hit (s := {x | R (s,x) ≤ 0}) (f := fun x => F (s,x)) (x := x) h.small h.close
      (z _ hx).le
  change near (F (s,u)) = 1 at a
  have m : 1-δ < F (s,u) := by
    have v₀ := eb u hu
    rw [a,Int.cast_one] at v₀
    linarith [(abs_lt.mp v₀).1]
  have all := h.fixed cn z hu b (by linarith [h.small])
  have n : F (s,v) < δ := by
    have mv : near (M (s,v)) = 0 :=
      near_eq h.small (by rw [(all _ hv).1,Int.cast_zero,sub_self,abs_zero]; exact h.size)
    have fv : near (F (s,v)) = 0 := by
      rcases h.data.jump v (z _ hv) with same|step
      · exact same.trans mv
      exact False.elim (no ⟨z _ hv,step.trans (by rw [mv]; rfl),mv⟩)
    have w := eb v hv
    rw [fv,Int.cast_zero,sub_zero] at w
    exact (le_abs_self _).trans_lt w
  refine ⟨S,cs,cn,fun y hy => ⟨z y hy,all y hy⟩,⟨u,hu,m⟩,⟨v,hv,n⟩,?_⟩
  exact (Icc_subset_Icc n.le m.le).trans
    (cn.isPreconnected.intermediate_value hv hu (h.first.mono (fun y hy => (z y hy).le)))

end SquarePeg.SidePasting
