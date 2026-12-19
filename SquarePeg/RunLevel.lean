import SquarePeg.RunEnds

/-! A compact connected crossing with compact end sets and room to reroute. -/
noncomputable section
namespace SquarePeg.Run
open Set
open scoped unitInterval

variable {T : Set Plane} {p q : Plane} {a b : ℝ} {Q r : Plane → ℝ} {j : Plane → ℤ}

theorem level (o : IsOpen T) (k : Convex ℝ T)
    (hr : Continuous r) (hj : ContinuousOn j {z ∈ T | r z = 0})
    (l : End r j T p a) (h : End r j T q b)
    (c : Continuous Q) (diag : ∀ x, Q (x,x) = 0)
    {d : ℝ} (hd : 0 < d) (big : ∀ t, d < Q (between p q t)) :
    ∃ L ⊆ T, IsCompact L ∧ IsConnected L ∧ (∀ z ∈ L, Q z = d) ∧
      ∃ K ⊆ T, IsCompact K ∧ ∃ x ∈ L, ∃ y ∈ L, Free r j K p x ∧ Free r j K q y := by
  obtain ⟨A,hp,ha,pa,sa⟩ := l.paths o hr hj
  obtain ⟨B,hq,hb,pb,sb⟩ := h.paths o hr hj
  obtain ⟨u,hu,v,hv,small⟩ := small_join c diag ha hb hd
  have g := pa.joinedIn u hu p hp
  have f := pb.joinedIn v hv q hq
  let α := g.somePath
  let β := f.somePath
  have m (t) := sa (g.somePath_mem t)
  have n (t) := sb (f.somePath_mem t)
  let H := fun z : I × I => between (α z.2) (β z.2) z.1
  have ch : Continuous H := by unfold H between; fun_prop
  have im (z) : H z ∈ T := k.add_smul_sub_mem (m z.2).1 (n z.2).1 z.1.property
  have lo (t) : Q (H (t,0)) - d < 0 := by
    unfold H
    rw [α.source,β.source]
    exact sub_neg.mpr (small t)
  have hi (t) : 0 < Q (H (t,1)) - d := by
    unfold H
    rw [α.target,β.target]
    exact sub_pos.mpr (big t)
  obtain ⟨S,cs,cn,s,all⟩ := Exchange.continuum_projection (fun z => Q (H z) - d)
    ((c.comp ch).sub continuous_const) 0 1 lo hi
  obtain ⟨x,hx⟩ := all 0
  obtain ⟨y,hy⟩ := all 1
  have ca : IsCompact (range α) := isCompact_range α.continuous
  have cb : IsCompact (range β) := isCompact_range β.continuous
  have sub : range α ∪ range β ⊆ T := by
    rintro _ (⟨t,rfl⟩|⟨t,rfl⟩)
    · exact (m t).1
    exact (n t).1
  refine ⟨H '' S,fun z hz => ?_,cs.image ch,cn.image _ ch.continuousOn,?_,
    _,sub,ca.union cb,α x,⟨(0,x),hx,?_⟩,β y,⟨(1,y),hy,?_⟩,?_,?_⟩
  · obtain ⟨z,_,rfl⟩ := hz
    exact im _
  · rintro _ ⟨z,hz,rfl⟩
    exact sub_eq_zero.mp (s z hz)
  · simp [H,between]
  · simp [H,between]
  · refine ⟨range α,subset_union_left,isPreconnected_range α.continuous,
      ⟨1,α.target⟩,mem_range_self _,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (m t).2
  refine ⟨range β,subset_union_right,isPreconnected_range β.continuous,
    ⟨1,β.target⟩,mem_range_self _,?_⟩
  rintro _ ⟨t,rfl⟩
  exact (n t).2

/-- Staying on a positive level prevents a horizontal slide from
reaching the missing diagonal. -/
theorem slide_compact (c : Continuous Q) (diag : ∀ x, Q (x,x) = 0)
    (slide : ∀ z ∈ T, ∀ x ∈ Ico z.1 z.2, (x,z.2) ∈ T)
    {L : Set Plane} (s : L ⊆ T) (h : IsCompact L) {d : ℝ} (hd : 0 < d) :
    ∃ K ⊆ T, IsCompact K ∧
      ∀ z ∈ L, ∀ x ∈ Icc z.1 z.2, Q (x,z.2) = d → (x,z.2) ∈ K := by
  let f := fun z : Plane × ℝ => (z.2,z.1.2)
  have cf : Continuous f := continuous_snd.prodMk (continuous_snd.comp continuous_fst)
  let A := {z : Plane × ℝ | z.1.1 ≤ z.2 ∧ z.2 ≤ z.1.2 ∧ Q (f z) = d}
  have ca : IsClosed A := (isClosed_le (continuous_fst.comp continuous_fst)
    continuous_snd).inter ((isClosed_le continuous_snd
      (continuous_snd.comp continuous_fst)).inter (isClosed_eq (c.comp cf) continuous_const))
  obtain ⟨l,hl⟩ := (h.image continuous_fst).bddBelow
  obtain ⟨u,hu⟩ := (h.image continuous_snd).bddAbove
  refine ⟨_,?_,((h.prod (isCompact_Icc (a := l) (b := u))).inter_right ca).image cf,?_⟩
  · rintro _ ⟨⟨z,x⟩,⟨⟨hz,_⟩,le,ub,e⟩,rfl⟩
    have lt : x < z.2 := lt_of_le_of_ne ub (by
      intro eq
      change Q (x,z.2) = d at e
      rw [eq,diag] at e
      exact hd.ne e)
    exact slide z (s hz) x ⟨le,lt⟩
  intro z hz x hx e
  exact ⟨(z,x),⟨⟨hz,(hl ⟨z,hz,rfl⟩).trans hx.1,hx.2.trans (hu ⟨z,hz,rfl⟩)⟩,
    hx.1,hx.2,e⟩,rfl⟩

end SquarePeg.Run
