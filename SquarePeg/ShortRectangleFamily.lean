import SquarePeg.PrincipalRays

/-! A connected family of long-side rectangles localized to short parameter arcs. -/
noncomputable section
namespace SquarePeg.ShortRectangleFamily
open Set Real ChartBundle InvariantFour BalancedContinuum GapSlice
  PhysicalLevel Exchange ShortRectangles PrincipalRays
open scoped unitInterval

variable {γ : ℝ → ℂ}

private def middle (D : ChartData γ) (q : Four) : ℝ :=
  D.χ q.1.2 q.2.1 - D.χ q.2.1 q.1.2 + 1/2

private theorem continuous_middle (D : ChartData γ) :
    ContinuousOn (middle D) {q | TurnLabels.Ordered γ q} := by
  have hf : ContinuousOn (fun q : Four => D.χ q.1.2 q.2.1)
      {q | TurnLabels.Ordered γ q} := by
    refine D.χcont.comp (f := fun q : Four => (q.1.2,q.2.1)) (by fun_prop) ?_
    rintro _ ⟨a,b,d,c,u,v,w,z,rfl⟩
    exact ⟨D.ext_range (mem_range_self _), mem_range_self _, D.inj b d v (by linarith)⟩
  have hg : ContinuousOn (fun q : Four => D.χ q.2.1 q.1.2)
      {q | TurnLabels.Ordered γ q} := by
    refine D.χcont.comp (f := fun q : Four => (q.2.1,q.1.2)) (by fun_prop) ?_
    rintro _ ⟨a,b,d,c,u,v,w,z,rfl⟩
    exact ⟨D.ext_range (mem_range_self _), mem_range_self _, (D.inj b d v (by linarith)).symm⟩
  exact (hf.sub hg).add continuousOn_const

private def localArc (γ : ℝ → ℂ) (η : ℝ) (q : Four) : Prop :=
  ∃ a b d c, OnArc γ a b d c ∧ c-a < η ∧ q = ((γ a,γ b),(γ d,γ c))

private theorem locate (D : ChartData γ) {e η r β : ℝ} {q : Four}
    (he : e ≤ 1/2) (hem : e ≤ η/2)
    (far : ∀ u v : ℝ, v-u ∈ Icc e (1-e) → r ≤ ‖γ v - γ u‖)
    (hb : β ∈ Ioo (0:ℝ) e) (hq : q ∈ roots γ β) (hl : Long q)
    (hs : side q < r) :
    TurnLabels.Ordered γ q ∧ side (rot (rot q)) = side q ∧
      ((middle D q < 1/2 ∧ localArc γ η q) ∨
       (1/2 < middle D q ∧ localArc γ η (rot (rot q)))) := by
  obtain ⟨a,b,d,c,u,v,w,z,rfl,eq⟩ := coordinates D ⟨hb.1,by linarith [hb.2]⟩ hq
  have hm : γ b + γ c = γ a + γ d := by
    have ht := hq.1
    simp only [defect] at ht
    linear_combination ht
  have ha : OnArc γ a b d c := ⟨u,v,w,z,hm,hl⟩
  refine ⟨⟨a,b,d,c,u,v,w,z,rfl⟩,?_,?_⟩
  · change ‖γ c - γ d‖ = ‖γ b - γ a‖
    rw [show γ c - γ d = γ a - γ b by linear_combination hm, norm_sub_rev]
  · have hnear : ‖γ d - γ b‖ < r := (long_geometry hm hl).1.trans hs
    simp only [middle, D.gap_eq v (show d < b+1 by linarith)]
    rcases lt_or_ge (d-b) e with h|h
    · exact Or.inl ⟨h.trans_le he,a,b,d,c,ha,by linarith [hb.2],rfl⟩
    have hd : 1-e < d-b := lt_of_not_ge (fun l => (not_le.mpr hnear) (far b d ⟨h,l⟩))
    refine Or.inr ⟨by linarith,d,c,a+1,b+1,swap_arc D ha,by linarith,?_⟩
    rw [D.periodic a, D.periodic b]
    rfl

/-- Keep the real turns when relabeling the long sides. -/
theorem principal (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ S : Set Four, IsCompact S ∧ IsConnected S ∧
      (∀ q ∈ S, TurnLabels.Quarters D q ∧
        ∃ a b d c, OnArc γ a b d c ∧ c-a < η ∧ q = ((γ a,γ b),(γ d,γ c))) ∧
      (∃ q ∈ S, side q < ε) ∧ (∃ q ∈ S, δ ≤ side q) := by
  let e := min (η/2) (1/4)
  have he : 0 < e := lt_min (half_pos hη) (by norm_num)
  have he' : e ≤ 1/2 := (min_le_right _ _).trans (by norm_num)
  have hem : e ≤ η/2 := min_le_left _ _
  obtain ⟨r,hr,far⟩ := gap_floor D he he'
  obtain ⟨m,hm,sm⟩ := side_small D hr
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min he hm)
  obtain ⟨ye,ym⟩ := lt_min_iff.mp hy'
  obtain ⟨δ,hδ,floorD⟩ := band_separation D hy
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨n,hn',tiny⟩ := side_small D hε
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hy hn')
  obtain ⟨xy,xn⟩ := lt_min_iff.mp hx'
  let b := fun t : I => x + (y-x) * t
  have cb : Continuous b := by unfold b; fun_prop
  have hb (t : I) : b t ∈ Ioc (0 : ℝ) y := by
    unfold b
    exact ⟨add_pos_of_pos_of_nonneg hx (mul_nonneg (sub_nonneg.mpr xy.le) t.property.1),
      by linarith [mul_le_of_le_one_right (sub_nonneg.mpr xy.le) t.property.2]⟩
  obtain ⟨K,hK,ck,kk,cover⟩ := rectangles D hn cb
    (fun t => ⟨(hb t).1, by linarith [(hb t).2]⟩)
  let T := Prod.snd '' K
  have ct : IsCompact T := ck.image continuous_snd
  have kt : IsConnected T := kk.image _ continuous_snd.continuousOn
  have loc : ∀ q ∈ T, TurnLabels.Ordered γ q ∧ side (rot (rot q)) = side q ∧
      ((middle D q < 1/2 ∧ localArc γ η q) ∨
       (1/2 < middle D q ∧ localArc γ η (rot (rot q)))) := by
    rintro _ ⟨⟨t,q⟩,hp,rfl⟩
    obtain ⟨hq,_,hl,_⟩ := hK hp
    exact locate D he' hem far ⟨(hb t).1,(hb t).2.trans_lt ye⟩ hq hl
      (sm _ ⟨(hb t).1,(hb t).2.trans_lt ym⟩ _ hq)
  have turns : ∀ q ∈ T, TurnLabels.Quarters D q := by
    rintro _ ⟨⟨t,q⟩,hp,rfl⟩
    exact (hK hp).2.2.2
  obtain ⟨A,hA⟩ := cover 0
  obtain ⟨B,hB⟩ := cover 1
  have ha : A ∈ T := ⟨(0,A),hA,rfl⟩
  have hb' : B ∈ T := ⟨(1,B),hB,rfl⟩
  have lo : side A < ε := by
    apply tiny x ⟨hx,xn⟩
    simpa [b] using (hK hA).1
  have hi : δ ≤ side B := by
    have hsep := floorD B ⟨y,⟨le_rfl,by linarith⟩,by simpa [b] using (hK hB).1⟩
    unfold side
    rw [norm_sub_rev]
    exact (le_min_iff.mp (le_min_iff.mp hsep).1).1
  by_cases hs : ∃ q ∈ T, middle D q < 1/2
  · obtain ⟨q,hq,hlt⟩ := hs
    refine ⟨T,ct,kt,?_,⟨A,ha,lo⟩,⟨B,hb',hi⟩⟩
    intro p hp
    refine ⟨turns p hp,?_⟩
    rcases (loc p hp).2.2 with h | h
    · exact h.2
    have cm := (continuous_middle D).mono (show T ⊆ {p | TurnLabels.Ordered γ p}
      from fun z hz => (loc z hz).1)
    obtain ⟨z,hz,eq⟩ := kt.isPreconnected.intermediate_value hq hp cm
      (show (1/2 : ℝ) ∈ Icc (middle D q) (middle D p) from ⟨hlt.le,h.1.le⟩)
    rcases (loc z hz).2.2 with l | l
    · exact (l.1.ne eq).elim
    · exact (l.1.ne eq.symm).elim
  · have cr := continuous_rot.comp continuous_rot
    refine ⟨(rot ∘ rot) '' T,ct.image cr,kt.image _ cr.continuousOn,?_,
      ⟨_,⟨A,ha,rfl⟩,?_⟩,⟨_,⟨B,hb',rfl⟩,?_⟩⟩
    · rintro _ ⟨q,hq,rfl⟩
      obtain ⟨u,v,w,z⟩ := turns q hq
      refine ⟨⟨w,z,u,v⟩,?_⟩
      exact ((loc q hq).2.2.resolve_left (fun l => hs ⟨q,hq,l.1⟩)).2
    · exact ((loc A ha).2.1).trans_lt lo
    · exact hi.trans_eq (loc B hb').2.1.symm

theorem spanning (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ S : Set Four, IsCompact S ∧ IsConnected S ∧
      (∀ q ∈ S, ∃ a b d c, OnArc γ a b d c ∧ c-a < η ∧ q = ((γ a,γ b),(γ d,γ c))) ∧
      (∃ q ∈ S, side q < ε) ∧ (∃ q ∈ S, δ ≤ side q) := by
  obtain ⟨δ,hδ,h⟩ := principal D hn hη
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨S,cs,ks,loc,lo,hi⟩ := h ε hε
  exact ⟨S,cs,ks,fun q hq => (loc q hq).2,lo,hi⟩

end SquarePeg.ShortRectangleFamily
end
