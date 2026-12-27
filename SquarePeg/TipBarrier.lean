import SquarePeg.TipMargins

/-!
# Record levels prevent collapse in a connected family

Two closed subarcs give an intermediate value argument for a vertex
of a rectangle. This works on an arbitrary connected set, even if no
path through the family is available.
-/

noncomputable section
namespace SquarePeg.TipBarrier
open Set Exchange ChartBundle InvariantFour ShortRectangles PhysicalLevel
  TipPatch TipRecords

variable {γ : ℝ → ℂ} {t r : ℝ} {S : Set Four}

private theorem hit (D : ChartData γ) {L R : ℝ} (h : R < L+1) (ks : IsConnected S)
    {f : Four → ℂ} (cf : Continuous f) (inArc : MapsTo f S (γ '' Icc L R))
    {u : ℝ} (left : ∃ q ∈ S, f q ∈ γ '' Icc L u)
    (right : ∃ q ∈ S, f q ∈ γ '' Icc u R) :
    ∃ q ∈ S, ∀ x ∈ Icc L R, γ x = f q → x = u := by
  let U := f ⁻¹' (γ '' Icc L u)
  let V := f ⁻¹' (γ '' Icc u R)
  have cu : IsClosed U := (isCompact_Icc.image D.cont).isClosed.preimage cf
  have cv : IsClosed V := (isCompact_Icc.image D.cont).isClosed.preimage cf
  have cov : S ⊆ U ∪ V := by
    intro p hp
    obtain ⟨x,hx,ex⟩ := inArc hp
    rcases le_total x u with l|l
    · exact Or.inl ⟨x,⟨hx.1,l⟩,ex⟩
    exact Or.inr ⟨x,⟨l,hx.2⟩,ex⟩
  obtain ⟨q,hq,⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ :=
    isPreconnected_closed_iff.mp ks.isPreconnected U V cu cv cov left right
  refine ⟨q,hq,?_⟩
  intro z hz ez
  rcases lt_trichotomy z u with hz'|e|hz'
  · exact (D.inj z y (hz'.trans_le hy.1)
      (hy.2.trans_lt (h.trans_le (add_le_add_right hz.1 1))) (ez.trans ey.symm)).elim
  · exact e
  · exact (D.inj x z (hx.2.trans_lt hz')
      (hz.2.trans_lt (h.trans_le (add_le_add_right hx.1 1))) (ex.trans ez.symm)).elim

private theorem bounds {a b d c : ℝ}
    (ha : t-r/2 < a) (hc : c < t+r/2) (h : OnArc γ a b d c) :
    a ∈ Icc (t-r/2) (t+r/2) ∧ c ∈ Icc (t-r/2) (t+r/2) := by
  have e := h.1.trans (h.2.1.trans h.2.2.1)
  exact ⟨⟨ha.le,(e.trans hc).le⟩,(ha.trans e).le,hc.le⟩

/-- A fixed lower bound on the large end supplies two records each
connected collapse would have to cross. The two signs cannot coexist. -/
theorem barrier (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (hr : 0 < r) (hr' : r < 1/4) (hs : Straddles γ t r)
    (hR : Records γ t r) : Barrier γ t (r/2) := by
  obtain ⟨f,cf,nz,records⟩ := hR
  intro δ hδ
  obtain ⟨η,hη,big⟩ := TipMargins.big D hn hr hr' hs hδ
  obtain ⟨u,hu,v,hv,pos,neg⟩ := records η hη
  have hρ := lt_min (sub_pos.mpr hu.2) (sub_pos.mpr hv.1)
  obtain ⟨ε,hε,small⟩ := TipMargins.small D hn hr hr' hs hρ
  have narrow : t+r/2 < t-r/2+1 := by linarith
  refine ⟨ε,hε,?_⟩
  rintro S sub ks ⟨p,hp,large⟩ q hq
  by_contra! tiny
  obtain ⟨a,b,d,c,ha,hc,h,ep⟩ := sub hp
  obtain ⟨x,y,z,w,hx,hw,k,eq⟩ := sub hq
  rw [ep] at large
  rw [eq] at tiny
  obtain ⟨l₁,r₁⟩ := big _ _ _ _ ha hc h large
  obtain ⟨l₂,r₂⟩ := small _ _ _ _ hx hw k tiny
  have first : MapsTo (fun j : Four => j.1.1) S (γ '' Icc (t-r/2) (t+r/2)) := by
    intro j hj
    obtain ⟨a',b',d',c',ha',hc',h',rfl⟩ := sub hj
    exact ⟨a',(bounds ha' hc' h').1,rfl⟩
  have last : MapsTo (fun j : Four => j.2.2) S (γ '' Icc (t-r/2) (t+r/2)) := by
    intro j hj
    obtain ⟨a',b',d',c',ha',hc',h',rfl⟩ := sub hj
    exact ⟨c',(bounds ha' hc' h').2,rfl⟩
  have ux : u ≤ x := by linarith only [l₂,min_le_left (t-u) (v-t)]
  have wv : w ≤ v := by linarith only [r₂,min_le_right (t-u) (v-t)]
  obtain ⟨i,hi,ei⟩ := hit D narrow ks (continuous_fst.comp continuous_fst) first
    (u := u) ⟨p,hp,a,⟨ha.le,(l₁.trans hu.1).le⟩,by rw [ep]; rfl⟩
    ⟨q,hq,x,⟨ux,(bounds hx hw k).1.2⟩,by rw [eq]; rfl⟩
  obtain ⟨j,hj,ej⟩ := hit D narrow ks (continuous_snd.comp continuous_snd) last
    (u := v) ⟨q,hq,w,⟨(bounds hx hw k).2.1,wv⟩,by rw [eq]; rfl⟩
    ⟨p,hp,c,⟨(hv.2.trans r₁).le,hc.le⟩,by rw [ep]; rfl⟩
  have pi : 0 < f i := by
    obtain ⟨A,B,E,C,hA,hC,H,rfl⟩ := sub hi
    obtain rfl := ei A (bounds hA hC H).1 rfl
    exact pos B E C (by linarith only [hr,hA]) (by linarith only [hr,hC]) H
  have nj : f j < 0 := by
    obtain ⟨A,B,E,C,hA,hC,H,rfl⟩ := sub hj
    obtain rfl := ej C (bounds hA hC H).2 rfl
    exact neg A B E (by linarith only [hr,hA]) (by linarith only [hr,hC]) H
  obtain ⟨s,hsub,es⟩ := ks.isPreconnected.intermediate_value hj hi cf.continuousOn
    (show (0:ℝ) ∈ Icc (f j) (f i) from ⟨nj.le,pi.le⟩)
  obtain ⟨A,B,E,C,hA,hC,H,e⟩ := sub hsub
  exact nz s ⟨A,B,E,C,by linarith only [hr,hA],by linarith only [hr,hC],H,e⟩ es

theorem stop_of_records (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (h : ∃ r : ℝ, 0 < r ∧ Straddles γ t r ∧ Records γ t r) :
    Stops γ t := by
  obtain ⟨r,hr,hs,f,cf,nz,walls⟩ := h
  let e := min r (1/8)
  have he : 0 < e := lt_min hr (by norm_num)
  have er : e ≤ r := min_le_left _ _
  have e' : e < 1/4 := (min_le_right _ _).trans_lt (by norm_num)
  have s : Straddles γ t e := by
    intro a b d c x y
    exact hs a b d c (by linarith) (by linarith)
  have recs : Records γ t e := by
    refine ⟨f,cf,?_,?_⟩
    · rintro q ⟨a,b,d,c,ha,hc,k,eq⟩
      exact nz q ⟨a,b,d,c,by linarith,by linarith,k,eq⟩
    intro η hη
    obtain ⟨u,hu,v,hv,pos,neg⟩ := walls η hη
    refine ⟨u,hu,v,hv,?_,?_⟩
    · intro b d c a z
      exact pos b d c (by linarith only [er,a]) (by linarith only [er,z])
    · intro a b d l z
      exact neg a b d (by linarith only [er,l]) (by linarith only [er,z])
  refine ⟨e/2,half_pos he,by linarith,?_,barrier D hn he e' s recs⟩
  intro a b d c l z
  exact s a b d c (by linarith) (by linarith)

end SquarePeg.TipBarrier
end
