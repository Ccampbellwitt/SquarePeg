import SquarePeg.SectorLimit
import SquarePeg.RecordTip

/-!
# A connected family with the shift equation

Each continuous separator contains a shifted match. We apply this to
the request for a variable side length, then localize on the compact
set of matches. One connected component spans both length faces.
-/

noncomputable section
namespace SquarePeg.ShiftCrossing
open Set Real Exchange ChartBundle InvariantFour TurnLabels SectorTip
  LongSweep ProjectedAngles NestedSweep SweepWalls ForceComponent LocalizedSweep
open scoped unitInterval

variable {γ : ℝ → ℂ} {t r m M a b d c : ℝ} {w : ℂ} {q : Four}

theorem span (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (g : Graphs γ t r w) (hr : r < 1/4) (hm : m ∈ Ioo (0:ℝ) M)
    (f : Forces (band D t r m M) (Demand D m M)) :
    ∃ S ⊆ band D t r m M, IsCompact S ∧ IsConnected S ∧
      (∀ q ∈ S, shift w q = fall w q ∧ drop w q < west w q) ∧
      (∃ q ∈ S, PhysicalLevel.side q = m) ∧ (∃ q ∈ S, PhysicalLevel.side q = M) := by
  let K := band D t r m M
  have ck : IsCompact K := PatchCompact.compact D hr hm.1
  let L := {q ∈ K | shift w q = fall w q}
  have cf : Continuous (fall w) := by unfold fall side; fun_prop
  have cs : Continuous (shift w) := by unfold shift side rot; fun_prop
  have cl : IsCompact L := ck.inter_right (isClosed_eq cs cf)
  have fl : Forces L (fun q _ u => PhysicalLevel.side q = level m M u) := by
    intro _ h _ ch
    let test := fun q => PhysicalLevel.side q - level m M (h q)
    have ct : Continuous test := by unfold test PhysicalLevel.side level; fun_prop
    have lo : ∀ q ∈ K, PhysicalLevel.side q = m → test q ≤ 0 := by
      intro q _ e
      apply sub_nonpos.mpr
      rw [e]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hm.2.le) (h q).2.1)
    have hi : ∀ q ∈ K, PhysicalLevel.side q = M → 0 ≤ test q := by
      intro q _ e
      apply sub_nonneg.mpr
      rw [e]
      unfold level
      linarith only [mul_le_of_le_one_right (sub_nonneg.mpr hm.2.le) (h q).2.2]
    obtain ⟨T,tk,ct',kt,zero,shape⟩ := DemandLevels.cut D ck
      (fun _ ht => ht.2.1) f ct.continuousOn lo hi
    have sw : Sweep D t r T := ⟨ct',kt,fun _ ht => ⟨(tk ht).1,(tk ht).2.1⟩,shape⟩
    obtain ⟨z,hz,eq,_⟩ := shifted D hn g sw
    exact ⟨z,⟨tk hz,eq⟩,sub_eq_zero.mp (zero z hz)⟩
  obtain ⟨S,sl,cs',ks,fs⟩ := component cl
    (fun _ _ _ cg => DemandLevels.size_closed (m := m) (M := M) cl cg) fl
  obtain ⟨p,hp,ep⟩ := fs (fun _ => 0) (fun _ => 0) continuous_const continuous_const
  obtain ⟨z,hz,ez⟩ := fs (fun _ => 0) (fun _ => 1) continuous_const continuous_const
  refine ⟨S,fun _ hq => (sl hq).1,cs',ks,?_,⟨p,hp,by simpa [level] using ep⟩,
    z,hz,by simpa [level] using ez⟩
  intro x hx
  obtain ⟨⟨loc,ok,_⟩,eq⟩ := sl hx
  obtain ⟨_,_,_,_,h⟩ := placed g loc ok.2.1
  exact ⟨eq,shifted_lt D hn ok (h.positive g).1 eq⟩

/-- Inside a small patch the entire shifted family avoids B or D
hitting the tip. -/
def Cone (γ : ℝ → ℂ) (t r : ℝ) (w : ℂ) : Prop :=
  (∀ s ∈ Ico (t-r) t, Y γ t w s < X γ t w s) ∧
  (∀ s ∈ Ioc t (t+r), -Y γ t w s < X γ t w s)

theorem cone (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Site D t) (g : Graphs γ t r w) (hr : r < 1/4) :
    ∃ s > (0:ℝ), s ≤ r ∧ Cone γ t s w := by
  obtain ⟨η,hη,lim,left,right⟩ := prescriptions D hn st g hr
  have e := half_lt_self hη
  refine ⟨η/2,half_pos hη,e.le.trans lim,?_,?_⟩
  · intro u hu
    obtain ⟨v,h⟩ := left u ⟨by linarith [hu.1],hu.2⟩
    exact (h.cone g).1
  · intro v hv
    obtain ⟨u,h⟩ := right v ⟨hv.1,by linarith [hv.2]⟩
    exact (h.cone g).2

theorem inner (g : Graphs γ t r w) (hc : Cone γ t r w)
    (p : Placed γ t r w q a b d c) (eq : shift w q = fall w q) :
    b ≠ t ∧ d ≠ t := by
  constructor
  · intro e
    subst b
    have hd : d ∈ Ioc t (t+r) := ⟨p.bd,p.dc.le.trans p.last.2⟩
    have f := p.fall₂
    have s := p.shift₂
    rw [show X γ t w t = 0 by simp [X]] at s
    linarith only [eq,f,s,hc.2 d hd,g.below c p.last]
  · intro e
    subst d
    have hb : b ∈ Ico (t-r) t := ⟨p.first.1.trans p.ab.le,p.bd⟩
    have f := p.fall₁
    have s := p.shift₂
    rw [show X γ t w t = 0 by simp [X]] at s
    linarith only [eq,f,s,hc.1 b hb,g.above a p.first]

def Locus (D : ChartData γ) (t r : ℝ) (w : ℂ) (S : Set Four) : Prop :=
  IsCompact S ∧ IsConnected S ∧ ∃ m M, S ⊆ band D t r m M ∧
    ∀ p ∈ S, shift w p = fall w p ∧ drop w p < west w p

def Spans (D : ChartData γ) (t η δ : ℝ) (S : Set Four) : Prop :=
  (∃ p ∈ S, incoming D t p < δ ∧ outgoing D t p < δ) ∧
  (∃ p ∈ S, η ≤ incoming D t p ∧ η ≤ outgoing D t p)

theorem spanning (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Site D t) (g : Graphs γ t r w) (hr : r < 1/4) :
    ∃ η > (0:ℝ), η ≤ r ∧ ∀ δ > (0:ℝ), ∃ S : Set Four,
      Locus D t r w S ∧ Spans D t η δ S := by
  obtain ⟨M,hM,all⟩ := st r g.pos
  obtain ⟨η,hη,large⟩ := big D g.across hr hM
  refine ⟨min η r,lt_min hη g.pos,min_le_right _ _,?_⟩
  intro δ hδ
  obtain ⟨ε,hε,tiny⟩ := small D g.across hr hδ
  obtain ⟨m,hm,f⟩ := exists_between (lt_min hM hε)
  have mM : m ∈ Ioo (0:ℝ) M := ⟨hm,(lt_min_iff.mp f).1⟩
  obtain ⟨S,sk,cs,ks,h,⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := span D hn g hr mM
    (force_band (all m mM) mM.2.le)
  have top := large q ⟨(sk hq).1,(sk hq).2.1,eq.ge,eq.le⟩
  exact ⟨S,⟨cs,ks,m,M,sk,h⟩,⟨p,hp,tiny _ _ p (sk hp) (ep.trans_lt (lt_min_iff.mp f).2)⟩,
    q,hq,(min_le_left _ _).trans top.1,(min_le_left _ _).trans top.2⟩

variable {S : Set Four} {η δ : ℝ} {D : ChartData γ}

theorem hit_left (g : Graphs γ t r w) (hr : r < 1/4) (h : Locus D t r w S)
    (s : Spans D t η δ S) (ha : t-a ∈ Icc δ η) :
    ∃ p ∈ S, ∃ b d c, Placed γ t r w p a b d c := by
  obtain ⟨_,ks,m,M,sk,_⟩ := h
  obtain ⟨⟨p,hp,l,_⟩,q,hq,k,_⟩ := s
  obtain ⟨z,hz,eq⟩ := ks.isPreconnected.intermediate_value hp hq
    ((continuous_in g.across).mono sk)
    (show t-a ∈ Icc (incoming D t p) (incoming D t q) from
      ⟨l.le.trans ha.1,ha.2.trans k⟩)
  obtain ⟨a',b,d,c,pp⟩ := placed g (sk hz).1 (sk hz).2.1.2.1
  have e : γ a' = z.1.1 := (congrArg (fun p : Four => p.1.1) pp.eq).symm
  have ca : c < a'+1 := by linarith only [pp.first.1,pp.last.2,hr]
  have gap' := D.gap_eq pp.first.2 (pp.last.1.trans ca)
  rw [e] at gap'
  have id' : a' = a := by
    unfold incoming LocalWall.gap at eq
    linarith only [eq,gap']
  subst a'
  exact ⟨z,hz,b,d,c,pp⟩

theorem hit_right (g : Graphs γ t r w) (hr : r < 1/4) (h : Locus D t r w S)
    (s : Spans D t η δ S) (hc : c-t ∈ Icc δ η) :
    ∃ p ∈ S, ∃ a b d, Placed γ t r w p a b d c := by
  obtain ⟨_,ks,m,M,sk,_⟩ := h
  obtain ⟨⟨p,hp,_,l⟩,q,hq,_,k⟩ := s
  obtain ⟨z,hz,eq⟩ := ks.isPreconnected.intermediate_value hp hq
    ((continuous_out g.across).mono sk)
    (show c-t ∈ Icc (outgoing D t p) (outgoing D t q) from
      ⟨l.le.trans hc.1,hc.2.trans k⟩)
  obtain ⟨a,b,d,c',pp⟩ := placed g (sk hz).1 (sk hz).2.1.2.1
  have e : γ c' = z.2.2 := (congrArg (fun p : Four => p.2.2) pp.eq).symm
  have ct : c' < t+1 := by linarith only [pp.last.2,hr]
  have gap' := D.gap_eq pp.last.1 ct
  rw [e] at gap'
  have id' : c' = c := by
    unfold outgoing LocalWall.gap at eq
    linarith only [eq,gap']
  subst c'
  exact ⟨z,hz,a,b,d,pp⟩

theorem Locus.data (h : Locus D t r w S) (hq : q ∈ S) :
    shift w q = fall w q ∧ drop w q < west w q := by
  obtain ⟨_,_,_,_,_,e⟩ := h
  exact e q hq

theorem Locus.places (h : Locus D t r w S) (g : Graphs γ t r w) (hq : q ∈ S) :
    ∃ a b d c, Placed γ t r w q a b d c := by
  obtain ⟨_,_,_,_,e,_⟩ := h
  exact placed g (e hq).1 (e hq).2.1.2.1

private theorem positive (h : IsConnected S) {f : Four → ℝ} (cf : Continuous f)
    (ne : ∀ p ∈ S, f p ≠ 0) {p : Four} (hp : p ∈ S) (pos : 0 < f p)
    {z : Four} (hz : z ∈ S) : 0 < f z := by
  by_contra! neg
  obtain ⟨x,hx,e⟩ := h.isPreconnected.intermediate_value hz hp cf.continuousOn
    (show (0:ℝ) ∈ Icc (f z) (f p) from ⟨neg,pos.le⟩)
  exact ne x hx e

private theorem nonzero (g : Graphs γ t r w) {s : ℝ} (ha : t-r ≤ s) (hb : s ≤ t+r)
    (ht : s ≠ t) : Y γ t w s ≠ 0 := by
  rcases lt_or_gt_of_ne ht with l|k
  · exact (g.above s ⟨ha,l⟩).ne'
  · exact (g.below s ⟨k,hb⟩).ne

def Paired (γ : ℝ → ℂ) (t r : ℝ) (w : ℂ) (S : Set Four) : Prop :=
  ∀ p ∈ S, ∀ a b d c, Placed γ t r w p a b d c → b < t ∧ t < d

theorem paired_of_signs (g : Graphs γ t r w) (hc : Cone γ t r w) (h : Locus D t r w S)
    {p z : Four} (hp : p ∈ S) (hz : z ∈ S) (lo : shift w p < 0) (hi : 0 < shift w z) :
    Paired γ t r w S := by
  let f := fun q : Four => (w * q.1.2).im - (w * γ t).im
  let k := fun q : Four => -((w * q.2.1).im - (w * γ t).im)
  have ne : ∀ q ∈ S, f q ≠ 0 ∧ k q ≠ 0 := by
    intro s hs
    obtain ⟨a,b,d,c,x⟩ := h.places g hs
    obtain ⟨fn,kn⟩ := inner g hc x (h.data hs).1
    rw [x.eq]
    exact ⟨nonzero g (x.first.1.trans x.ab.le) ((x.bd.trans x.dc).le.trans x.last.2) fn,
      neg_ne_zero.mpr (nonzero g (x.first.1.trans (x.ab.trans x.bd).le)
        (x.dc.le.trans x.last.2) kn)⟩
  have fp : 0 < f p := by
    obtain ⟨a,b,d,c,x⟩ := h.places g hp
    rw [x.eq]
    apply g.above b
    refine ⟨x.first.1.trans x.ab.le,?_⟩
    by_contra! bad
    have cmp := g.right ⟨bad,(x.bd.trans x.dc).le.trans x.last.2⟩
      ⟨bad.trans x.bd.le,x.dc.le.trans x.last.2⟩ x.bd
    linarith only [cmp,x.shift₂,lo]
  have kz : 0 < k z := by
    obtain ⟨a,b,d,c,x⟩ := h.places g hz
    rw [x.eq]
    apply neg_pos.mpr
    apply g.below d
    refine ⟨?_,x.dc.le.trans x.last.2⟩
    by_contra! bad
    have cmp := g.left ⟨x.first.1.trans x.ab.le,x.bd.le.trans bad⟩
      ⟨x.first.1.trans (x.ab.trans x.bd).le,bad⟩ x.bd
    linarith only [cmp,x.shift₂,hi]
  intro s hs a b d c x
  have e := inner g hc x (h.data hs).1
  constructor
  · refine lt_of_not_ge (fun bad => ?_)
    have pos := positive h.2.1 (f := f) (by unfold f; fun_prop)
      (fun _ hs => (ne _ hs).1) hp fp hs
    rw [x.eq] at pos
    exact (g.below b ⟨bad.lt_of_ne e.1.symm,(x.bd.trans x.dc).le.trans x.last.2⟩).not_le
      pos.le
  · refine lt_of_not_ge (fun bad => ?_)
    have pos := positive h.2.1 (f := k) (by unfold k; fun_prop)
      (fun _ hs => (ne _ hs).2) hz kz hs
    rw [x.eq] at pos
    exact (g.above d ⟨x.first.1.trans (x.ab.trans x.bd).le,bad.lt_of_ne e.2⟩).not_le
      (neg_pos.mp pos).le

/-- Include two record prescriptions in one connected family. The two
signs of the shift force open-arm assignments for the whole family. -/
theorem paired (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Site D t) (g : Graphs γ t r w) (hr : r < 1/4) (hc : Cone γ t r w) :
    ∃ η > (0:ℝ), η ≤ r ∧ ∀ δ > (0:ℝ), ∃ S : Set Four,
      Locus D t r w S ∧ Spans D t η δ S ∧ Paired γ t r w S := by
  obtain ⟨η,hη,le,span'⟩ := spanning D hn st g hr
  have cy : Continuous (Y γ t w) := by
    have hg := D.cont
    unfold Y
    fun_prop
  have yt : Y γ t w t = 0 := by simp [Y]
  obtain ⟨u,hu,v,hv,l,k⟩ := RecordTip.records_for_height cy g.pos
    (t := t) (fun s hs => yt.trans_lt (g.above s ⟨hs.1.le,hs.2⟩))
    (fun s hs => (g.below s ⟨hs.1,hs.2.le⟩).trans_eq yt.symm) hη
  refine ⟨η,hη,le,?_⟩
  intro δ hδ
  let ε := min δ (min (t-u) (v-t))
  have e : 0 < ε := lt_min hδ (lt_min (sub_pos.mpr hu.2) (sub_pos.mpr hv.1))
  obtain ⟨S,loc,sp⟩ := span' ε e
  obtain ⟨p,hp,a,b,d,x⟩ := hit_right g hr loc sp (c := v)
    ⟨(min_le_right _ _).trans (min_le_right _ _),by linarith only [hv.2]⟩
  obtain ⟨z,hz,b',d',c,y⟩ := hit_left g hr loc sp (a := u)
    ⟨(min_le_right _ _).trans (min_le_left _ _),by linarith only [hu.1]⟩
  refine ⟨S,loc,⟨?_,sp.2⟩,paired_of_signs g hc loc hp hz ?_ ?_⟩
  · obtain ⟨s,hs,i,j⟩ := sp.1
    exact ⟨s,hs,i.trans_le (min_le_left _ _),j.trans_le (min_le_left _ _)⟩
  · rw [(loc.data hp).1,x.fall₂]
    exact sub_neg.mpr (k d ⟨x.first.1.trans_lt (x.ab.trans x.bd),x.dc⟩)
  · rw [(loc.data hz).1,y.fall₁]
    exact sub_pos.mpr (l b' ⟨y.ab,(y.bd.trans y.dc).trans_le y.last.2⟩)

end SquarePeg.ShiftCrossing
end
