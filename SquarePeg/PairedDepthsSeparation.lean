import SquarePeg.PairedDepthsRecordGaps

/-!
# Scale separation of nonnegative inner placements

We use the inner lift as an explicit input. The angular comparison
forces a record gap on one of three original coordinates, in one of
two orders. In particular no continuous choice of common exits can
pass through all small scales.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
  {f g : ℝ → ℝ} {L : ℝ} {r x : X → ℝ}

theorem CornerLift.south (w : CornerLift (innerVector f g) L)
    {p : ℝ × ℝ} (hp : p ∈ chart L) (eq : w.angle p = southwest) :
    innerLeft f g p.1 p.2 < 0 ∧ innerLeft g f p.2 p.1 < 0 := by
  have h := southwest_sign (w.nonzero _ hp) (eq ▸ w.lift _ hp)
  rw [inner_re,inner_im] at h
  exact h.2

theorem inner_gaps (w : CornerLift (innerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (cr : Continuous r) (cx : Continuous x) (rp : ∀ i, 0 < r i) (xp : ∀ i, 0 < x i)
    (size : ∀ i, r i+x i ≤ L)
    (left : ∀ i, 0 ≤ innerLeft f g (r i) (x i))
    (right : ∀ i, 0 ≤ innerLeft g f (x i) (r i)) :
    OrderedGaps f g r x ∨ OrderedGaps g f x r := by
  have mem (i) : (r i,x i) ∈ chart L :=
    ⟨⟨(rp i).le,by linarith only [size i,xp i]⟩,
      ⟨(xp i).le,by linarith only [size i,rp i]⟩,add_pos (rp i) (xp i)⟩
  have ca : Continuous (fun i => w.angle (r i,x i)) :=
    w.continuous.comp_continuous (cr.prodMk cx) mem
  have nz (i : X) (_ : i ∈ univ) : w.angle (r i,x i) ≠ southwest :=
    fun e => (w.south (mem i) e).1.not_le (left i)
  rcases uniform_order isPreconnected_univ ca (continuous_const (y := southwest)) nz with l|h
  · left
    apply ordered_gaps hf hg cf cg cr cx rp xp size
      (φ := fun p => w.angle p - southwest) (w.continuous.sub continuousOn_const)
      (fun _ h => sub_pos.mpr (w.horizontal _ h)) _ (fun i => sub_neg.mpr (l i (mem_univ _))) left
    exact fun _ hp e => (w.south hp (sub_eq_zero.mp e)).1
  right
  have rev (p : ℝ × ℝ) (hp : p ∈ chart L) : p.swap ∈ chart L :=
    ⟨hp.2.1,hp.1,add_comm p.1 p.2 ▸ hp.2.2⟩
  have cb : ContinuousOn (fun p => southwest - w.angle (Prod.swap p)) (chart L) :=
    continuousOn_const.sub (w.continuous.comp continuous_swap.continuousOn rev)
  apply ordered_gaps hg hf cg cf cx cr xp rp (fun i => by linarith only [size i]) cb
    (fun _ e => sub_pos.mpr (w.vertical _ e)) _ (fun i => sub_neg.mpr (h i (mem_univ _))) right
  exact fun _ hp e => (w.south (rev _ hp) (sub_eq_zero.mp e).symm).2

theorem complement_record (f : ℝ → ℝ) (hf : InCone f) (cf : Continuous f)
    {m : ℝ} (mp : 0 < m) : ∃ u ∈ Ioc 0 m, RecordAt (complementHeight f) u :=
  running_record (g := complementHeight f) (continuous_id.sub cf)
    (show 0-f 0 = 0 by rw [hf.1 0 le_rfl,sub_zero])
    (fun z zp => sub_pos.mpr (hf.2 z zp).2) mp

omit [CompactSpace X] in
theorem Avoids.no_crossing {u : ℝ} (d : Avoids f r) (cr : Continuous r)
    (recF : RecordAt f u) {i j : X} (lo : r i ≤ u) (hi : u ≤ r j) : False := by
  obtain ⟨k,hk⟩ := intermediate_value_univ i j cr (show u ∈ Icc _ _ from ⟨lo,hi⟩)
  exact d k (hk.symm ▸ recF)

/-- Given a common positive lower bound for both inner marks at a
single point, choose four record depths below that bound. The lower
scale is independent of the connected space and of its maps. -/
theorem scale_gap (w : CornerLift (innerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    {m : ℝ} (mp : 0 < m) :
    ∃ δ > (0:ℝ), ∀ {Y : Type} [MetricSpace Y] [CompactSpace Y] [ConnectedSpace Y]
      (r x : Y → ℝ), Continuous r → Continuous x → (∀ i, 0 < r i) → (∀ i, 0 < x i) →
      (∀ i, r i+x i ≤ L) → (∀ i, 0 ≤ innerLeft f g (r i) (x i)) →
      (∀ i, 0 ≤ innerLeft g f (x i) (r i)) → ∀ i j, r i ≤ δ → x i ≤ δ →
      m ≤ r j → m ≤ x j → False := by
  obtain ⟨a,ha,fa⟩ := cone_record hf cf mp
  obtain ⟨b,hb,gb⟩ := cone_record hg cg mp
  obtain ⟨u,hu,fu⟩ := complement_record f hf cf mp
  obtain ⟨v,hv,gv⟩ := complement_record g hg cg mp
  let δ := min (min a b) (min (u/3) (v/3))
  have ap := ha.1
  have bp := hb.1
  have up := hu.1
  have vp := hv.1
  have small : δ ≤ a ∧ δ ≤ b ∧ δ ≤ u/3 ∧ δ ≤ v/3 := by
    unfold δ
    exact ⟨(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro Y _ _ _ r x cr cx rp xp sz l k i j ri xi rj xj
  have cs : Continuous (fun y => outerLeft f g (r y) (x y)) := by unfold outerLeft; fun_prop
  have ct : Continuous (fun y => outerLeft g f (x y) (r y)) := by unfold outerLeft; fun_prop
  have e := hf.2 _ (rp i)
  have h := hg.2 _ (xp i)
  rcases inner_gaps w hf hg cf cg cr cx rp xp sz l k with (p|p|p)|(p|p|p)
  · exact p.no_crossing cs fu (i := i) (j := j)
      (by unfold outerLeft; linarith only [e.2,h.2,ri,xi,small.2.2.1])
      (by unfold outerLeft; linarith only [hu.2,rj,(hf.2 _ (rp j)).1,(hg.2 _ (xp j)).1])
  · exact p.no_crossing cx gv (i := i) (j := j)
      (by linarith only [xi,small.2.2.2,vp]) (hv.2.trans xj)
  · exact p.no_crossing cx gb (xi.trans small.2.1) (hb.2.trans xj)
  · exact p.no_crossing ct gv (i := i) (j := j)
      (by unfold outerLeft; linarith only [e.2,h.2,ri,xi,small.2.2.2])
      (by unfold outerLeft; linarith only [hv.2,xj,(hf.2 _ (rp j)).1,(hg.2 _ (xp j)).1])
  · exact p.no_crossing cr fu (i := i) (j := j)
      (by linarith only [ri,small.2.2.1,up]) (hu.2.trans rj)
  exact p.no_crossing cr fa (ri.trans small.1) (ha.2.trans rj)

theorem inner_floor (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    {T : ℝ} (tp : 0 < T) (tl : T ≤ L) :
    ∃ m > (0:ℝ), ∀ r x, 0 < r → 0 < x → r+x ≤ L →
      0 ≤ innerLeft f g r x → 0 ≤ innerLeft g f x r →
      T ≤ max (outerLeft f g r x) (outerLeft g f x r) → m ≤ r ∧ m ≤ x := by
  let z := fun t => min t (min (complementHeight f t / 2) (complementHeight g t / 2))
  have cz : Continuous z := by unfold z complementHeight; fun_prop
  obtain ⟨y,hy,low⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show T/3 ≤ L by linarith)) cz.continuousOn
  have yp : 0 < y := by linarith [hy.1]
  have pos : 0 < z y := lt_min yp (lt_min
    (div_pos (sub_pos.mpr (hf.2 _ yp).2) (by norm_num))
    (div_pos (sub_pos.mpr (hg.2 _ yp).2) (by norm_num)))
  refine ⟨z y,pos,?_⟩
  intro r x rp xp sz a b large
  have big : T/3 ≤ max r x := by
    unfold outerLeft at large
    rcases le_max_iff.mp large with u|u <;>
      linarith only [u,(hf.2 _ rp).2,(hg.2 _ xp).2,le_max_left r x,le_max_right r x]
  have lo : z y ≤ z (max r x) := low ⟨big,max_le (by linarith) (by linarith)⟩
  have q := (hf.2 (outerLeft f g r x)
    (add_pos rp (add_pos (hf.2 _ rp).1 (hg.2 _ xp).1))).2
  have j := (hg.2 (outerLeft g f x r)
    (add_pos xp (add_pos (hg.2 _ xp).1 (hf.2 _ rp).1))).2
  unfold innerLeft outerLeft at a b
  unfold outerLeft at q j
  rcases le_total r x with e|e
  · rw [max_eq_right e] at lo
    obtain ⟨m,_,d⟩ := (show z y ≤ x ∧ z y ≤ complementHeight f x / 2 ∧
        z y ≤ complementHeight g x / 2 by simpa only [z,le_min_iff] using lo)
    unfold complementHeight at d
    exact ⟨by linarith only [q,a,d],m⟩
  rw [max_eq_left e] at lo
  obtain ⟨m,d,_⟩ := (show z y ≤ r ∧ z y ≤ complementHeight f r / 2 ∧
      z y ≤ complementHeight g r / 2 by simpa only [z,le_min_iff] using lo)
  unfold complementHeight at d
  exact ⟨m,by linarith only [j,b,d]⟩

end SquarePeg.ArcReturn.PairedDepths
end
