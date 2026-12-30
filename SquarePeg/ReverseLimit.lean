import SquarePeg.UpperCarrier

/-! The extremal comparison of the two side projections of the
reverse class. The input families need not be closed. -/
noncomputable section
namespace SquarePeg.UpperCarrier
open Set StripEnds ReturnSides

variable {L D : Set Pt} {x g l d t : ℝ}

/-- Heights at a fixed abscissa. -/
def gaps (X : Set Pt) (x : ℝ) := {r : ℝ | (x,r) ∈ X}

private theorem nonneg {K : Set Pt} {a b : Pt} (p : Link K a b) :
    ∀ y ∈ K, 0 ≤ y.2 := fun y h => (p.band y h).1

/-- From a point of L use the maximum of its own compact connection.
The point of D to the right of the maximum admits a free vertical
attachment, even if the whole L family is unbounded. -/
theorem to_right_side (left : Attached L (l,0)) (right : Attached D (d,0))
    (sep : Disjoint L D) (farther : ∀ p ∈ L, ∃ q ∈ D, p.1 < q.1)
    (ld : l < d) (dx : d < x) (hit : g ∈ gaps L x) :
    ∃ s ∈ gaps D x, s < g := by
  obtain ⟨K,k,p⟩ := left.paths (x,g) hit
  obtain ⟨m,hm,maxi⟩ := p.compact.exists_isMaxOn ⟨_,p.stop⟩ continuous_fst.continuousOn
  obtain ⟨⟨u,v⟩,hu,lt⟩ := farther _ (k hm)
  have xu : x < u := lt_of_le_of_lt (maxi p.stop) lt
  obtain ⟨J,j,q⟩ := right.paths _ hu
  let f := fun y : ℝ => (u,y)
  have cf : Continuous f := continuous_const.prodMk continuous_id
  have nv : 0 ≤ v := (q.band _ q.stop).1
  let B := J ∪ f '' Icc 0 v
  have cb : IsCompact B := q.compact.union (isCompact_Icc.image cf)
  have nb : IsConnected B :=
    q.connected.union ⟨_,q.stop,⟨v,right_mem_Icc.mpr nv,rfl⟩⟩
      ((isConnected_Icc nv).image f cf.continuousOn)
  have hb : ∀ y ∈ B, 0 ≤ y.2 := by
    rintro y (j'|⟨a,ha,rfl⟩)
    · exact nonneg q y j'
    · exact ha.1
  have miss : Disjoint K B := by
    apply disjoint_left.mpr
    rintro y kh (jh|⟨a,ha,rfl⟩)
    · exact disjoint_left.mp sep (k kh) (j jh)
    · exact (lt_irrefl u) (lt_of_le_of_lt (maxi kh) lt)
  have fromD : ∀ r : ℝ, (x,r) ∈ B → (x,r) ∈ D := by
    rintro r (jh|⟨a,ha,eq⟩)
    · exact j jh
    · exact (xu.ne (Prod.mk.inj eq).1.symm).elim
  have off : (x,0) ∉ B := fun h =>
    right.off (Or.inl rfl) (by simp [dx.ne']) (fromD 0 h)
  obtain ⟨s,hs,inside⟩ := smaller_gap p.compact p.connected cb nb (nonneg p) hb
    p.start p.stop (Or.inl q.start) (Or.inr ⟨0,left_mem_Icc.mpr nv,rfl⟩)
    (Or.inl ⟨ld,dx,xu⟩) miss off
  exact ⟨s,fromD _ inside,hs.2⟩

/-- From D, close toward the limiting lower visit of L.
Both comparisons keep exactly the same abscissa x. -/
theorem to_left_side (left : Attached L (l,0)) (right : Attached D (d,0))
    (sep : Disjoint L D) (limit : (t,0) ∈ closure L) (ld : l < d)
    (dt : d < t) (tx : t < x) (hit : g ∈ gaps D x) :
    ∃ s ∈ gaps L x, s < g := by
  obtain ⟨K,k,p⟩ := right.paths (x,g) hit
  by_contra empty
  let f := fun y : ℝ => (x,y)
  have cf : Continuous f := continuous_const.prodMk continuous_id
  have ng : 0 ≤ g := nonneg p _ p.stop
  let S := K ∪ f '' Icc 0 g
  have cs : IsCompact S := p.compact.union (isCompact_Icc.image cf)
  have ns : IsConnected S :=
    p.connected.union ⟨_,p.stop,⟨g,right_mem_Icc.mpr ng,rfl⟩⟩
      ((isConnected_Icc ng).image f cf.continuousOn)
  have hs : ∀ y ∈ S, 0 ≤ y.2 := by
    rintro y (k'|⟨a,ha,rfl⟩)
    · exact nonneg p y k'
    · exact ha.1
  have miss : Disjoint L S := by
    apply disjoint_left.mpr
    rintro y lh (kh|⟨a,ha,rfl⟩)
    · exact disjoint_left.mp sep lh (k kh)
    rcases ha.2.eq_or_lt with eq|e
    · subst a
      exact disjoint_left.mp sep lh hit
    exact empty ⟨a,lh,e⟩
  have off : (t,0) ∉ closure S := by
    rw [cs.isClosed.closure_eq]
    rintro (kh|⟨_,_,eq⟩)
    · exact right.off (Or.inl rfl) (by simp [dt.ne']) (k kh)
    exact tx.ne (Prod.mk.inj eq).1.symm
  obtain ⟨J,q,away⟩ := link_near (left.low limit) S off miss
  obtain ⟨_,h1,h2⟩ := alternating q.compact q.connected cs ns (nonneg q) hs
    q.start q.stop (Or.inl p.start) (Or.inr ⟨0,left_mem_Icc.mpr ng,rfl⟩) ld dt tx
  exact disjoint_left.mp away h1 h2

private theorem gap_bounds (h : Attached L (l,0)) (lx : l < x) :
    gaps L x ⊆ Ioo 0 1 := by
  intro g hg
  obtain ⟨_,_,p⟩ := h.paths (x,g) hg
  have m : 0 ≤ g ∧ g ≤ 1 := p.band _ p.stop
  exact ⟨lt_of_le_of_ne m.1 (fun he =>
    h.off (Or.inl he.symm) (by simp [lx.ne']) hg),
    lt_of_le_of_ne m.2 (fun he =>
    h.off (Or.inr he) (by simp [lx.ne']) hg)⟩

private theorem closure_at {L : Set Pt} (mu : g ∈ closure (gaps L x)) :
    (x,g) ∈ closure L := by
  let f : ℝ → Pt := fun y => (x,y)
  have cf : Continuous f := continuous_const.prodMk continuous_id
  exact closure_minimal (show gaps L x ⊆ f ⁻¹' closure L from
    fun _ hy => subset_closure hy) (isClosed_closure.preimage cf) mu

/-- Geometric inputs at the reverse family. Clearance is needed only
at one observer in each interval to the right of t. The two closures
need be disjoint only at genuine positive gaps. -/
structure ReverseSides (t : ℝ) where
  L : Set Pt
  D : Set Pt
  l : ℝ
  d : ℝ
  ld : l < d
  dt : d < t
  left : Attached L (l,0)
  right : Attached D (d,0)
  miss : Disjoint L D
  farther : ∀ p ∈ L, ∃ q ∈ D, p.1 < q.1
  safe : ∀ v > t, ∃ x ∈ Ioo t v, 0 ∉ closure (gaps L x)
  separate : ∀ x > t, ∀ g ∈ Ioo (0:ℝ) 1, (x,g) ∈ closure L → (x,g) ∉ closure D

theorem reverse_bound (A : ReverseSides t) (limit : (t,0) ∈ closure A.L) :
    ∀ p ∈ A.D, p.1 < t := by
  have le : ∀ p ∈ A.D, p.1 ≤ t := by
    intro p hp
    by_contra! large
    obtain ⟨u,⟨tu,up⟩,safe⟩ := A.safe _ large
    obtain ⟨K,k,conn⟩ := A.right.paths p hp
    have du := A.dt.trans tu
    obtain ⟨⟨w,r⟩,m,eq⟩ := conn.connected.isPreconnected.intermediate_value
      conn.start conn.stop continuous_fst.continuousOn
      (show u ∈ Icc (A.d, (0:ℝ)).1 p.1 from ⟨du.le,up.le⟩)
    change w = u at eq
    subst w
    obtain ⟨v,vb,vl,vd⟩ :=
      common_gap (Or.inr ⟨r,k m⟩) (gap_bounds A.left (A.ld.trans du)) (gap_bounds A.right du)
        (fun _ h => to_right_side A.left A.right A.miss A.farther A.ld du h)
        (fun _ h => to_left_side A.left A.right A.miss limit A.ld A.dt tu h) (Or.inl safe)
    exact A.separate u tu v vb (closure_at vl) (closure_at vd)
  have earlier : ∀ p ∈ A.L, p.1 < t := by
    intro p hp
    obtain ⟨q,hq,h⟩ := A.farther p hp
    exact h.trans_le (le q hq)
  exact strict_barrier A.ld A.dt A.right (A.left.low limit) A.miss.symm earlier

open scoped ComplexConjugate

private theorem toward {z w : ℂ} (nz : z ≠ 0) (h : ‖z-w‖ ≤ ‖w‖) :
    0 < (z * conj w).re := by
  have cmp := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub] at cmp
  linarith [Complex.normSq_pos.mpr nz]

/-- A lift in radians along the actual B-to-C arc. -/
def HighTurn (γ : ℝ → ℂ) (a b c : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc b c) ∧ θ b - θ c ≥ Real.pi ∧
    ∀ x ∈ Icc b c, γ x - γ a = (‖γ x - γ a‖ : ℂ) *
      Complex.exp (θ x * Complex.I)

/-- A first incoming disk cannot contain the full lifted high turn. -/
theorem disk_turn {γ : ℝ → ℂ} {a b c : ℝ} (ab : a < b) (bc : b < c) (ct : c < t)
    (inj : InjOn γ (Icc a t)) (h : HighTurn γ a b c)
    (inside : ∀ y ∈ Icc a t, ‖γ y - γ t‖ ≤ ‖γ a - γ t‖) : False := by
  obtain ⟨θ,cont,wide,ang⟩ := h
  have pc := right_mem_Icc.mpr bc.le
  obtain ⟨u,hu,eq⟩ := isPreconnected_Icc.intermediate_value pc
    (left_mem_Icc.mpr bc.le) cont (show θ c + Real.pi ∈ Icc (θ c) (θ b) by
      constructor <;> linarith [Real.pi_pos])
  let w := γ t - γ a
  have pos (x : ℝ) (hx : x ∈ Icc b c) :
      0 < (Complex.exp (θ x * Complex.I) * conj w).re := by
    have dx := ab.trans_le hx.1
    have xt : x ∈ Icc a t := ⟨dx.le,hx.2.trans ct.le⟩
    have ne : γ x - γ a ≠ 0 := sub_ne_zero.mpr fun e =>
      dx.ne' (inj xt (left_mem_Icc.mpr (dx.le.trans xt.2)) e)
    have s : ‖γ x - γ a - w‖ ≤ ‖w‖ := by
      unfold w
      rw [sub_sub_sub_cancel_right, norm_sub_rev (γ t)]
      exact inside x xt
    have dir := toward ne s
    rw [ang x hx,mul_assoc,Complex.re_ofReal_mul] at dir
    exact pos_of_mul_pos_right dir (norm_nonneg _)
  have p := pos _ hu
  rw [eq, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.exp_pi_mul_I, mul_neg_one,neg_mul,Complex.neg_re] at p
  linarith [pos _ pc]

/-- A connected set of first marks extending up to t cannot
carry high turns on strictly later arcs all ending before t. -/
theorem incoming_impossible {γ : ℝ → ℂ} (cg : Continuous γ)
    (inj : InjOn γ (Ioo 0 1)) (ht : t < 1)
    {S : Set ℝ} (conn : IsConnected S) (near : t ∈ closure S)
    (turn : ∀ a ∈ S, 0 < a ∧ ∃ b c, a < b ∧ b < c ∧ c < t ∧ HighTurn γ a b c) :
    False := by
  obtain ⟨u,hu⟩ := conn.nonempty
  obtain ⟨pu,b,c,ab,bc,ct,_⟩ := turn _ hu
  have ut := ab.trans (bc.trans ct)
  let f := fun x => ‖γ x - γ t‖
  have cf : Continuous f := by unfold f; fun_prop
  have mem := left_mem_Icc.mpr ut.le
  obtain ⟨x,hx,maxi⟩ := isCompact_Icc.exists_isMaxOn ⟨_,mem⟩ cf.continuousOn
  have xt : x < t := by
    apply lt_of_le_of_ne hx.2
    rintro rfl
    have pos : 0 < f u := norm_pos_iff.mpr (sub_ne_zero.mpr (fun eq =>
      ut.ne (inj ⟨pu,ut.trans ht⟩ ⟨pu.trans ut,ht⟩ eq)))
    have z := pos.trans_le (maxi mem)
    simp [f] at z
  have ex : ∃ y ∈ S, x < y := by
    by_contra! e
    exact (not_le.mpr xt) (show t ≤ x from
      closure_minimal (show S ⊆ Iic x from fun y hy => e y hy) isClosed_Iic near)
  obtain ⟨y,hy,xy⟩ := ex
  have xs : x ∈ S := conn.isPreconnected.ordConnected.out hu hy ⟨hx.1,xy.le⟩
  obtain ⟨px,v,w,xv,vw,wt,wide⟩ := turn x xs
  have sub : Icc x t ⊆ Ioo (0 : ℝ) 1 := fun _ h => ⟨px.trans_le h.1,h.2.trans_lt ht⟩
  exact disk_turn xv vw wt (inj.mono sub) wide
    (fun y h => maxi (show y ∈ Icc u t from ⟨hx.1.trans h.1,h.2⟩))

/-- The diagonal attachment for the probe can differ from the one
used against the carrier. The transfer field tracks a shrinking
reverse visit across all three reverse projections. -/
structure LowerComparison (γ : ℝ → ℂ) (t : ℝ) where
  last : LastEnd t
  sides : ReverseSides t
  R : Set Pt
  E : Set Pt
  r : ℝ
  e : ℝ
  re : r < e
  et : e < t
  probe : Attached E (e,0)
  reverse : Attached R (r,0)
  miss : Disjoint E R
  transfer : (t,0) ∈ closure last.R → (t,0) ∈ closure sides.L ∧ (t,0) ∈ closure R
  sameLast : ∀ p ∈ R, p.1 < t ∨ ∃ q ∈ sides.D, p.1 = q.1
  A : Set ℝ
  connected : IsConnected A
  approach : t ∈ closure A
  turn : ∀ a ∈ A, 0 < a ∧ ∃ b c, a < b ∧ b < c ∧ (c,c-b) ∈ E ∧ HighTurn γ a b c

theorem lower_impossible {γ : ℝ → ℂ} (cg : Continuous γ)
    (inj : InjOn γ (Ioo 0 1)) (ht : t < 1) (A : LowerComparison γ t) : False := by
  obtain ⟨ml,mr⟩ := A.transfer (match_last A.last)
  have rb := reverse_bound A.sides ml
  have before : ∀ p ∈ A.R, p.1 < t := by
    intro p hp
    rcases A.sameLast p hp with lt|⟨q,hq,eq⟩
    · exact lt
    exact eq.trans_lt (rb q hq)
  have eb := strict_barrier A.re A.et A.probe (A.reverse.low mr) A.miss before
  apply incoming_impossible cg inj ht A.connected A.approach
  intro a ha
  obtain ⟨pos,b,c,ab,bc,mem,h⟩ := A.turn a ha
  exact ⟨pos,b,c,ab,bc,eb _ mem,h⟩

/-- Inputs still to be constructed from the Jordan curve. The last
two fields are the outcomes of the two remote comparison paths,
before any crossing or first-radius contradiction is applied. -/
structure ComparisonData (γ : ℝ → ℂ) (f : Diagonals) : Prop where
  carrierEnd : ∀ z, (z,1) ∈ closure f.D → z < 1 ∧ (z < f.i ∨ f.e < z)
  probeEnd : (∃ w : ℝ, (w+1,1) ∈ closure f.E) ∨
    ∃ t ∈ Ioo (0:ℝ) 1, (t,0) ∈ closure f.E ∧ t ≠ f.e
  lowWindow : ∀ t, (t,0) ∈ closure f.E → t ≠ f.e → t < 1 ∧ (t < f.i ∨ f.e < t)
  upperPath : ∀ z, (z,1) ∈ closure f.D →
    ∀ w ≤ f.e, (w+1,1) ∈ closure f.E → Nonempty (FirstApex w)
  lowerPath : ∀ z, (z,1) ∈ closure f.D → (∀ y, (y,1) ∉ closure f.E) →
    ∀ t > f.e, (t,0) ∈ closure f.E → (∀ y > t, (y,0) ∉ closure f.E) →
      Nonempty (LowerComparison γ t)

/-- No upper accumulation of the original carrier given the strip
data. The chart is injective only on the open supporting cut. -/
theorem no_upper {γ : ℝ → ℂ} (cg : Continuous γ) (inj : InjOn γ (Ioo 0 1))
    {f : Diagonals} (data : ComparisonData γ f) (z : ℝ) : (z,1) ∉ closure f.D := by
  intro hz
  obtain ⟨z1,window⟩ := data.carrierEnd z hz
  have ez := right_of_start f hz z1 window
  have high : ∀ y, (y,1) ∉ closure f.E := by
    intro y hy
    let w := y-1
    have hw : (w+1,1) ∈ closure f.E := by simpa [w] using hy
    rcases lt_or_ge f.e w with ew|we
    · exact upper_right_forbidden f hz ez hw ew
    obtain ⟨A⟩ := data.upperPath z hz w we hw
    exact first_apex A
  obtain highProbe|⟨u,hu,low,ne⟩ := data.probeEnd
  · obtain ⟨w,hw⟩ := highProbe
    exact high _ hw
  have eu := (data.lowWindow u low ne).2.resolve_left
    (lower_left_forbidden f hz z1 low)
  let B := Icc (0:ℝ) 1 ∩ {s : ℝ | (s,0) ∈ closure f.E}
  have cb : IsCompact B := isCompact_Icc.inter_right
    (isClosed_closure.preimage (show Continuous (fun s : ℝ => (s,(0:ℝ))) by fun_prop))
  have bu : u ∈ B := ⟨⟨hu.1.le,hu.2.le⟩,low⟩
  obtain ⟨v,hv,maxi⟩ := cb.exists_isMaxOn ⟨_,bu⟩ continuous_id.continuousOn
  have ev := eu.trans_le (show u ≤ v from maxi bu)
  have v1 := (data.lowWindow v hv.2 ev.ne').1
  have last : ∀ y > v, (y,0) ∉ closure f.E := by
    intro y vy hy
    have ey := ev.trans vy
    have y1 := (data.lowWindow y hy ey.ne').1
    exact (not_le.mpr vy) (maxi (show y ∈ B from
      ⟨⟨(f.li.trans (f.ie.trans ey)).le,y1.le⟩,hy⟩))
  obtain ⟨A⟩ := data.lowerPath z hz high v ev hv.2 last
  exact lower_impossible cg inj v1 A

/-- For a fixed choice of the data, compactness gives a positive
clearance. This number need not be uniform over starting seeds. -/
theorem upper_clearance {γ : ℝ → ℂ} (cg : Continuous γ) (inj : InjOn γ (Ioo 0 1))
    {f : Diagonals} (data : ComparisonData γ f) (compact : IsCompact (closure f.D)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ f.D, p.2 ≤ 1 - δ := by
  by_cases h : f.D.Nonempty
  · have sub : closure f.D ⊆ {p : Pt | p.2 ≤ 1} := by
      apply closure_minimal _ (isClosed_le continuous_snd continuous_const)
      intro p hp
      obtain ⟨_,_,l⟩ := f.d.paths p hp
      exact (l.band p l.stop).2
    obtain ⟨⟨x,y⟩,hy,maxi⟩ :=
      compact.exists_isMaxOn (h.mono subset_closure) continuous_snd.continuousOn
    have lt : y < 1 := lt_of_le_of_ne (sub hy)
      (fun e => no_upper cg inj data x (e ▸ hy))
    refine ⟨1-y,sub_pos.mpr lt,fun p hp => ?_⟩
    rw [sub_sub_cancel]
    exact maxi (subset_closure hp)
  exact ⟨1,one_pos,fun p hp => (h ⟨p,hp⟩).elim⟩

end SquarePeg.UpperCarrier
end
