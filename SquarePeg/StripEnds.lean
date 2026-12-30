import SquarePeg.ReturnIteration

/-! Closing one of two disjoint families at a time. Each has a fixed
attachment in the closed strip and arbitrarily close visits to its
other end. The ends can be on either edge. -/
noncomputable section
namespace SquarePeg.StripEnds
open Set

abbrev Pt := ℝ × ℝ

def Band (p : Pt) : Prop := p.2 ∈ Icc (0 : ℝ) 1

structure Link (K : Set Pt) (a b : Pt) : Prop where
  compact : IsCompact K
  connected : IsConnected K
  band : ∀ x ∈ K, Band x
  start : a ∈ K
  stop : b ∈ K

/-- The final point may be missing from the actual family. No single
compact subset reaching all the way to it is assumed. -/
def Approaches (X : Set Pt) (a b : Pt) : Prop :=
  Band b ∧ b ∈ closure {u | ∃ K ⊆ X, Link K a u}

variable {X Y : Set Pt} {a b c d : Pt}

theorem approaches_of_mem (endpt : b ∈ closure X)
    (bb : Band b) (chains : ∀ u ∈ X, ∃ K ⊆ X, Link K a u) :
    Approaches X a b :=
  ⟨bb, closure_mono (show X ⊆ {u | ∃ K ⊆ X, Link K a u} from fun u h => chains u h) endpt⟩

theorem Approaches.subset_closure (h : Approaches X a b) : b ∈ closure X := by
  apply closure_mono _ h.2
  rintro x ⟨K,k,l⟩
  exact k l.stop

theorem link_near (h : Approaches X a b) (F : Set Pt)
    (sep : b ∉ closure F) (apart : Disjoint X F) :
    ∃ K, Link K a b ∧ Disjoint K F := by
  obtain ⟨ε, pe, small⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl b sep
  obtain ⟨u,⟨K,k,l⟩,near⟩ := Metric.mem_closure_iff.mp h.2 ε pe
  let f : ℝ → Pt := fun t => b + t • (u - b)
  let S := f '' Icc (0 : ℝ) 1
  have cf : Continuous f := by unfold f; fun_prop
  have us : u ∈ S := ⟨1,right_mem_Icc.mpr zero_le_one,by simp [f]⟩
  have bs : b ∈ S := ⟨0,left_mem_Icc.mpr zero_le_one,by simp [f]⟩
  have all : ∀ p ∈ S, Band p ∧ p ∉ F := by
    rintro _ ⟨t,⟨ht,h1⟩,rfl⟩
    have dist' : dist (f t) b < ε := by
      rw [dist_comm,dist_eq_norm] at near
      simp only [f,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) near
    refine ⟨?_,fun mem => small (Metric.mem_ball.mpr dist') (subset_closure mem)⟩
    have hu := l.band u l.stop
    have hb := h.1
    simp only [f,Band,mem_Icc,Prod.snd_add,Prod.smul_snd,Prod.snd_sub,smul_eq_mul] at hu hb ⊢
    constructor
    · nlinarith [mul_nonneg ht hu.1, mul_nonneg (sub_nonneg.mpr h1) hb.1]
    · nlinarith [mul_nonneg ht (sub_nonneg.mpr hu.2),
        mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hb.2)]
  refine ⟨K ∪ S, ⟨l.compact.union (isCompact_Icc.image cf),
    l.connected.union ⟨u,l.stop,us⟩
      ((isConnected_Icc zero_le_one).image f cf.continuousOn),
    ?_,Or.inl l.start,Or.inr bs⟩, disjoint_left.mpr ?_⟩
  · rintro p (m|m)
    · exact l.band p m
    · exact (all p m).1
  · rintro p (m|m)
    · exact disjoint_left.mp apart (k m)
    · exact (all p m).2

/-- One end must miss the whole opposite closure. At the other
end it suffices to miss the actual first family. -/
theorem close_in_order (left : Approaches X a c) (right : Approaches Y b d)
    (away : Disjoint X Y) (first : c ∉ closure Y) (second : d ∉ X) (diff : c ≠ d) :
    ∃ K L, Link K a c ∧ Link L b d ∧ Disjoint K L := by
  have excluded : c ∉ closure (Y ∪ {d}) := by
    rw [closure_union, isClosed_singleton.closure_eq]
    exact fun e => e.elim first diff
  obtain ⟨K,k,sk⟩ := link_near left _ excluded
    (disjoint_union_right.mpr ⟨away,disjoint_singleton_right.mpr second⟩)
  obtain ⟨km,md⟩ := disjoint_union_right.mp sk
  obtain ⟨L,l,sl⟩ := link_near right K (by
    rw [k.compact.isClosed.closure_eq]
    exact disjoint_singleton_right.mp md) km.symm
  exact ⟨K,L,k,l,sl.symm⟩

/-- Different abscissas go to different level sets of |x| + y.
Bottom order is preserved and top order reversed. -/
def bend (p : Pt) : Pt :=
  let x := Real.exp p.1 * (1 - 2 * p.2)
  (x, Real.exp p.1 - |x|)

theorem bend_injective : Function.Injective bend := by
  intro p q eq
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  simp only [bend] at x y
  rw [x] at y
  have e := sub_left_inj.mp y
  have h : p.1 = q.1 := Real.exp_injective e
  rw [h] at x
  exact Prod.ext h (by linarith [mul_left_cancel₀ (Real.exp_pos _).ne' x])

private theorem bend_nonneg (p : Pt) (hp : Band p) : 0 ≤ (bend p).2 := by
  have m := (Real.exp_pos p.1).le
  change 0 ≤ _ - |Real.exp p.1 * (1 - 2 * p.2)|
  rw [abs_mul, abs_of_nonneg m]
  apply sub_nonneg.mpr
  exact mul_le_of_le_one_right m (abs_le.mpr ⟨by linarith [hp.2],by linarith [hp.1]⟩)

@[simp] theorem bend_zero (x : ℝ) : bend (x,0) = (Real.exp x,0) := by
  simp [bend, abs_of_pos (Real.exp_pos x)]

@[simp] theorem bend_one (x : ℝ) : bend (x,1) = (-Real.exp x,0) := by
  norm_num [bend, abs_of_pos (Real.exp_pos x)]

def EdgeOrder (u v w t : ℝ) : Prop :=
  u < v ∧ v < w ∧ w < t

/-- Cyclic order up to exchanging the two endpoints of either pair
and exchanging the roles of the two connections. -/
def Alternates (u w v t : ℝ) : Prop :=
  EdgeOrder u v w t ∨ EdgeOrder v w t u ∨ EdgeOrder w t u v ∨ EdgeOrder t u v w ∨
  EdgeOrder u t w v ∨ EdgeOrder t w v u ∨ EdgeOrder w v u t ∨ EdgeOrder v u t w

private theorem half_plane {K L : Set Pt} {u w v t : ℝ}
    (kk : IsCompact K) (nk : IsConnected K) (kl : IsCompact L) (nl : IsConnected L)
    (hk : ∀ x ∈ K, 0 ≤ x.2) (hl : ∀ x ∈ L, 0 ≤ x.2)
    (ku : (u,0) ∈ K) (kw : (w,0) ∈ K) (lv : (v,0) ∈ L) (lt : (t,0) ∈ L)
    (ord : Alternates u w v t) : (K ∩ L).Nonempty := by
  have h := @ReturnSides.alternating K L
  have g := @ReturnSides.alternating L K
  rcases ord with e|e|e|e|e|e|e|e
  · exact h kk nk kl nl hk hl ku kw lv lt e.1 e.2.1 e.2.2
  · rw [inter_comm]; exact g kl nl kk nk hl hk lv lt kw ku e.1 e.2.1 e.2.2
  · exact h kk nk kl nl hk hl kw ku lt lv e.1 e.2.1 e.2.2
  · rw [inter_comm]; exact g kl nl kk nk hl hk lt lv ku kw e.1 e.2.1 e.2.2
  · exact h kk nk kl nl hk hl ku kw lt lv e.1 e.2.1 e.2.2
  · rw [inter_comm]; exact g kl nl kk nk hl hk lt lv kw ku e.1 e.2.1 e.2.2
  · exact h kk nk kl nl hk hl kw ku lv lt e.1 e.2.1 e.2.2
  · rw [inter_comm]; exact g kl nl kk nk hl hk lv lt ku kw e.1 e.2.1 e.2.2

/-- The mixed-edge crossing test with just one clearance condition. -/
theorem no_alternation {u w v t : ℝ} (left : Approaches X a c)
    (right : Approaches Y b d) (away : Disjoint X Y)
    (first : c ∉ closure Y) (second : d ∉ X)
    (ha : bend a = (u,0)) (hc : bend c = (w,0))
    (hb : bend b = (v,0)) (hd : bend d = (t,0))
    (ord : Alternates u w v t) : False := by
  have diff : c ≠ d := by
    rintro rfl
    have h : w = t := (Prod.mk.inj (hc.symm.trans hd)).1
    rcases ord with e|e|e|e|e|e|e|e <;> unfold EdgeOrder at e <;> linarith
  obtain ⟨K,L,k,l,sep⟩ := close_in_order left right away first second diff
  have cb : Continuous bend := by unfold bend; fun_prop
  have hK : ∀ x ∈ bend '' K, 0 ≤ x.2 := by
    rintro _ ⟨p,hp,rfl⟩
    exact bend_nonneg p (k.band p hp)
  have hL : ∀ x ∈ bend '' L, 0 ≤ x.2 := by
    rintro _ ⟨p,hp,rfl⟩
    exact bend_nonneg p (l.band p hp)
  obtain ⟨_,⟨p,hp,rfl⟩,⟨q,hq,e⟩⟩ :=
    half_plane (k.compact.image cb) (k.connected.image _ cb.continuousOn)
      (l.compact.image cb) (l.connected.image _ cb.continuousOn) hK hL
      ⟨a,k.start,ha⟩ ⟨c,k.stop,hc⟩ ⟨b,l.start,hb⟩ ⟨d,l.stop,hd⟩ ord
  exact disjoint_left.mp sep hp (bend_injective e ▸ hq)

end SquarePeg.StripEnds
end
