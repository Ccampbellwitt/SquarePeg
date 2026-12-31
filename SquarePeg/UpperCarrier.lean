import SquarePeg.StripEnds

/-! Upper escape of the marked carrier. The inputs describe the actual
projections with their starting attachments, the consequences of the
two signed comparison paths, and the local lower-end tests. -/
noncomputable section
namespace SquarePeg.UpperCarrier
open Set StripEnds

/-- A family of compact connections with a common starting attachment.
No other point on either edge belongs to the actual set. -/
structure Attached (X : Set Pt) (a : Pt) : Prop where
  paths : ∀ u ∈ X, ∃ K ⊆ X, Link K a u
  edge : ∀ p ∈ X, p.2 = 0 ∨ p.2 = 1 → p = a

variable {X Y : Set Pt} {a : Pt} {x y : ℝ}

theorem Attached.low (h : Attached X a) (limit : (x,0) ∈ closure X) :
    Approaches X a (x,0) :=
  approaches_of_mem limit ⟨le_rfl,zero_le_one⟩ h.paths

theorem Attached.high (h : Attached X a) (limit : (x,1) ∈ closure X) :
    Approaches X a (x,1) :=
  approaches_of_mem limit ⟨zero_le_one,le_rfl⟩ h.paths

theorem Attached.off (h : Attached X a) {p : Pt} (edge : p.2 = 0 ∨ p.2 = 1)
    (diff : p ≠ a) : p ∉ X :=
  fun hp => diff (h.edge _ hp edge)

/-- The three diagonal images, all in (second parameter, gap).
The reverse of the carrier diagonal starts at the top. -/
structure Diagonals where
  D : Set Pt
  T : Set Pt
  E : Set Pt
  i : ℝ
  k : ℝ
  e : ℝ
  li : 0 < i
  lk : 0 < k
  ie : i < e
  ke : k < e
  d : Attached D (i,0)
  t : Attached T (k+1,1)
  probe : Attached E (e,0)
  dt : Disjoint D T
  de : Disjoint D E
  te : Disjoint T E
  cutD : ∀ v, 1 < v → (v,1) ∉ closure D
  cutT : ∀ v, v < 1 → (v,1) ∉ closure T
  cutE : ∀ v, v < 1 → (v,1) ∉ closure E
  reverseLow : ∀ z, (z,1) ∈ closure D → (z,0) ∈ closure T
  reverseHigh : ∀ w, e < w → (w+1,1) ∈ closure T → (w,0) ∈ closure D

variable (f : Diagonals)

/-- In the remote left window the diagonal and its reverse would
interlace. The diagonal closes first, below the upper cut coordinate 1. -/
theorem right_of_start {z : ℝ} (hz : (z,1) ∈ closure f.D)
    (range : z < 1) (window : z < f.i ∨ f.e < z) : f.e < z := by
  rcases window with h|h
  · have t := f.reverseLow z hz
    refine (no_alternation (f.d.high hz) (f.t.low t) f.dt (f.cutT _ range)
      (f.d.off (Or.inl rfl) (by simp [h.ne])) (bend_zero _) (bend_one _) (bend_one _)
      (bend_zero _) (Or.inr (Or.inl ⟨?_,?_,?_⟩))).elim
    · exact neg_lt_neg (Real.exp_lt_exp.mpr (by linarith [f.lk]))
    · exact neg_lt_self (Real.exp_pos _)
    · exact Real.exp_lt_exp.mpr h
  exact h

theorem lower_left_forbidden {z t : ℝ} (hz : (z,1) ∈ closure f.D) (range : z < 1)
    (ht : (t,0) ∈ closure f.E) (early : t < f.i) : False := by
  refine no_alternation (f.d.high hz) (f.probe.low ht) f.de (f.cutE _ range)
    (f.d.off (Or.inl rfl) (by simp [early.ne])) (bend_zero _) (bend_one _)
    (bend_zero _) (bend_zero _) (Or.inr (Or.inr (Or.inl ⟨?_,?_,?_⟩)))
  · exact (neg_neg_of_pos (Real.exp_pos _)).trans (Real.exp_pos _)
  · exact Real.exp_lt_exp.mpr early
  · exact Real.exp_lt_exp.mpr f.ie

private theorem cross {u v w t : ℝ} (wv : w < v) (vu : v < u) (ut : u < t) :
    Alternates u w v t :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨wv,vu,ut⟩))))))

/-- Closing the upper probe against D first excludes any competing
lower carrier limit to the right. -/
theorem lower_right_clear {w : ℝ} (hw : (w+1,1) ∈ closure f.E) (pw : 0 < w)
    {y : ℝ} (late : f.e < y) : (y,0) ∉ closure f.D := by
  intro hy
  refine no_alternation (f.probe.high hw) (f.d.low hy) f.de.symm (f.cutD _ (by linarith))
    (f.probe.off (Or.inl rfl) (by simp [late.ne'])) (bend_zero _) (bend_one _)
    (bend_zero _) (bend_zero _) (cross ?_ (Real.exp_lt_exp.mpr f.ie) (Real.exp_lt_exp.mpr late))
  exact (neg_neg_of_pos (Real.exp_pos _)).trans (Real.exp_pos _)

/-- Only now is it safe to close the upper probe against T. -/
theorem upper_right_forbidden {z w : ℝ} (hz : (z,1) ∈ closure f.D) (ez : f.e < z)
    (hw : (w+1,1) ∈ closure f.E) (ew : f.e < w) : False := by
  have clear : (w+1,1) ∉ closure f.T := fun h =>
    lower_right_clear f hw (f.li.trans (f.ie.trans ew)) ew (f.reverseHigh w ew h)
  refine no_alternation (f.probe.high hw) (f.t.low (f.reverseLow _ hz)) f.te.symm clear
    (f.probe.off (Or.inl rfl) (by simp [ez.ne'])) (bend_zero _) (bend_one _)
    (bend_one _) (bend_zero _) (cross ?_ ?_ (Real.exp_lt_exp.mpr ez))
  · exact neg_lt_neg (Real.exp_lt_exp.mpr (by linarith [f.ke]))
  · exact (neg_neg_of_pos (Real.exp_pos _)).trans (Real.exp_pos _)

/-- The (b,a) comparison uses the coordinates (b,a-b). A fixed
carrier link may terminate at a negative b, while every first mark on
the reverse family is positive. -/
structure FirstApex (w : ℝ) where
  K : Set Pt
  R : Set Pt
  n : ℝ
  left : ℝ
  right : ℝ
  neg : n < 0
  wl : w < left
  lr : left < right
  carrier : Link K (left,0) (n,0)
  clear : ∀ u ∈ Ioo n left, (u,0) ∉ K
  reverse : Attached R (right,0)
  positive : ∀ p ∈ R, 0 < p.1
  miss : Disjoint K R
  visits : ∃ t ≤ w, (t,0) ∈ closure R

theorem first_apex {w : ℝ} (A : FirstApex w) : False := by
  obtain ⟨t,l,ht⟩ := A.visits
  have wall : closure A.R ⊆ {p : Pt | 0 ≤ p.1} :=
    closure_minimal (fun p hp => (A.positive p hp).le) (isClosed_le continuous_const continuous_fst)
  have nt := A.neg.trans_le (show 0 ≤ t from wall ht)
  have tl := l.trans_lt A.wl
  have blocked : (A.n,0) ∉ closure A.R := fun h => not_le.mpr A.neg (wall h)
  have start : Approaches A.K (A.left,0) (A.n,0) :=
    ⟨⟨le_rfl,zero_le_one⟩,subset_closure ⟨A.K,Subset.rfl,A.carrier⟩⟩
  exact no_alternation start (A.reverse.low ht) A.miss blocked
    (A.clear t ⟨nt,tl⟩) (bend_zero _) (bend_zero _) (bend_zero _) (bend_zero _)
    (Or.inr (Or.inr (Or.inl ⟨Real.exp_lt_exp.mpr nt,Real.exp_lt_exp.mpr tl,
      Real.exp_lt_exp.mpr A.lr⟩)))

/-- When all probe ends are lower, compare the last one against
the reverse family on the (a,c) strip. -/
structure LastEnd (t : ℝ) where
  S : Set Pt
  R : Set Pt
  i : ℝ
  j : ℝ
  ij : i < j
  jt : j < t
  probe : Attached S (i,0)
  reverse : Attached R (j,0)
  miss : Disjoint R S
  low : (t,0) ∈ closure S
  high : ∀ y, (y,1) ∉ closure S
  last : ∀ y, t < y → (y,0) ∉ closure S
  visits : (∃ v, (v,1) ∈ closure R) ∨ ∃ y ≥ t, (y,0) ∈ closure R

theorem match_last {t : ℝ} (A : LastEnd t) : (t,0) ∈ closure A.R := by
  have late := A.reverse.off (p := (t,0)) (Or.inl rfl) (by simp [A.jt.ne'])
  rcases A.visits with ⟨v,h⟩|⟨y,lt,h⟩
  · refine False.elim (no_alternation (A.reverse.high h) (A.probe.low A.low)
      A.miss (A.high _) late (bend_zero _) (bend_one _) (bend_zero _) (bend_zero _)
      (cross ?_ (Real.exp_lt_exp.mpr A.ij) (Real.exp_lt_exp.mpr A.jt)))
    exact (neg_neg_of_pos (Real.exp_pos _)).trans (Real.exp_pos _)
  rcases lt.eq_or_lt with rfl|e
  · exact h
  have ord : Alternates (Real.exp A.j) (Real.exp y) (Real.exp A.i) (Real.exp t) := by
    unfold Alternates
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨Real.exp_lt_exp.mpr A.ij,Real.exp_lt_exp.mpr A.jt,Real.exp_lt_exp.mpr e⟩))))))
  exact (no_alternation (A.reverse.low h) (A.probe.low A.low) A.miss (A.last _ e)
    late (bend_zero _) (bend_zero _) (bend_zero _) (bend_zero _) ord).elim

/-- Close a test point to a foot one unit farther right. This handles
equality at the limiting abscissa without using a common landing. -/
theorem strict_barrier {r e t : ℝ} (re : r < e) (et : e < t)
    (source : Attached X (e,0)) (barrier : Approaches Y (r,0) (t,0))
    (miss : Disjoint X Y) (before : ∀ p ∈ Y, p.1 < t) :
    ∀ p ∈ X, p.1 < t := by
  intro p hp
  by_contra! late
  obtain ⟨K,k,conn⟩ := source.paths _ hp
  have h := conn.band _ conn.stop
  have pos : 0 < p.2 := by
    refine lt_of_le_of_ne h.1 (fun eq => ?_)
    have a := congrArg Prod.fst (source.edge p hp (Or.inl eq.symm))
    change p.1 = e at a
    linarith
  let g : ℝ → Pt := fun s => (p.1 + s, (1-s)*p.2)
  have cg : Continuous g := by unfold g; fun_prop
  let S := g '' Icc (0 : ℝ) 1
  have ps : p ∈ S := ⟨0,left_mem_Icc.mpr zero_le_one,by simp [g]⟩
  have ls : (p.1+1,0) ∈ S := ⟨1,right_mem_Icc.mpr zero_le_one,by simp [g]⟩
  have link : Link (K ∪ S) (e,0) (p.1+1,0) := by
    refine ⟨conn.compact.union (isCompact_Icc.image cg),
      conn.connected.union ⟨p,conn.stop,ps⟩
        ((isConnected_Icc zero_le_one).image _ cg.continuousOn),?_,
        Or.inl conn.start,Or.inr ls⟩
    rintro u (uk|⟨s,⟨s0,s1⟩,rfl⟩)
    · exact conn.band u uk
    exact ⟨mul_nonneg (sub_nonneg.mpr s1) h.1,
      (mul_le_of_le_one_left h.1 (by linarith : 1-s ≤ 1)).trans h.2⟩
  have clear : Disjoint (K ∪ S) Y := by
    apply disjoint_left.mpr
    rintro u (uk|⟨s,⟨s0,_⟩,rfl⟩) uy
    · exact disjoint_left.mp miss (k uk) uy
    have small : p.1 + s < t := before _ uy
    linarith
  have last : (p.1+1,0) ∉ closure Y := by
    have sub : closure Y ⊆ {u : Pt | u.1 ≤ t} :=
      closure_minimal (fun u hu => (before u hu).le)
        (isClosed_le continuous_fst continuous_const)
    intro hy
    have : p.1+1 ≤ t := sub hy
    linarith
  have notin : (t,0) ∉ K ∪ S := by
    rintro (m|⟨s,_,eq⟩)
    · exact source.off (Or.inl rfl) (by simp [et.ne']) (k m)
    obtain ⟨v,w⟩ := Prod.mk.inj eq
    have one := (mul_eq_zero.mp w).resolve_right pos.ne'
    linarith
  have lim : Approaches (K ∪ S) (e,0) (p.1+1,0) :=
    ⟨⟨le_rfl,zero_le_one⟩,subset_closure ⟨_,Subset.rfl,link⟩⟩
  exact no_alternation lim barrier clear last notin (bend_zero _) (bend_zero _)
    (bend_zero _) (bend_zero _) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨Real.exp_lt_exp.mpr re,Real.exp_lt_exp.mpr et,Real.exp_lt_exp.mpr (by linarith)⟩)))))))

end SquarePeg.UpperCarrier
end
