import SquarePeg.AnglePassage

/-! # The same positive seed through successive side truncations

The weights, their compatibility and the planar observer lifts come from the
paper argument. The positive localization here allows cancellation and an
infinite seed. No angular reversal bound is used.
-/
noncomputable section
namespace SquarePeg.SidePassage
open Set LocalDegree AnglePassage

variable {K L : Type*} [MetricSpace K] [CompactSpace K] [MetricSpace L] [CompactSpace L]

theorem active_closed (d : Weight K ℤ) : IsClosed {p | PositiveAt d p} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  change ¬ PositiveAt d p at hp
  unfold PositiveAt at hp
  push_neg at hp
  obtain ⟨U,o,s,h⟩ := hp
  obtain ⟨V,c,v,sub⟩ := RelativePhase.clopen_neighborhood (x := p) o s
  refine ⟨V,?_,c.isOpen,v⟩
  intro q hq pos
  change PositiveAt d q at pos
  obtain ⟨W,w,t,a⟩ := pos V c.isOpen (c.connectedComponent_subset hq)
  exact (not_le_of_gt a) (h W w (t.trans sub))

/-- Restrict the weight to a clopen piece before positive localization. -/
theorem active_piece (d : Weight K ℤ) {U : Set K} (c : IsClopen U) (pos : 0 < d.val U) :
    ∃ p ∈ U, PositiveAt d p := by
  let e : Weight K ℤ := {
    val := fun V => d.val (V ∩ U)
    empty := by simp [d.empty]
    add := by
      intro V W v w h
      rw [union_inter_distrib_right]
      exact d.add _ _ (v.inter c) (w.inter c) (h.mono inter_subset_left inter_subset_left) }
  obtain ⟨p,hp⟩ := positive_local e (by simpa [e] using pos)
  refine ⟨p,?_,?_⟩
  · by_contra no
    obtain ⟨V,_,sub,h⟩ := hp _ c.compl.isOpen (c.compl.connectedComponent_subset no)
    have empty : V ∩ U = ∅ := disjoint_iff_inter_eq_empty.mp
      (disjoint_left.mpr (fun _ x y => sub x y))
    change 0 < d.val (V ∩ U) at h
    rw [empty,d.empty] at h
    exact (lt_irrefl _ h)
  intro V v s
  obtain ⟨W,w,t,h⟩ := hp V v s
  exact ⟨W ∩ U,w.inter c,inter_subset_left.trans t,h⟩

/-- Each active component receives an active component before relaxation. -/
theorem lift_positive (d : Weight K ℤ) (e : Weight L ℤ) {f : K → L} (c : Continuous f)
    (agree : ∀ U, IsClopen U → e.val U = d.val (f ⁻¹' U))
    {q : L} (hq : PositiveAt e q) :
    ∃ p, PositiveAt d p ∧ f p ∈ connectedComponent q := by
  obtain ⟨_,m,p,hp,rfl⟩ := AnglePassage.meets hq
    ((active_closed d).isCompact.image c).isClosed (by
      intro V v h
      rw [agree _ v]
      by_contra! n
      obtain ⟨p,pv,ph⟩ := active_piece d (v.preimage c) n
      exact disjoint_left.mp h pv ⟨p,ph,rfl⟩)
  exact ⟨p,hp,m⟩

/-- Apply compactness on the initial slice to the finite prefixes. -/
theorem common_seed (S : ℕ → Set K) (closed : ∀ n, IsClosed (S n))
    (prefixes : ∀ n, ∃ p, ∀ i ≤ n, p ∈ S i) : ∃ p, ∀ n, p ∈ S n := by
  by_contra! no
  let bad := fun T : Set K => ∃ n : ℕ, ∀ p ∈ T, ∃ i ≤ n, p ∉ S i
  have all : bad univ := by
    apply (isCompact_univ : IsCompact (univ : Set K)).induction_on (p := bad)
    · exact ⟨0,fun _ h => False.elim h⟩
    · rintro T U sub ⟨n,h⟩
      exact ⟨n,fun p hp => h p (sub hp)⟩
    · rintro T U ⟨m,h⟩ ⟨n,g⟩
      refine ⟨max m n,?_⟩
      rintro p (hp|hp)
      · obtain ⟨i,l,e⟩ := h p hp
        exact ⟨i,l.trans (le_max_left _ _),e⟩
      · obtain ⟨i,l,e⟩ := g p hp
        exact ⟨i,l.trans (le_max_right _ _),e⟩
    · intro p _
      obtain ⟨n,h⟩ := no p
      exact ⟨(S n)ᶜ,mem_nhdsWithin_of_mem_nhds ((closed n).isOpen_compl.mem_nhds h),
        n,fun _ hu => ⟨n,le_rfl,hu⟩⟩
  obtain ⟨n,h⟩ := all
  obtain ⟨p,hp⟩ := prefixes n
  obtain ⟨i,l,e⟩ := h p (mem_univ p)
  exact e (hp i l)

/-- The opposite-arc turns fix the integer shifts at both observers. -/
theorem observer_turns {uA vA wC uC : ℝ} (a : uA = 315) (b : vA-uA = 90)
    (c : wC = 270) (e : uC-wC = 45) : vA = 405 ∧ uC = 315 := by
  constructor <;> linarith

/-- Each lifted angle minus the local exterior cut takes values in one
open interval of length 360. The order of the two radii switches. -/
theorem paired_cuts {aQ aC cQ cB aSmall aLarge cSmall cLarge k l : ℝ}
    (a : aC-aQ = 405) (c : cB-cQ = 315)
    (aq : k < aQ-aLarge) (ac : aC-aSmall < k+360)
    (cq : l < cQ-cSmall) (cb : cB-cLarge < l+360) :
    45 < aSmall-aLarge ∧ cSmall-cLarge < 45 := by
  constructor <;> linarith

theorem slit_exclusion {aQ aC k : ℝ} (a : aC-aQ = 405)
    (l : k ≤ aQ) (h : aC ≤ k+360) : False := by
  linarith

/-- On a compact truncation the same active component meets the seed
and either puts Q on the curve or reaches an outer low-side solution. -/
theorem side_alternative (d : Weight K ℤ) {p : K} (hp : PositiveAt d p)
    {I J : Set K} (ci : IsClosed I) (cj : IsClosed J)
    (start : ∀ V, IsClopen V → Disjoint V I → d.val V = 0)
    (balance : ∀ V, IsClopen V → Disjoint V J → d.val V = 0)
    {G : Set ℂ} {A B C Q : K → ℂ} (P : ℂ) (e : ℝ) (he : 0 < e)
    (marks : ∀ t, A t ∈ G ∧ B t ∈ G ∧ C t ∈ G)
    (tri : ∀ t, C t-A t = Complex.I*(B t-A t))
    (corner : ∀ t, Q t = B t+(C t-A t))
    (floorSide : ∀ t, e ≤ ‖B t-A t‖)
    (ends : ∀ t ∈ J, Q t ∉ G → ‖B t-A t‖ = e ∧ 5*e < ‖A t-P‖) :
    (connectedComponent p ∩ I).Nonempty ∧
    ((∃ t ∈ connectedComponent p, Q t ∈ G ∧ Exchange.HasCenteredSquare G) ∨
     (∃ t ∈ connectedComponent p, ‖B t-A t‖ = e ∧ 5*e < ‖A t-P‖)) := by
  refine ⟨AnglePassage.meets hp ci (fun V c h => (start V c h).le),?_⟩
  obtain ⟨t,ht,hj⟩ := AnglePassage.meets hp cj (fun V c h => (balance V c h).le)
  by_cases q : Q t ∈ G
  · have nz : C t-B t ≠ 0 := by
      rw [← norm_pos_iff,(side_and_diagonals (tri t) (corner t)).2.2.2.2]
      exact mul_pos (by positivity) (he.trans_le (floorSide t))
    obtain ⟨a,b,c⟩ := marks t
    exact Or.inl ⟨t,ht,q,SpiralSupportWall.partner_square a b c q nz
      (Or.inl (tri t)) (corner t)⟩
  exact Or.inr ⟨t,ht,ends t hj q⟩

/-- In the two-graph chart, Q is right of C and C is right of A.
The square converts these horizontal comparisons to strict heights. -/
theorem graph_heights {A B C Q : ℂ}
    (tri : C-A = Complex.I*(B-A)) (corner : Q = B+(C-A))
    (ac : A.re < C.re) (cq : C.re < Q.re) :
    B.im < A.im ∧ A.im < C.im := by
  have r := congrArg Complex.re tri
  have i := congrArg Complex.im tri
  have q := congrArg Complex.re corner
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul] at r i q
  constructor <;> linarith

/-- The two projections of a shrinking connected family would supply
both a higher and a lower predecessor at every positive abscissa. -/
theorem no_double_predecessors {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (cf : ContinuousOn f (Icc 0 a))
    (lower : ∀ x ∈ Ioc (0:ℝ) a, ∃ y ∈ Ico (0:ℝ) x, f y < f x)
    (higher : ∀ x ∈ Ioc (0:ℝ) a, ∃ y ∈ Ico (0:ℝ) x, f x < f y) :
    False := by
  obtain ⟨t,ht,hi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha.le) cf
  obtain ⟨u,hu,lo⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha.le) cf
  have et : t = 0 := by
    by_contra ne
    obtain ⟨y,hy,e⟩ := higher t ⟨lt_of_le_of_ne ht.1 (Ne.symm ne),ht.2⟩
    exact (not_le_of_gt e) (hi ⟨hy.1,hy.2.le.trans ht.2⟩)
  have eu : u = 0 := by
    by_contra ne
    obtain ⟨y,hy,e⟩ := lower u ⟨lt_of_le_of_ne hu.1 (Ne.symm ne),hu.2⟩
    exact (not_le_of_gt e) (lo ⟨hy.1,hy.2.le.trans hu.2⟩)
  subst t
  subst u
  obtain ⟨y,hy,e⟩ := lower a ⟨ha,le_rfl⟩
  exact (not_le_of_gt e) ((hi ⟨ha.le,le_rfl⟩).trans (lo ⟨hy.1,hy.2.le⟩))

/-- Any two forward slopes after pulling back a straight exterior slit
lie in an interval of width two. Their direction vectors are nonobtuse. -/
theorem shear_slopes {m a b : ℝ} (al : m-1 ≤ a) (ah : a ≤ m+1)
    (bl : m-1 ≤ b) (bh : b ≤ m+1) : 0 ≤ 1+a*b := by
  have h := mul_nonneg (show 0 ≤ 2+a-b by linarith) (show 0 ≤ 2-a+b by linarith)
  nlinarith [sq_nonneg (a+b)]

/-- Nonnegative successive dot product gives strict radial growth
and the dot-product bound used at radii s and sqrt(2)*s. -/
theorem barrier_dot {x y u v s : ℝ} (r : x^2+y^2 = s^2)
    (h : 0 ≤ x*u+y*v) (move : 0 < u^2+v^2) :
    s^2 < (x+u)^2+(y+v)^2 ∧ s^2 ≤ x*(x+u)+y*(y+v) := by
  constructor <;> nlinarith

end SquarePeg.SidePassage
