import SquarePeg.ProbeEnd
import SquarePeg.ProtectedMidpoint

/-! Start with the signed tests on a first diagonal. Keep the same
physical triangles and lift the two compact connected sets of contacts
to side comparisons, including when the gap wraps around the cut. -/
noncomputable section
namespace SquarePeg.ProbeEnd
open Set StripEnds SelectedJump Exchange

variable {γ : ℝ → ℂ} {b : ℝ} {J : ℂ}

theorem back_gap (c : Curve γ) (mem : J ∈ range γ) (ne : J ≠ γ b) :
    ∃ g ∈ Ioo (0:ℝ) 1, γ (b-g) = J := by
  obtain ⟨s,rfl⟩ := mem
  have eq : γ (b - Int.fract (b-s)) = γ s := by
    have id : b - Int.fract (b-s) = s + (⌊b-s⌋ : ℝ) := by
      linarith [Int.self_sub_fract (b-s)]
    simpa [id] using c.period.int_mul ⌊b-s⌋ s
  refine ⟨_,⟨lt_of_le_of_ne (Int.fract_nonneg _) ?_,Int.fract_lt_one _⟩,eq⟩
  intro h
  rw [←h,sub_zero] at eq
  exact ne eq.symm

theorem unique_gap (c : Curve γ) {g h : ℝ} (hg : g ∈ Ioo (0:ℝ) 1)
    (hh : h ∈ Ioo (0:ℝ) 1) (e : γ (b-g) = γ (b-h)) : g = h := by
  rcases lt_trichotomy g h with lt|eq|lt
  · exact (c.distinct (b-h) (b-g) (by linarith) (by linarith [hh.2,hg.1]) e.symm).elim
  · exact eq
  exact (c.distinct (b-g) (b-h) (by linarith) (by linarith [hg.2,hh.1]) e).elim

/-- A compact family of genuine contacts avoiding its observer has a
unique continuous backward gap, even across the parametrization cut. -/
theorem lift_gap {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (c : Curve γ) {B : X → ℝ} {Q : X → ℂ} (cb : Continuous B) (cq : Continuous Q)
    (on : ∀ x, Q x ∈ range γ) (avoid : ∀ x, Q x ≠ γ (B x)) :
    ∃ g : X → ℝ, Continuous g ∧ ∀ x, g x ∈ Ioo (0:ℝ) 1 ∧ γ (B x - g x) = Q x := by
  let S := {z : X × ℝ | z.2 ∈ Icc (0:ℝ) 1 ∧ γ (B z.1 - z.2) = Q z.1}
  have k : IsCompact S := by
    have cg := c.cont
    have cf : Continuous (fun z : X × ℝ => γ (B z.1 - z.2)) := by fun_prop
    have h := (isCompact_univ (X := X)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
    have eq : S = (univ ×ˢ Icc (0:ℝ) 1) ∩ {z | γ (B z.1 - z.2) = Q z.1} := by
      ext z
      simp [S]
    rw [eq]
    exact h.inter_right (isClosed_eq cf (cq.comp continuous_fst))
  haveI := isCompact_iff_compactSpace.mp k
  let F : S → X := fun z => z.val.1
  have openGap (z : S) : z.val.2 ∈ Ioo (0:ℝ) 1 := by
    have n : chord γ (B (F z)) z.val.2 ≠ 0 := by
      unfold chord F
      rw [z.property.2]
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (avoid _))
    exact ⟨lt_of_le_of_ne z.property.1.1 (fun h => n (chord_zero c _ (Or.inl h.symm))),
      lt_of_le_of_ne z.property.1.2 (fun h => n (chord_zero c _ (Or.inr h)))⟩
  have bij : Function.Bijective F := by
    constructor
    · intro x y eq
      apply Subtype.ext
      apply Prod.ext eq
      apply unique_gap c (b := B (F x)) (openGap x) (openGap y)
      calc
        γ (B (F x)-x.val.2) = Q (F x) := x.property.2
        _ = γ (B (F x)-y.val.2) := by rw [eq]; exact y.property.2.symm
    intro x
    obtain ⟨g,hg,e⟩ := back_gap c (on x) (avoid x)
    exact ⟨⟨(x,g),⟨hg.1.le,hg.2.le⟩,e⟩,rfl⟩
  let H := IsHomeomorph.homeomorph F (isHomeomorph_iff_continuous_bijective.mpr
    ⟨continuous_fst.comp continuous_subtype_val,bij⟩)
  refine ⟨fun x => (H.symm x).val.2,
    continuous_snd.comp (continuous_subtype_val.comp H.symm.continuous),fun x =>
    ⟨openGap _,?_⟩⟩
  have e : F (H.symm x) = x := H.apply_symm_apply x
  have m : γ (B (F (H.symm x)) - (H.symm x).val.2) = Q (F (H.symm x)) :=
    (H.symm x).property.2
  rwa [e] at m

/-- First comparison in (b,h), with c=b+h. -/
def apex (γ : ℝ → ℂ) (x : Pt) :=
  γ x.1 + ((1-Complex.I)/2) * (γ (x.1+x.2) - γ x.1)

def other (γ : ℝ → ℂ) (x : Pt) := γ x.1 + γ (x.1+x.2) - apex γ x

/-- Last comparison in (a,g), with u=a-g. -/
def side (γ : ℝ → ℂ) (x : Pt) :=
  γ x.1 + Complex.I * (γ (x.1-x.2) - γ x.1)

theorem apex_cont (c : Curve γ) : Continuous (apex γ) := by
  have h := c.cont
  unfold apex
  fun_prop

theorem side_cont (c : Curve γ) : Continuous (side γ) := by
  have h := c.cont
  unfold side
  fun_prop

theorem apex_size (γ : ℝ → ℂ) (x : Pt) :
    2 * ‖apex γ x - γ x.1‖ ^ 2 = size γ x ^ 2 := by
  have coef : 2 * Complex.normSq ((1-Complex.I)/2) = 1 := by
    rw [Complex.normSq_div,Complex.normSq_sub]
    norm_num
  unfold apex size
  rw [add_sub_cancel_left,←Complex.normSq_eq_norm_sq, map_mul, ←mul_assoc,coef,one_mul,
    Complex.normSq_eq_norm_sq]

theorem apex_ne (c : Curve γ) {x : Pt} (gap : x.2 ∈ Ioo (0:ℝ) 1) :
    apex γ x ≠ γ x.1 := by
  have neq := c.distinct x.1 (x.1+x.2) (by linarith [gap.1]) (by linarith [gap.2])
  intro e
  have t := apex_size γ x
  rw [e,sub_self,norm_zero] at t
  have p : 0 < size γ x := norm_pos_iff.mpr (sub_ne_zero.mpr neq.symm)
  nlinarith

theorem on_diagonal (c : Curve γ) {x : Pt} (gap : x.2 ∈ Ioo (0:ℝ) 1)
    (first : apex γ x ∈ range γ) (second : other γ x ∈ range γ) :
    HasCenteredSquare (range γ) := by
  have neq := c.distinct x.1 (x.1+x.2) (by linarith [gap.1]) (by linarith [gap.2])
  refine square_of_centered_diagonals (mem_range_self (f := γ) (x.1+x.2))
    second (mem_range_self (f := γ) x.1) first (sub_ne_zero.mpr neq) ?_ ?_
  · unfold other apex
    ring
  unfold other
  ring

/-- Incidence in the two diagrams is for exactly the same square. -/
def Over (γ : ℝ → ℂ) (t x : Pt) : Prop :=
  x.1 = t.1 ∧ x.2 ∈ Ioo (0:ℝ) 1 ∧ γ (x.1-x.2) = apex γ t

theorem Over.same {t x : Pt} (h : Over γ t x) : side γ x = other γ t := by
  unfold side
  rw [h.2.2,h.1]
  unfold other apex
  linear_combination ((γ t.1 - γ (t.1+t.2))/2) * Complex.I_sq

theorem Over.small {t x : Pt} (h : Over γ t x) :
    chord γ x.1 x.2 ≤ size γ t := by
  unfold chord
  rw [h.2.2,h.1]
  have n : 0 ≤ size γ t := norm_nonneg _
  nlinarith [apex_size γ t,sq_nonneg (‖apex γ t - γ t.1‖)]

def images (γ : ℝ → ℂ) (S : Set Pt) : Set Pt := {x | ∃ t ∈ S, Over γ t x}

theorem images_compact {S : Set Pt} (c : Curve γ) (k : IsCompact S) (n : IsConnected S)
    (gap : ∀ t ∈ S, t.2 ∈ Ioo (0:ℝ) 1) (hit : ∀ t ∈ S, apex γ t ∈ range γ) :
    IsCompact (images γ S) ∧ IsConnected (images γ S) := by
  haveI := isCompact_iff_compactSpace.mp k
  haveI := isConnected_iff_connectedSpace.mp n
  obtain ⟨g,cg,hg⟩ := lift_gap c (B := fun x : S => x.val.1) (Q := fun x => apex γ x.val)
    (continuous_fst.comp continuous_subtype_val) ((apex_cont c).comp continuous_subtype_val)
    (fun x => hit _ x.property) (fun x => apex_ne c (gap _ x.property))
  let F : S → Pt := fun x => (x.val.1,g x)
  have cf : Continuous F := (continuous_fst.comp continuous_subtype_val).prodMk cg
  have eq : images γ S = range F := by
    ext x
    constructor
    · rintro ⟨t,mem,e,h,p⟩
      let z : S := ⟨t,mem⟩
      refine ⟨z,Prod.ext e.symm (unique_gap c (b := t.1) (hg z).1 h ?_)⟩
      rw [e] at p
      exact (hg z).2.trans p.symm
    rintro ⟨z,rfl⟩
    exact ⟨z.val,z.property,rfl,hg z⟩
  rw [eq]
  exact ⟨isCompact_range cf,isConnected_range cf⟩

/-- A connected selection meeting the starting row, with a terminal
diagonal of short physical length on the permitted parameter interval. -/
structure Auxiliary (D : Diagram) (γ : ℝ → ℂ) (K : Set Pt) (δ : ℝ) where
  S : Set Pt
  compact : IsCompact S
  conn : IsConnected S
  gap : ∀ t ∈ S, t.2 ∈ Ioo (0:ℝ) 1
  hit : ∀ t ∈ S, apex γ t ∈ range γ
  begins : (S ∩ K).Nonempty
  t : Pt
  stop : t ∈ S
  bound : t.1 ∈ Icc (0:ℝ) D.m
  short : size γ t < δ

variable {D : Diagram} {K : Set Pt} {δ : ℝ}

theorem Auxiliary.visit (Y : Auxiliary D γ K δ) (c : Curve γ) :
    ∃ x ∈ images γ Y.S, Visit D γ δ x := by
  obtain ⟨g,hg,p⟩ := back_gap c (Y.hit _ Y.stop) (apex_ne c (Y.gap _ Y.stop))
  have h : Over γ Y.t (Y.t.1,g) := ⟨rfl,hg,p⟩
  exact ⟨_,⟨_,Y.stop,h⟩,Y.bound,hg,lt_of_le_of_lt h.small Y.short⟩

theorem Auxiliary.avoid (Y : Auxiliary D γ K δ) (c : Curve γ)
    (miss : ¬ HasCenteredSquare (range γ)) :
    ∀ x ∈ images γ Y.S, side γ x ∉ range γ := by
  rintro x ⟨t,m,h⟩
  rw [h.same]
  exact fun e => miss (on_diagonal c (Y.gap t m) (Y.hit t m) e)

/-- Either gap end suffices on the long edges of the first detour. -/
theorem short_diagonal (c : Curve γ) (pδ : 0 < δ) :
    ∃ ε > 0, ∀ t : Pt, t.1 ∈ Icc (0:ℝ) 1 → t.2 ∈ Ioo (0:ℝ) 1 →
      t.2 * (1 - t.2) < ε → size γ t < δ := by
  let K := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  let f := fun x : Pt => x.2 * (1 - x.2)
  have cf : Continuous f := by unfold f; fun_prop
  have cg := c.cont
  have cs : Continuous (size γ) := by unfold size; fun_prop
  have nn (t : Pt) (m : t ∈ K) : 0 ≤ f t :=
    mul_nonneg m.2.1 (sub_nonneg.mpr m.2.2)
  have z (t : Pt) (_ : t ∈ K) (e : f t = 0) : size γ t = 0 := by
    rcases mul_eq_zero.mp e with h|h
    · simp [size,h]
    simp [size,(sub_eq_zero.mp h).symm,c.period t.1]
  obtain ⟨ε,lt,small⟩ := small_of_zero (isCompact_Icc.prod isCompact_Icc) cf cs nn z pδ
  exact ⟨ε,lt,fun t m g => small t ⟨m,g.1.le,g.2.le⟩⟩

def Wing (D : Diagram) (l r ε : ℝ) (t : Pt) : Prop :=
  (l ≤ t.1 ∧ t.1+t.2 = r) ∨ t.1 = 0 ∨
    (t.1 ∈ Icc (0:ℝ) D.m ∧ t.2 * (1-t.2) < ε)

/-- One of the two auxiliary windows. K is its starting
selection on the diagonal plane. Either residual sign is allowed.
The comparison may include actual probe visits. -/
structure DiagonalTest (D : Diagram) (γ : ℝ → ℂ) (K : Set Pt) (ε : ℝ) where
  X : Set Pt
  compact : IsCompact X
  convex : Convex ℝ X
  gap : ∀ u ∈ X, u.2 ∈ Ioo (0:ℝ) 1
  f : X → ℝ
  w : X → ℝ
  d : ℝ
  e : ℝ
  win : Window f w d e
  cont : Continuous f
  zeros : ∀ u, f u = 0 ↔ apex γ u.val ∈ range γ
  iso : Isolated win
  init : ∀ u ∈ start win, u.val ∈ K
  T : Set X
  closed : IsClosed T
  conn : IsConnected T
  first : win.left ∈ T
  last : win.right ∈ T
  l : ℝ
  r : ℝ
  test : ∀ t ∈ T, other γ t.val ∈ range γ ∨ Wing D l r ε t.val
  exclude : ∀ S : Set X, IsCompact S → IsConnected S → (∀ u ∈ S, f u = 0) →
    (S ∩ start win).Nonempty → ∀ t ∈ S, t ∈ T →
      ¬ (l ≤ t.val.1 ∧ t.val.1+t.val.2 = r) ∧ t.val.1 ≠ 0

theorem diagonal_passage (c : Curve γ) (miss : ¬ HasCenteredSquare (range γ))
    (pδ : 0 < δ) (tests : ∀ ε > 0, Nonempty (DiagonalTest D γ K ε)) :
    Nonempty (Auxiliary D γ K δ) := by
  obtain ⟨ε,pε,small⟩ := short_diagonal c pδ
  obtain ⟨W⟩ := tests ε pε
  haveI := isCompact_iff_compactSpace.mp W.compact
  obtain ⟨S,k,n,z,first,t,mem,last⟩ := transport W.win
    (LocalDegree.convex_liftable W.convex W.win.left) W.cont W.iso W.closed
    W.conn.isPreconnected W.first W.last
  have hz (u) (m : u ∈ S) := (W.zeros u).mp (z u m)
  have ex := W.exclude S k n z first t mem last
  rcases W.test t last with act|h|h|⟨bound,edge⟩
  · exact (miss (on_diagonal c (W.gap _ t.property) (hz t mem) act)).elim
  · exact (ex.1 h).elim
  · exact (ex.2 h).elim
  have whole : t.val.1 ∈ Icc (0:ℝ) 1 := ⟨bound.1,bound.2.trans (D.mp.trans D.p1).le⟩
  have cs : Continuous (fun x : W.X => x.val) := continuous_subtype_val
  obtain ⟨u,m,a⟩ := first
  refine ⟨⟨_,k.image cs,n.image _ cs.continuousOn,?_,?_,⟨_,⟨u,m,rfl⟩,W.init _ a⟩,
    t.val,⟨t,mem,rfl⟩,bound,small _ whole (W.gap _ t.property) edge⟩⟩
  · rintro _ ⟨x,_,rfl⟩
    exact W.gap _ x.property
  rintro _ ⟨x,mx,rfl⟩
  exact hz x mx

/-- One last scalar test. Only the endpoint incidences are
assumed on the side images. Connectedness, avoidance and the right
height at each end of the detour come from the first comparison. -/
structure SideTest (D : Diagram) (γ : ℝ → ℂ) (M P : Set Pt) (x y : Pt) where
  X : Set Pt
  compact : IsCompact X
  convex : Convex ℝ X
  contains : route x y ⊆ X
  minus : images γ M ⊆ X
  plus : images γ P ⊆ X
  f : X → ℝ
  w : X → ℝ
  d : ℝ
  e : ℝ
  win : Window f w d e
  cont : Continuous f
  zeros : ∀ u, f u = 0 ↔ side γ u.val ∈ range γ
  iso : Isolated win
  left : win.left.val ∈ images γ M
  right : win.right.val ∈ images γ P
  persist : ∀ S : Set X, IsCompact S → IsConnected S → (∀ u ∈ S, f u = 0) →
    (S ∩ start win).Nonempty → ∀ t ∈ S, t.val ∈ route x y → Actual D γ t.val

variable {P : Set Pt}

theorem side_passage (c : Curve γ) (miss : ¬ HasCenteredSquare (range γ))
    (M : Auxiliary D γ K δ) (N : Auxiliary D γ P δ) {x y : Pt}
    (xm : x ∈ images γ M.S) (yn : y ∈ images γ N.S)
    (T : SideTest D γ M.S N.S x y) : Nonempty (Comparison D γ x y) := by
  obtain ⟨cm,nm⟩ := images_compact c M.compact M.conn M.gap M.hit
  obtain ⟨cn,nn⟩ := images_compact c N.compact N.conn N.gap N.hit
  obtain ⟨am,bm⟩ := restrict_test T.minus cm nm
  obtain ⟨an,bn⟩ := restrict_test T.plus cn nn
  exact ⟨⟨T.X,T.compact,T.convex,T.contains,T.f,T.w,T.d,T.e,T.win,T.cont,T.iso,
    _,_,am,an,bm,bn,T.left,T.right,⟨⟨x,T.minus xm⟩,xm,rfl⟩,⟨⟨y,T.plus yn⟩,yn,rfl⟩,
    fun u h e => M.avoid c miss _ h ((T.zeros _).mp e),
    fun u h e => N.avoid c miss _ h ((T.zeros _).mp e),T.persist⟩⟩

/-- The two diagonal windows and a compatible last window force a
genuine square. No coincidence of the two auxiliary visits, control
of radial returns, or continuous selection of their parameters is used.
Construction of the windows and proof of their persistence and
isolation on a particular curve are separate inputs. -/
theorem square_of_tests (c : Curve γ) {η : ℝ} (pη : 0 < η)
    (minus : ∀ ε > 0, Nonempty (DiagonalTest D γ K ε))
    (plus : ∀ ε > 0, Nonempty (DiagonalTest D γ P ε))
    (last : ∀ r ∈ Ioc (0:ℝ) η, ∀ M : Auxiliary D γ K r, ∀ N : Auxiliary D γ P r,
      ∀ x ∈ images γ M.S, ∀ y ∈ images γ N.S, Visit D γ r x → Visit D γ r y →
        Nonempty (SideTest D γ M.S N.S x y)) :
    HasCenteredSquare (range γ) := by
  by_contra miss
  apply no_upper D c
  intro δ pδ
  have pr := lt_min pδ pη
  obtain ⟨M⟩ := diagonal_passage c miss pr minus
  obtain ⟨N⟩ := diagonal_passage c miss pr plus
  obtain ⟨x,xm,hx⟩ := M.visit c
  obtain ⟨y,yn,hy⟩ := N.visit c
  obtain ⟨T⟩ := last _ ⟨pr,min_le_right _ _⟩ M N x xm y yn hx hy
  exact ⟨x,y,⟨hx.1,hx.2.1,lt_of_lt_of_le hx.2.2 (min_le_left _ _)⟩,
    ⟨hy.1,hy.2.1,lt_of_lt_of_le hy.2.2 (min_le_left _ _)⟩,
    side_passage c miss M N xm yn T⟩

end SquarePeg.ProbeEnd
end
