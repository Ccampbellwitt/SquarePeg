import SquarePeg.ReverseLimit
import SquarePeg.SelectedJump

/-! A second reverse family in the plane of the right vertex with
the last mark. Compactness pays for the detour even if the two
auxiliary visits approach different edges of their side strip. -/
noncomputable section
namespace SquarePeg.ProbeEnd

open Set StripEnds UpperCarrier

variable {γ : ℝ → ℂ} {a p x h g r : ℝ}

/-- A period-one parametrization, injective at gaps in (0,1). -/
structure Curve (γ : ℝ → ℂ) : Prop where
  cont : Continuous γ
  period : Function.Periodic γ 1
  distinct : ∀ x y, x < y → y < x + 1 → γ x ≠ γ y

/-- Move the first parameter with the same signed gap. -/
def chord (γ : ℝ → ℂ) (a g : ℝ) := ‖γ (a-g) - γ a‖

theorem chord_zero (c : Curve γ) (a : ℝ) (h : g = 0 ∨ g = 1) :
    chord γ a g = 0 := by
  rcases h with rfl|rfl
  · simp [chord]
  have e : γ (a-1) = γ a := by simpa using (c.period (a-1)).symm
  simp [chord,e]

theorem chord_pos (c : Curve γ) (a : ℝ) (h : g ∈ Ioo (0:ℝ) 1) :
    0 < chord γ a g := by
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (c.distinct _ _
    (sub_lt_self _ h.1) (by linarith [h.2])))

/-- Uniform smallness from inclusion of the zero sets on a compact domain. -/
theorem small_of_zero {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) {f v : X → ℝ} (cf : Continuous f) (cv : Continuous v)
    (nonneg : ∀ x ∈ K, 0 ≤ f x) (at0 : ∀ x ∈ K, f x = 0 → v x = 0)
    (pr : 0 < r) : ∃ δ > 0, ∀ x ∈ K, f x < δ → v x < r := by
  let C := K ∩ {x | r ≤ v x}
  by_cases h : C.Nonempty
  · have cc : IsCompact C := hk.inter_right (isClosed_le continuous_const cv)
    obtain ⟨a,ha,min⟩ := cc.exists_isMinOn h cf.continuousOn
    refine ⟨f a,lt_of_le_of_ne (nonneg _ ha.1) ?_,fun x hx lt => ?_⟩
    · intro e
      exact not_le.mpr pr ((show r ≤ v a from ha.2).trans_eq (at0 a ha.1 e.symm))
    by_contra! big
    exact (not_le.mpr lt) (min (show x ∈ C from ⟨hx,big⟩))
  exact ⟨1,one_pos,fun x hx _ => lt_of_not_ge (fun e => h ⟨x,hx,e⟩)⟩

/-- Two levels may come from opposite gap ends. For each one,
horizontal travel to the supporting cut is uniformly small in space. -/
theorem horizontal (c : Curve γ) (pr : 0 < r) :
    ∃ δ > 0, ∀ b ∈ Icc (0:ℝ) 1, ∀ g ∈ Icc (0:ℝ) 1, chord γ b g < δ →
      ∀ a ∈ Icc (0:ℝ) 1, chord γ a g < r := by
  let K := Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
  let f := fun t : ℝ × ℝ × ℝ => chord γ t.1 t.2.1
  let v := fun t : ℝ × ℝ × ℝ => chord γ t.2.2 t.2.1
  have cg := c.cont
  have cf : Continuous f := by unfold f chord; fun_prop
  have cv : Continuous v := by unfold v chord; fun_prop
  have k : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hz (t : ℝ × ℝ × ℝ) (m : t ∈ K) (eq : f t = 0) : v t = 0 := by
    apply chord_zero c
    by_contra ne
    have hg : t.2.1 ∈ Icc (0:ℝ) 1 := m.2.1
    push_neg at ne
    have pos : 0 < f t := chord_pos c t.1
      ⟨lt_of_le_of_ne hg.1 ne.1.symm,lt_of_le_of_ne hg.2 ne.2⟩
    exact pos.ne' eq
  obtain ⟨d,hd,h⟩ := small_of_zero k cf cv (fun _ _ => norm_nonneg _) hz pr
  exact ⟨d,hd,fun b hb g hg tiny a ha => h (b,g,a) ⟨hb,hg,ha⟩ tiny⟩

/-- The attached sets live in coordinates (a, v-a). The cap estimate
will be required only to the right of d, strictly before the probe foot.
An upper probe end is allowed at any abscissa. -/
structure Diagram where
  E : Set Pt
  L : Set Pt
  d : ℝ
  e : ℝ
  p : ℝ
  z : ℝ
  m : ℝ
  κ : ℝ
  τ : ℝ
  de : d < e
  ep : e < p
  mp : m < p
  p1 : p < 1
  k1 : κ < 1
  tau : 0 < τ
  probe : Attached E (e,0)
  late : (z,1) ∈ closure E
  clear : ∀ x < e, (x,0) ∉ closure E
  rev : Attached L (p,0)
  miss : Disjoint E L

variable (D : Diagram)

/-- A low reverse approach to the left of the probe foot would
alternate with the upper probe. Close the reverse end first. -/
theorem no_low_before (xl : x < D.e) : (x,0) ∉ closure D.L := by
  intro low
  refine no_alternation (D.rev.low low) (D.probe.high D.late) D.miss.symm (D.clear x xl)
    (D.rev.off (Or.inr rfl) (by simp)) (bend_zero _) (bend_zero _)
    (bend_zero _) (bend_one _) ?_
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨(neg_neg_of_pos (Real.exp_pos _)).trans (Real.exp_pos _),
     Real.exp_lt_exp.mpr xl, Real.exp_lt_exp.mpr D.ep⟩)))))

def size (γ : ℝ → ℂ) (y : Pt) : ℝ := ‖γ (y.1 + y.2) - γ y.1‖

def Admitted (γ : ℝ → ℂ) (y : Pt) : Prop :=
  y.1 ≤ D.d ∨ D.τ ≤ size γ y ∨ ‖γ y.1 - γ D.p‖ ≤ 200 * size γ y

/-- The second support gives κ < 1. At height zero the cap on
[d,m] would identify the first vertex with the tip. Left of d
the strip comparison suffices, even at the supporting cut. -/
theorem reverse_floor (c : Curve γ) :
    ∃ r > 0, ∀ y ∈ D.L, y.1 ∈ Icc (0:ℝ) D.m → y.2 ∈ Icc (0:ℝ) D.κ →
      Admitted D γ y → r ≤ size γ y := by
  have cg := c.cont
  have cs : Continuous (size γ) := by unfold size; fun_prop
  have adm : IsClosed {y : Pt | Admitted D γ y} := by
    have cc : Continuous (fun y : Pt => ‖γ y.1 - γ D.p‖) := by fun_prop
    exact (isClosed_le continuous_fst continuous_const).union
      ((isClosed_le continuous_const cs).union (isClosed_le cc (continuous_const.mul cs)))
  let K := (Icc (0:ℝ) D.m ×ˢ Icc (0:ℝ) D.κ) ∩ closure D.L ∩ {y | Admitted D γ y}
  have k : IsCompact K :=
    ((isCompact_Icc.prod isCompact_Icc).inter_right isClosed_closure).inter_right adm
  have nz (y : Pt) (m : y ∈ K) : size γ y ≠ 0 := by
    rcases y with ⟨a,h⟩
    have ha : a ∈ Icc (0:ℝ) D.m := m.1.1.1
    have hh : h ∈ Icc (0:ℝ) D.κ := m.1.1.2
    intro e
    have z : h = 0 := by
      by_contra n
      have gt := lt_of_le_of_ne hh.1 (Ne.symm n)
      exact (c.distinct a (a+h) (by linarith) (by linarith [hh.2,D.k1]))
        (sub_eq_zero.mp (norm_eq_zero.mp e)).symm
    subst h
    rcases m.2 with le|big|cap
    · exact no_low_before D (lt_of_le_of_lt le D.de) m.1.2
    · exact not_le.mpr D.tau (big.trans_eq e)
    rw [e,mul_zero] at cap
    exact c.distinct a D.p (ha.2.trans_lt D.mp) (by linarith [ha.1,D.p1])
      (sub_eq_zero.mp (norm_le_zero_iff.mp cap))
  obtain ⟨r,pr,tiny⟩ := small_of_zero k cs (continuous_const (y := (1:ℝ)))
    (fun _ _ => norm_nonneg _) (fun y m e => (nz y m e).elim) one_pos
  exact ⟨r,pr,fun y l ma mh cap => le_of_not_gt
    (fun e => (lt_irrefl (1:ℝ)) (tiny y ⟨⟨⟨ma,mh⟩,subset_closure l⟩,cap⟩ e))⟩

/-- Same first and last marks and the actual rotation relation at
the hit. Here the testing coordinates are (a,g) with u = a-g. -/
def Actual (γ : ℝ → ℂ) (x : Pt) : Prop :=
  0 < x.1 ∧ ∃ h ∈ Ioc (0:ℝ) D.κ, (x.1,h) ∈ D.L ∧ Admitted D γ (x.1,h) ∧
    γ (x.1+h) = γ x.1 + Complex.I * (γ (x.1-x.2) - γ x.1)

theorem chord_eq_size (eq : γ (a+h) = γ a + Complex.I * (γ (a-g) - γ a)) :
    chord γ a g = size γ (a,h) := by
  simp [chord,size,eq,norm_mul]

/-- The two side visits can be on either end of the gap strip.
The middle segment goes through the supporting cut. -/
def route (x y : Pt) : Set Pt :=
  (Icc 0 x.1 ×ˢ {x.2}) ∪ ({0} ×ˢ uIcc x.2 y.2) ∪ (Icc 0 y.1 ×ˢ {y.2})

theorem route_compact (x y : Pt) : IsCompact (route x y) :=
  ((isCompact_Icc.prod isCompact_singleton).union
    (isCompact_singleton.prod isCompact_uIcc)).union (isCompact_Icc.prod isCompact_singleton)

theorem route_connected {x y : Pt} (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) :
    IsConnected (route x y) := by
  have meet : ((Icc 0 x.1 ×ˢ {x.2}) ∩ ({0} ×ˢ uIcc x.2 y.2)).Nonempty :=
    ⟨(0,x.2),⟨left_mem_Icc.mpr hx,rfl⟩,rfl,left_mem_uIcc⟩
  have a := ((isConnected_Icc hx).prod isConnected_singleton).union meet
    (isConnected_singleton.prod (isConnected_Icc min_le_max))
  exact a.union ⟨(0,y.2),Or.inr ⟨rfl,right_mem_uIcc⟩,left_mem_Icc.mpr hy,rfl⟩
    ((isConnected_Icc hy).prod isConnected_singleton)

def Visit (γ : ℝ → ℂ) (δ : ℝ) (x : Pt) : Prop :=
  x.1 ∈ Icc (0:ℝ) D.m ∧ x.2 ∈ Ioo (0:ℝ) 1 ∧ chord γ x.1 x.2 < δ

/-- Uniform in the choice of both visits, with no comparison
between their heights or their first coordinates. -/
theorem route_clear (c : Curve γ) :
    ∃ δ > 0, ∀ x y, Visit D γ δ x → Visit D γ δ y →
      ∀ t ∈ route x y, ¬ Actual D γ t := by
  obtain ⟨r,pr,bound⟩ := reverse_floor D c
  obtain ⟨δ,pδ,small⟩ := horizontal c pr
  have m1 := D.mp.trans D.p1
  have ban (x : Pt) (hx : Visit D γ δ x) (t : Pt)
      (ht : t ∈ Icc 0 x.1 ×ˢ {x.2}) (h : Actual D γ t) : False := by
    have tx : t.1 ∈ Icc 0 x.1 := ht.1
    have eq : t.2 = x.2 := ht.2
    have tm := tx.2.trans hx.1.2
    have lt := small x.1 ⟨hx.1.1,hx.1.2.trans m1.le⟩ x.2
      ⟨hx.2.1.1.le,hx.2.1.2.le⟩ hx.2.2 t.1 ⟨tx.1,tm.trans m1.le⟩
    obtain ⟨_,v,hv,mem,cap,act⟩ := h
    rw [←eq,chord_eq_size act] at lt
    exact not_le.mpr lt (bound _ mem ⟨tx.1,tm⟩ ⟨hv.1.le,hv.2⟩ cap)
  refine ⟨δ,pδ,?_⟩
  rintro x y hx hy t ((u|u)|u) hit
  · exact ban x hx t u hit
  · exact hit.1.ne (show t.1 = 0 from u.1).symm
  exact ban y hy t u hit

open SelectedJump

/-- Cut a compact connected planar test down to the enclosing
domain. No retraction of that domain is necessary. -/
theorem restrict_test {X T : Set Pt} (h : T ⊆ X) (c : IsCompact T) (n : IsConnected T) :
    IsCompact {x : X | x.val ∈ T} ∧ IsConnected {x : X | x.val ∈ T} := by
  haveI := isConnected_iff_connectedSpace.mp n
  haveI := isCompact_iff_compactSpace.mp c
  rw [←range_inclusion h]
  exact ⟨isCompact_range (continuous_inclusion h),isConnected_range (continuous_inclusion h)⟩

/-- The starting test and the two attached continua may change with
the chosen visits. Validity is tested on the *same* connected set
of zeros from the selected window to the new comparison. -/
structure Comparison (D : Diagram) (γ : ℝ → ℂ) (x y : Pt) where
  X : Set Pt
  compact : IsCompact X
  convex : Convex ℝ X
  contains : route x y ⊆ X
  f : X → ℝ
  w : X → ℝ
  d : ℝ
  e : ℝ
  win : Window f w d e
  cont : Continuous f
  iso : Isolated win
  minus : Set X
  plus : Set X
  compM : IsCompact minus
  compP : IsCompact plus
  connM : IsConnected minus
  connP : IsConnected plus
  left : win.left ∈ minus
  right : win.right ∈ plus
  stopM : ∃ u ∈ minus, u.val = x
  stopP : ∃ v ∈ plus, v.val = y
  missM : ∀ u ∈ minus, f u ≠ 0
  missP : ∀ v ∈ plus, f v ≠ 0
  persist : ∀ S : Set X, IsCompact S → IsConnected S → (∀ u ∈ S, f u = 0) →
    (S ∩ start win).Nonempty → ∀ t ∈ S, t.val ∈ route x y → Actual D γ t.val

/-- From a localized jump and protection of the two other legs,
obtain an actual last mark at the detour. -/
theorem reaches_route {x y : Pt} (T : Comparison D γ x y) (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) :
    ∃ t ∈ route x y, Actual D γ t := by
  haveI := isCompact_iff_compactSpace.mp T.compact
  obtain ⟨ct,nt⟩ := restrict_test T.contains (route_compact x y) (route_connected hx hy)
  obtain ⟨u,um,ux⟩ := T.stopM
  obtain ⟨v,vp,vy⟩ := T.stopP
  have xr : u.val ∈ route x y := ux.symm ▸ (show x ∈ route x y from
    Or.inl (Or.inl ⟨right_mem_Icc.mpr hx,rfl⟩))
  have yr : v.val ∈ route x y := vy.symm ▸ (show y ∈ route x y from
    Or.inr ⟨right_mem_Icc.mpr hy,rfl⟩)
  obtain ⟨S,k,n,z,first,t,mem,last⟩ :=
    detour T.win (LocalDegree.convex_liftable T.convex T.win.left) T.cont T.iso
      T.compM T.compP ct T.connM T.connP nt T.left T.right
      ⟨u,um,xr⟩ ⟨v,yr,vp⟩ T.missM T.missP
  exact ⟨_,last,T.persist S k n z first t mem last⟩

/-- Conditional upper exclusion. The two auxiliary visits need
neither a common limit nor common choices as the scale decreases. -/
theorem no_upper (c : Curve γ)
    (tests : ∀ δ > 0, ∃ x y, Visit D γ δ x ∧ Visit D γ δ y ∧
      Nonempty (Comparison D γ x y)) : False := by
  obtain ⟨δ,hδ,ban⟩ := route_clear D c
  obtain ⟨x,y,hx,hy,⟨T⟩⟩ := tests δ hδ
  obtain ⟨t,ht,act⟩ := reaches_route D T hx.1.1 hy.1.1
  exact ban x y hx hy t ht act

end SquarePeg.ProbeEnd
end
