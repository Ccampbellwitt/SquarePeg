import SquarePeg.ProbePolygon

/-! Keep the same actual diagonal as both gap floors recede. The
component comparison uses closed sets, so it also applies to connected
families without parametrizations. -/
noncomputable section
namespace SquarePeg.ProbePolygon
open Set StripEnds SelectedJump ProbeEnd

variable {X : Type*} [MetricSpace X] {K F S : Set X} {x y : X}

/-- All starting points whose component in K reaches the given closed face. -/
def reaches (K F : Set X) : Set X :=
  {x | x ∈ K ∧ (connectedComponentIn K x ∩ F).Nonempty}

theorem reaches_compact (k : IsCompact K) (f : IsClosed F) : IsCompact (reaches K F) := by
  haveI := isCompact_iff_compactSpace.mp k
  let p : K → X := Subtype.val
  let T : Set K := {z | (connectedComponent z ∩ p ⁻¹' F).Nonempty}
  have h : IsClosed T := by
    rw [←isOpen_compl_iff,isOpen_iff_forall_mem_open]
    intro z hz
    have a : ∀ w ∈ ({z} : Set K), Disjoint (connectedComponent w) (p ⁻¹' F) := by
      rintro _ rfl
      exact disjoint_left.mpr (fun y m e => hz ⟨y,m,e⟩)
    obtain ⟨V,cl,sub,miss⟩ := (OuterArc.clopen_separation_iff isClosed_singleton
      (f.preimage continuous_subtype_val)).mpr a
    refine ⟨V,?_,cl.isOpen,sub rfl⟩
    rintro s ms ⟨t,m,e⟩
    exact disjoint_left.mp miss (cl.connectedComponent_subset ms m) e
  have eq : reaches K F = p '' T := by
    ext u
    constructor
    · rintro ⟨m,y,hy,e⟩
      rw [connectedComponentIn_eq_image m] at hy
      obtain ⟨t,ht,rfl⟩ := hy
      exact ⟨⟨u,m⟩,⟨t,ht,e⟩,rfl⟩
    rintro ⟨z,⟨t,ht,e⟩,rfl⟩
    refine ⟨z.property,p t,?_,e⟩
    rw [connectedComponentIn_eq_image (show p z ∈ K from z.property)]
    exact ⟨t,ht,rfl⟩
  rw [eq]
  exact h.isCompact.image continuous_subtype_val

/-- Clip an arbitrary connected set at a level of a continuous
height. Only the portion on or above that level has to lie in K. -/
theorem clip {h : X → ℝ} {a : ℝ} (ch : Continuous h) (k : IsCompact K)
    (above : ∀ z ∈ K, a ≤ h z) (con : IsPreconnected S)
    (kept : ∀ z ∈ S, a ≤ h z → z ∈ K)
    (xs : x ∈ S) (xk : x ∈ K) (ys : y ∈ S) (low : h y ≤ a) :
    x ∈ reaches K {z | h z = a} := by
  haveI := isCompact_iff_compactSpace.mp k
  let p : K → X := Subtype.val
  let R := {z : K | h (p z) = a}
  let u : K := ⟨x,xk⟩
  have c : IsClosed R := isClosed_eq (ch.comp continuous_subtype_val) continuous_const
  refine ⟨xk,?_⟩
  rw [connectedComponentIn_eq_image xk]
  by_contra no
  have sep : ∀ v ∈ ({u} : Set K), Disjoint (connectedComponent v) R := by
    rintro _ rfl
    exact disjoint_left.mpr (fun t m e => no ⟨p t,⟨t,m,rfl⟩,e⟩)
  obtain ⟨V,v,incl,off⟩ := (OuterArc.clopen_separation_iff isClosed_singleton c).mpr sep
  let A := p '' V
  let B := (p '' Vᶜ) ∪ {z | h z ≤ a}
  have ca : IsClosed A := k.isClosed.isClosedMap_subtype_val _ v.isClosed
  have cb : IsClosed B :=
    (k.isClosed.isClosedMap_subtype_val _ v.compl.isClosed).union (isClosed_le ch continuous_const)
  have cover : S ⊆ A ∪ B := by
    intro z zs
    rcases le_total (h z) a with l|l
    · exact Or.inr (Or.inr l)
    let w : K := ⟨z,kept z zs l⟩
    by_cases e : w ∈ V
    · exact Or.inl ⟨w,e,rfl⟩
    exact Or.inr (Or.inl ⟨w,e,rfl⟩)
  obtain ⟨_,_,⟨t,tm,rfl⟩,m⟩ := isPreconnected_closed_iff.mp con _ _ ca cb cover
    ⟨x,xs,u,incl rfl,rfl⟩ ⟨y,ys,Or.inr low⟩
  rcases m with ⟨s,sm,e⟩|l
  · exact sm ((Subtype.ext e : s = t).symm ▸ tm)
  exact disjoint_left.mp off tm (le_antisymm l (above _ t.property))

/-- The same compact seed set can contain many points at each
stage. Clipping makes the subsets which reach the faces nested. -/
theorem common {h : X → ℝ} {r : ℕ → ℝ} {J U : Set X} {B : ℕ → Set X}
    (ch : Continuous h) (rr : Antitone r) (cj : IsCompact J)
    (eq : ∀ n, B n = U ∩ {z | r n ≤ h z}) (k : ∀ n, IsCompact (B n))
    (fixed : J ⊆ B 0)
    (hit : ∀ n, (J ∩ reaches (B n) {z | h z = r n}).Nonempty) :
    ∃ z ∈ J, ∀ n, z ∈ reaches (B n) {u | h u = r n} := by
  let T := fun n => J ∩ reaches (B n) {z | h z = r n}
  have ct (n) : IsCompact (T n) :=
    cj.inter (reaches_compact (k n) (isClosed_eq ch continuous_const))
  have sub (n) : T (n+1) ⊆ T n := by
    rintro z ⟨m,u,y,hy,e⟩
    have prev : z ∈ B n := by
      have a := fixed m
      rw [eq] at a ⊢
      exact ⟨a.1,(rr (Nat.zero_le n)).trans a.2⟩
    refine ⟨m,clip ch (k n) ?_ isPreconnected_connectedComponentIn ?_
      (mem_connectedComponentIn u) prev hy ?_⟩
    · intro a ha
      rw [eq] at ha
      exact ha.2
    · intro a ha l
      have b := connectedComponentIn_subset _ _ ha
      rw [eq] at b ⊢
      exact ⟨b.1,l⟩
    exact (show h y = r (n+1) from e).trans_le (rr (Nat.le_succ n))
  obtain ⟨z,m⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T sub hit (ct 0) (fun n => (ct n).isClosed)
  exact ⟨z,(mem_iInter.mp m 0).1,fun n => (mem_iInter.mp m n).2⟩

/-- Physical A hits in the diagonal polygon. -/
def locus (D : Cuts) (γ : ℝ → ℂ) : Set Pt :=
  {t | t ∈ region D ∧ other γ t ∈ range γ}

def depth (x : Pt) := min x.2 (1-x.2)

variable {D : Cuts} {γ : ℝ → ℂ}

theorem floor_iff {t : Pt} (h : t ∈ region D) : floor D t ↔ depth t = D.δ := by
  have a := h.2.1.1
  have b := h.2.1.2
  have e : D.δ ≤ 1-t.2 := by linarith
  unfold floor depth
  constructor
  · rintro (m|m)
    · rw [min_eq_left (m.le.trans e),m]
    rw [min_eq_right (by linarith : 1-t.2 ≤ t.2)]
    linarith
  intro m
  rcases min_choice t.2 (1-t.2) with l|r
  · exact Or.inl (l.symm.trans m)
  exact Or.inr (by linarith)

variable (R : Data D γ)

theorem locus_compact (test : Data D γ) : IsCompact (locus D γ) := by
  haveI := isCompact_iff_compactSpace.mp (compact D)
  have eq : locus D γ = Subtype.val '' {x | test.f x = 0} := by
    ext t
    constructor
    · rintro ⟨m,e⟩
      exact ⟨⟨t,m⟩,(test.hitA _).mpr e,rfl⟩
    rintro ⟨x,z,rfl⟩
    exact ⟨x.property,(test.hitA _).mp z⟩
  rw [eq]
  exact (isClosed_eq test.cf continuous_const).isCompact.image continuous_subtype_val

def seeds := Subtype.val '' (chosen D R.w ∩ {x | R.f x = 0})

theorem seeds_compact : IsCompact (seeds R) := by
  haveI := isCompact_iff_compactSpace.mp (compact D)
  have eq : chosen D R.w ∩ {x | R.f x = 0} =
      (edge D ∩ R.w ⁻¹' Icc (-5127:ℝ) (-5123)) ∩ {x | R.f x = 0} := by
    ext x
    constructor
    · rintro ⟨⟨m,l,h⟩,z⟩
      exact ⟨⟨m,l.le,h.le⟩,z⟩
    rintro ⟨⟨m,l,h⟩,z⟩
    exact ⟨⟨m,lt_of_le_of_ne l (fun e => (R.leftA _ m e.symm).ne z),
      lt_of_le_of_ne h (fun e => (R.rightA _ m e).ne' z)⟩,z⟩
  unfold seeds
  rw [eq]
  exact (((edge_info D).1.inter (isClosed_Icc.preimage R.cw)).inter
    (isClosed_eq R.cf continuous_const)).isCompact.image continuous_subtype_val

theorem seeded_visit (c : Curve γ) (miss : ¬ Exchange.HasCenteredSquare (range γ)) :
    (seeds R ∩ reaches (locus D γ) {t | depth t = D.δ}).Nonempty := by
  obtain ⟨S,_,n,z,⟨x,hx,i⟩,y,hy,e⟩ := reaches_floor R c miss
  have sub : Subtype.val '' S ⊆ locus D γ := by
    rintro _ ⟨a,m,rfl⟩
    exact ⟨a.property,(R.hitA _).mp (z a m)⟩
  have p := mem_image_of_mem (f := Subtype.val) hx
  have q := mem_image_of_mem (f := Subtype.val) hy
  have conn := n.image _ continuous_subtype_val.continuousOn
  exact ⟨x.val,⟨x,⟨i,z _ hx⟩,rfl⟩,sub p,y.val,
    conn.isPreconnected.subset_connectedComponentIn p sub q,(floor_iff y.property).mp e⟩

/-- Keep the sloping edge and seed window fixed as the floors recede. -/
structure Sequence (γ : ℝ → ℂ) where
  D : ℕ → Cuts
  test : ∀ n, Data (D n) γ
  first : ∀ n, (D n).α = (D 0).α
  last : ∀ n, (D n).β = (D 0).β
  dec : Antitone fun n => (D n).δ
  fixed : ∀ n, seeds (test n) = seeds (test 0)

variable (W : Sequence γ)

theorem locus_eq (n : ℕ) :
    locus (W.D n) γ = {t : Pt | t.1 ∈ Icc (0:ℝ) 1 ∧
      (t.1 ≤ (W.D 0).α ∨ (W.D 0).β ≤ t.1+t.2) ∧ other γ t ∈ range γ} ∩
      {t | (W.D n).δ ≤ depth t} := by
  ext t
  simp only [locus,region,mem_setOf_eq,mem_inter_iff,depth,le_min_iff,
    mem_Icc,W.first n,W.last n]
  have m : t.2 ≤ 1-(W.D n).δ ↔ (W.D n).δ ≤ 1-t.2 := by constructor <;> intro <;> linarith
  rw [m]
  tauto

theorem common_seed (c : Curve γ) (miss : ¬ Exchange.HasCenteredSquare (range γ)) :
    ∃ z ∈ seeds (W.test 0), ∀ n, z ∈ reaches (locus (W.D n) γ)
      {t | depth t = (W.D n).δ} := by
  have ct : Continuous depth := by unfold depth; fun_prop
  refine common ct W.dec (seeds_compact _) (locus_eq W)
    (fun n => locus_compact (W.test n)) ?_ ?_
  · rintro _ ⟨x,⟨_,e⟩,rfl⟩
    exact ⟨x.property,((W.test 0).hitA _).mp e⟩
  intro n
  rw [←W.fixed n]
  exact seeded_visit _ c miss

/-- The actual compact components through this one diagonal can only
grow. Even when the gap end changes they never use a collapsed point
to connect two positive-size configurations. -/
theorem nested (z : Pt) : Monotone fun n => connectedComponentIn (locus (W.D n) γ) z := by
  intro i j hij
  apply connectedComponentIn_mono
  rw [locus_eq W i,locus_eq W j]
  exact inter_subset_inter_right _ fun _ h => le_trans (W.dec hij) h

end SquarePeg.ProbePolygon
end
