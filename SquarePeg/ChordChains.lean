import SquarePeg.EndpointColors
import SquarePeg.SlitIndex

/-!
# Chains of chords through shared endpoints

A link preserves the initial endpoint or preserves the terminal
endpoint. The set of chords need not be connected in the plane.
Near a point with no incident chord, a slit comparison supplies
both projections of a straddling set in every smaller window.
-/

namespace SquarePeg.ChordChains

open Set Relation Exchange

variable {C : ℝ → ℝ → Prop} {S : Set ℝ}

/-- Every smaller outer window admits all sufficiently near incoming
starts and outgoing ends, with a straddling chord for each. -/
def Passage (C : ℝ → ℝ → Prop) (p : ℝ) : Prop :=
  ∀ a b, a < p → p < b → ∃ l r, l < p ∧ p < r ∧
    (∀ x ∈ Ioo l p, ∃ y ∈ Ioo p b, C x y) ∧
    (∀ y ∈ Ioo p r, ∃ x ∈ Ioo a p, C x y)

/-- Convert the physical slit calculation to shared endpoints.
An axis point of the weak sign may be a genuine contact. -/
theorem passage_of_reading {W : Set (ℝ × ℝ)} {U V : ℝ} {p : ℝ}
    (hu : 0 < U) (hv : 0 < V) (N : ℝ × ℝ → ℤ) (hc : ContinuousOn N W)
    (left : Ioc 0 U ×ˢ {0} ⊆ W) (right : {0} ×ˢ Ioc 0 V ⊆ W)
    (diff : N (U,0) ≠ N (0,V))
    (cert : ∀ x ∈ Ioc 0 U, ∀ y ∈ Ioc 0 V, (x,y) ∉ W → C (p-x) (p+y)) :
    Passage C p := by
  intro a b ha hb
  let u := min U ((p-a)/2)
  let v := min V ((b-p)/2)
  have h₁ : u ∈ Ioc 0 U := ⟨lt_min hu (by linarith),min_le_left _ _⟩
  have h₂ : v ∈ Ioc 0 V := ⟨lt_min hv (by linarith),min_le_left _ _⟩
  have h₃ : a < p-u := by linarith [show u ≤ (p-a)/2 from min_le_right _ _]
  have h₄ : p+v < b := by linarith [show v ≤ (b-p)/2 from min_le_right _ _]
  obtain ⟨d,hd,du,dv,f,g⟩ := SlitIndex.fiber_violation N hc left right diff u v h₁ h₂
  refine ⟨p-d,p+d,by linarith,by linarith,?_,?_⟩
  · rintro t ⟨ht,hp⟩
    have hx : p-t ∈ Ioo 0 d := ⟨by linarith,by linarith⟩
    obtain ⟨y,⟨hy,vy⟩,h⟩ := f _ hx
    refine ⟨p+y,⟨by linarith,by linarith⟩,?_⟩
    simpa using cert (p-t) ⟨hx.1,hx.2.le.trans (du.trans h₁.2)⟩ y ⟨hy,vy.trans h₂.2⟩ h
  · rintro t ⟨hp,ht⟩
    have hy : t-p ∈ Ioo 0 d := ⟨by linarith,by linarith⟩
    obtain ⟨x,⟨hx,ux⟩,h⟩ := g _ hy
    refine ⟨p-x,⟨by linarith,by linarith⟩,?_⟩
    simpa using cert x ⟨hx,ux.trans h₁.2⟩ (t-p) ⟨hy.1,hy.2.le.trans (dv.trans h₂.2)⟩ h

/-- The colors are disjoint on each projection separately. There
is no requirement that the color at a start agree with its color
when used as an end. -/
theorem no_split {p : ℝ} (h : Passage C p) (U V : Bool → Set ℝ)
    (hu : ∀ i, IsOpen (U i)) (hv : ∀ i, IsOpen (V i))
    (du : Disjoint (U false) (U true)) (dv : Disjoint (V false) (V true))
    (paint : ∀ x y, C x y → ∃ i, x ∈ U i ∧ y ∈ V i)
    (near : ∀ i a b, a < p → p < b →
       ∃ x ∈ U i, ∃ y ∈ V i, a < x ∧ x < y ∧ y < b) : False := by
  obtain ⟨l,r,hl,hr,f,g⟩ := h (p-1) (p+1) (by linarith) (by linarith)
  apply endpoint_colors U V hu hv du dv (a := l) (p := p) (b := r) _ _ _ (fun i => near i l r hl hr)
  · intro x hx
    obtain ⟨y,_,hy⟩ := f x hx
    obtain ⟨i,hi,_⟩ := paint x y hy
    cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · intro y hy
    obtain ⟨x,_,hx⟩ := g y hy
    obtain ⟨i,_,hi⟩ := paint x y hx
    cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · obtain ⟨l',_,hl',_,f',_⟩ := h l r hl hr
    obtain ⟨x,hx,hp⟩ := exists_between (max_lt hl hl')
    obtain ⟨y,hy,hxy⟩ := f' x ⟨(max_lt_iff.mp hx).2,hp⟩
    obtain ⟨i,hi,hj⟩ := paint x y hxy
    exact ⟨i,⟨x,⟨(max_lt_iff.mp hx).1,hp⟩,hi⟩,⟨y,hy,hj⟩⟩

/-- An open interval of positions carries chords in every subinterval. -/
def Frequent (C : ℝ → ℝ → Prop) (S : Set ℝ) : Prop :=
  ∀ a b : ℝ, a < b → Ioo a b ⊆ S → ∃ x y, a < x ∧ x < y ∧ y < b ∧ C x y

theorem single_color (hs : IsOpen S) (hc : IsPreconnected S)
    (freq : Frequent C S)
    (pass : ∀ p ∈ S, (∀ t, ¬ C p t) → (∀ t, ¬ C t p) → Passage C p)
    (U V : Bool → Set ℝ)
    (hu : ∀ i, IsOpen (U i)) (hv : ∀ i, IsOpen (V i))
    (du : Disjoint (U false) (U true)) (dv : Disjoint (V false) (V true))
    (paint : ∀ x y, C x y → ∃ i, x ∈ U i ∧ y ∈ V i)
    (both : ∀ i, (S ∩ U i).Nonempty) : False := by
  have all : S ⊆ closure (U false) ∪ closure (U true) := by
    rw [← closure_union]
    intro x hx
    apply mem_closure_iff.mpr
    intro T ht hxt
    obtain ⟨a,b,hab,sub⟩ := (ht.inter hs).exists_Ioo_subset ⟨x,hxt,hx⟩
    obtain ⟨u,v,ha,huv,hb,h⟩ := freq a b hab (sub.trans inter_subset_right)
    obtain ⟨i,hi,_⟩ := paint u v h
    refine ⟨u,(sub ⟨ha,huv.trans hb⟩).1,?_⟩
    cases i
    · exact Or.inl hi
    · exact Or.inr hi
  obtain ⟨p,hp,h0,h1⟩ := isPreconnected_closed_iff.mp hc _ _ isClosed_closure isClosed_closure
    all ((both false).mono (inter_subset_inter_right _ subset_closure))
      ((both true).mono (inter_subset_inter_right _ subset_closure))
  have near (i : Bool) (a b : ℝ) (ha : a < p) (hb : p < b) :
      ∃ x ∈ U i, ∃ y ∈ V i, a < x ∧ x < y ∧ y < b := by
    have hi : p ∈ closure (U i) := by cases i <;> assumption
    have hit := mem_closure_iff.mp hi _ (isOpen_Ioo.inter hs) ⟨⟨ha,hb⟩,hp⟩
    obtain ⟨l,r,hlr,sub⟩ := ((isOpen_Ioo.inter hs).inter (hu i)).exists_Ioo_subset hit
    obtain ⟨x,y,lx,xy,yr,hxy⟩ := freq l r hlr (by intro t ht; exact (sub ht).1.2)
    obtain ⟨⟨hx,_⟩,hxi⟩ := sub (show x ∈ Ioo l r from ⟨lx,xy.trans yr⟩)
    obtain ⟨j,hxj,hyj⟩ := paint x y hxy
    have ij : i = j := by
      cases i <;> cases j
      · rfl
      · exact (Set.disjoint_left.mp du hxi hxj).elim
      · exact (Set.disjoint_left.mp du hxj hxi).elim
      · rfl
    subst j
    exact ⟨x,hxi,y,hyj,hx.1,xy,(sub ⟨lx.trans xy,yr⟩).1.1.2⟩
  have miss (T : Bool → Set ℝ) (ho : ∀ i, IsOpen (T i))
      (dt : Disjoint (T false) (T true)) (i : Bool) (hi : p ∈ T i)
      (proj : ∀ j a b, a < p → p < b → (Ioo a b ∩ T j).Nonempty) : False := by
    obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((ho i).mem_nhds hi)
    obtain ⟨x,hx,hx'⟩ := proj (!i) a b ha hb
    cases i
    · exact Set.disjoint_left.mp dt (sub hx) hx'
    · exact Set.disjoint_left.mp dt hx' (sub hx)
  apply no_split (pass p hp _ _) U V hu hv du dv paint near
  · intro t ht
    obtain ⟨i,hi,_⟩ := paint p t ht
    refine miss U hu du i hi ?_
    intro j a b ha hb
    obtain ⟨x,hx,y,_,ax,xy,yb⟩ := near j a b ha hb
    exact ⟨x,⟨ax,xy.trans yb⟩,hx⟩
  · intro t ht
    obtain ⟨i,_,hi⟩ := paint t p ht
    refine miss V hv dv i hi ?_
    intro j a b ha hb
    obtain ⟨x,_,y,hy,ax,xy,yb⟩ := near j a b ha hb
    exact ⟨y,⟨ax.trans xy,yb⟩,hy⟩

def Link (C : ℝ → ℝ → Prop) (u v : ℝ × ℝ) : Prop :=
  C u.1 u.2 ∧ C v.1 v.2 ∧ (u.1 = v.1 ∨ u.2 = v.2)

/-- Any two chords can be joined by finitely many changes of just
one endpoint, always remaining in the given relation. -/
theorem chord_chain (hs : IsOpen S) (hc : IsPreconnected S)
    (inside : ∀ x y, C x y → x ∈ S ∧ y ∈ S) (freq : Frequent C S)
    (row : ∀ x, IsOpen {y | C x y}) (col : ∀ y, IsOpen {x | C x y})
    (pass : ∀ p ∈ S, (∀ t, ¬ C p t) → (∀ t, ¬ C t p) → Passage C p)
    {a b c d : ℝ} (h₁ : C a b) (h₂ : C c d) :
    ReflTransGen (Link C) (a,b) (c,d) := by
  classical
  let f (x y : ℝ) := decide (ReflTransGen (Link C) (a,b) (x,y))
  have same {x y u v : ℝ} (h : C x y) (k : C u v) (m : x = u ∨ y = v) :
      f x y = f u v := by
    apply Bool.eq_iff_iff.mpr
    simp only [f,decide_eq_true_eq]
    exact ⟨fun e => e.tail ⟨h,k,m⟩,fun e => e.tail ⟨k,h,m.imp Eq.symm Eq.symm⟩⟩
  let U (i : Bool) := {x | ∃ y, C x y ∧ f x y = i}
  let V (i : Bool) := {y | ∃ x, C x y ∧ f x y = i}
  have hu (i) : IsOpen (U i) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨y,h,e⟩
    exact ⟨_,fun u k => ⟨y,k,(same k h (Or.inr rfl)).trans e⟩,col y,h⟩
  have hv (i) : IsOpen (V i) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro y ⟨x,h,e⟩
    exact ⟨_,fun v k => ⟨x,k,(same k h (Or.inl rfl)).trans e⟩,row x,h⟩
  have du : Disjoint (U false) (U true) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨y,h,e⟩ ⟨v,k,w⟩
    exact Bool.false_ne_true (e.symm.trans ((same h k (Or.inl rfl)).trans w))
  have dv : Disjoint (V false) (V true) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨x,h,e⟩ ⟨u,k,w⟩
    exact Bool.false_ne_true (e.symm.trans ((same h k (Or.inr rfl)).trans w))
  by_contra hn
  apply single_color hs hc freq pass U V hu hv du dv
    (fun x y h => ⟨f x y,⟨y,h,rfl⟩,⟨x,h,rfl⟩⟩)
  intro i
  cases i
  · exact ⟨c,(inside c d h₂).1,d,h₂,by simp [f,hn]⟩
  · exact ⟨a,(inside a b h₁).1,b,h₁,by simp [f,show ReflTransGen (Link C) (a,b) (a,b) from .refl]⟩

end SquarePeg.ChordChains
