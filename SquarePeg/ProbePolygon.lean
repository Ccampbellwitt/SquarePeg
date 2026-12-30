import SquarePeg.ProbePassage

/-! A diagonal comparison with a neighborhood of the tip removed.
The jump potential is constructed on the actual polygon. It need
not extend across the missing corner. -/
noncomputable section
namespace SquarePeg.ProbePolygon
open Set StripEnds SelectedJump ProbeEnd
open scoped unitInterval

/-- Coordinates are (b,h), with c=b+h. Both gap ends are cut off.
Use the vertical corridor on the left and a sloping edge on the right. -/
structure Cuts where
  α : ℝ
  β : ℝ
  δ : ℝ
  pos : 0 < δ
  first : 0 < α
  order : α + δ < β
  last : β < 1 - δ

variable (D : Cuts)

def region : Set Pt :=
  {x | x.1 ∈ Icc (0:ℝ) 1 ∧ x.2 ∈ Icc D.δ (1-D.δ) ∧
    (x.1 ≤ D.α ∨ D.β ≤ x.1+x.2)}

theorem compact : IsCompact (region D) := by
  have eq : region D = (Icc (0:ℝ) 1 ×ˢ Icc D.δ (1-D.δ)) ∩
      {x : Pt | x.1 ≤ D.α ∨ D.β ≤ x.1+x.2} := by
    ext x
    simp only [region,mem_setOf_eq,mem_inter_iff,mem_prod,and_assoc]
  rw [eq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const (continuous_fst.add continuous_snd)))

theorem gap (x : region D) : x.val.2 ∈ Ioo (0:ℝ) 1 :=
  ⟨D.pos.trans_le x.property.2.1.1,lt_of_le_of_lt x.property.2.1.2
    (sub_lt_self _ D.pos)⟩

theorem span : D.δ < 1-D.δ := by linarith [D.first,D.order,D.last]

def pin : region D :=
  ⟨(0,1-D.δ),⟨le_rfl,zero_le_one⟩,right_mem_Icc.mpr (span D).le,Or.inl D.first.le⟩

/-- Both convex halves of the polygon contain the same pin. -/
theorem liftable : LocalDegree.Liftable (region D) := by
  have star (x : region D) (t : I) :
      (1-t.val) • x.val + t.val • (pin D).val ∈ region D := by
    have h := t.property.1
    have k := sub_nonneg.mpr t.property.2
    rcases x.property with ⟨a,b,c⟩
    rcases (pin D).property with ⟨e,f,_⟩
    refine ⟨convex_Icc (𝕜 := ℝ) _ _ a e k h (sub_add_cancel ..),
      convex_Icc (𝕜 := ℝ) _ _ b f k h (sub_add_cancel ..),?_⟩
    simp only [pin,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rcases c with le|le
    · left
      nlinarith [mul_le_mul_of_nonneg_left le k,mul_nonneg h D.first.le]
    right
    nlinarith [mul_le_mul_of_nonneg_left le k,mul_le_mul_of_nonneg_left D.last.le h]
  let H : I × region D → region D := fun z =>
    ⟨(1-z.1.val) • z.2.val + z.1.val • (pin D).val,star z.2 z.1⟩
  apply Exchange.contraction_lift H (by unfold H; fun_prop) (pin D)
  · intro x; ext <;> simp [H]
  intro x; ext <;> simp [H]

def row : Set Pt := {x | x.1 ∈ Icc D.α (D.β-D.δ) ∧ x.1+x.2 = D.β}

theorem row_sub : row D ⊆ region D := by
  rintro x ⟨⟨l,r⟩,e⟩
  have h := D.first.trans_le l
  exact ⟨⟨h.le,by linarith [D.last,D.pos]⟩,⟨by linarith,by linarith [D.last]⟩,
    Or.inr e.ge⟩

theorem row_test : IsCompact (row D) ∧ IsConnected (row D) := by
  let F : ℝ → Pt := fun b => (b,D.β-b)
  have cf : Continuous F := by unfold F; fun_prop
  have eq : row D = F '' Icc D.α (D.β-D.δ) := by
    ext x
    constructor
    · rintro ⟨m,e⟩
      exact ⟨x.1,m,Prod.ext rfl (show D.β-x.1 = x.2 by linarith)⟩
    rintro ⟨b,m,rfl⟩
    exact ⟨m,show b+(D.β-b) = D.β by ring⟩
  rw [eq]
  exact ⟨isCompact_Icc.image cf,
    (isConnected_Icc (by linarith [D.order] : D.α ≤ D.β-D.δ)).image _ cf.continuousOn⟩

private def Across (R : Set Pt) (a b : Pt) :=
  ∃ S ⊆ R, IsCompact S ∧ IsConnected S ∧ a ∈ S ∧ b ∈ S

private theorem Across.then_to {R : Set Pt} {a b c : Pt} (m : Across R a b)
    (n : Across R b c) : Across R a c := by
  obtain ⟨S,s,k,h,p,q⟩ := m
  obtain ⟨T,t,l,i,u,v⟩ := n
  exact ⟨_,union_subset s t,k.union l,h.union ⟨b,q,u⟩ i,Or.inl p,Or.inr v⟩

private theorem Across.rev {R : Set Pt} {a b : Pt} (m : Across R a b) : Across R b a := by
  obtain ⟨S,s,k,h,p,q⟩ := m
  exact ⟨S,s,k,h,q,p⟩

private theorem straight {R : Set Pt} {a b : ℝ} (F : ℝ → Pt) (cf : Continuous F)
    (le : a ≤ b) (sub : ∀ r ∈ Icc a b, F r ∈ R) : Across R (F a) (F b) :=
  ⟨F '' Icc a b,image_subset_iff.mpr sub,isCompact_Icc.image cf,
    (isConnected_Icc le).image _ cf.continuousOn,
    mem_image_of_mem F (left_mem_Icc.mpr le),mem_image_of_mem F (right_mem_Icc.mpr le)⟩

def floor (x : Pt) := x.2 = D.δ ∨ x.2 = 1-D.δ

def inner (x : Pt) := x.1 = D.α ∧ x.1+x.2 ≤ D.β

def rim : Set Pt := {x | inner D x ∨ x.1 = 0 ∨ x.1 = 1 ∨ floor D x}

/-- The complementary route runs down the vertical lip, left to
the first support edge, across the upper floor, then back along
the remaining lower floor. All six segments avoid the notch. -/
theorem rim_test : ∃ S ⊆ region D ∩ rim D, IsCompact S ∧ IsConnected S ∧
    (D.α,D.β-D.α) ∈ S ∧ (D.β-D.δ,D.δ) ∈ S := by
  have h := D.first
  have i := D.order
  have j := D.last
  have k := D.pos
  let B := region D ∩ rim D
  have one : Across B (D.α,D.δ) (D.α,D.β-D.α) := by
    apply straight (fun t => (D.α,t)) (by fun_prop) (by linarith)
    rintro r ⟨p,q⟩
    exact ⟨⟨⟨h.le,by dsimp; linarith⟩,⟨p,by dsimp; linarith⟩,Or.inl le_rfl⟩,
      Or.inl ⟨rfl,by dsimp; linarith⟩⟩
  have two : Across B (0,D.δ) (D.α,D.δ) := by
    apply straight (fun t => (t,D.δ)) (by fun_prop) h.le
    rintro r ⟨p,q⟩
    exact ⟨⟨⟨p,by dsimp; linarith⟩,⟨le_rfl,(span D).le⟩,Or.inl q⟩,
      Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  have three : Across B (0,D.δ) (0,1-D.δ) := by
    apply straight (fun t => (0,t)) (by fun_prop) (span D).le
    intro r mr
    exact ⟨⟨⟨le_rfl,zero_le_one⟩,mr,Or.inl h.le⟩,Or.inr (Or.inl rfl)⟩
  have four : Across B (0,1-D.δ) (1,1-D.δ) := by
    apply straight (fun t => (t,1-D.δ)) (by fun_prop) zero_le_one
    intro r mr
    exact ⟨⟨mr,⟨(span D).le,le_rfl⟩,Or.inr (by dsimp; linarith [mr.1])⟩,
      Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have five : Across B (1,D.δ) (1,1-D.δ) := by
    apply straight (fun t => (1,t)) (by fun_prop) (span D).le
    intro r mr
    exact ⟨⟨⟨zero_le_one,le_rfl⟩,mr,Or.inr (by dsimp; linarith [mr.1])⟩,
      Or.inr (Or.inr (Or.inl rfl))⟩
  have six : Across B (D.β-D.δ,D.δ) (1,D.δ) := by
    apply straight (fun t => (t,D.δ)) (by fun_prop) (by linarith)
    rintro r ⟨p,q⟩
    exact ⟨⟨⟨by dsimp; linarith,q⟩,⟨le_rfl,(span D).le⟩,Or.inr (by dsimp; linarith)⟩,
      Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  exact ((((one.rev.then_to two.rev).then_to three).then_to four).then_to five.rev).then_to six.rev

def edge : Set (region D) := {x | x.val ∈ row D}

theorem edge_info : IsClosed (edge D) ∧ IsConnected (edge D) := by
  have h := restrict_test (row_sub D) (row_test D).1 (row_test D).2
  exact ⟨h.1.isClosed,h.2⟩

def enter : region D :=
  ⟨(D.α,D.β-D.α),row_sub D
    ⟨⟨le_rfl,by dsimp; linarith [D.order]⟩,by dsimp; ring⟩⟩

def leave : region D :=
  ⟨(D.β-D.δ,D.δ),row_sub D
    ⟨⟨by dsimp; linarith [D.order],le_rfl⟩,by dsimp; ring⟩⟩

/-- On the full starting edge, two intervals of opposite crossing
signs become one window under a continuous change of coordinate.
The units are 1/10000 of the outgoing radius. -/
def fold (t : ℝ) := min t (12027-t)

theorem fold_window (t : ℝ) :
    fold t ∈ Ioo (4989:ℝ) 4993 ↔ t ∈ Ioo (4989:ℝ) 4993 ∨ t ∈ Ioo (7034:ℝ) 7038 := by
  simp only [fold,mem_Ioo,lt_min_iff,min_lt_iff]
  constructor
  · rintro ⟨⟨l,r⟩,h|h⟩
    · exact Or.inl ⟨l,h⟩
    exact Or.inr ⟨by linarith,by linarith⟩
  rintro (⟨p,q⟩|⟨p,q⟩)
  · exact ⟨⟨p,by linarith⟩,Or.inl q⟩
  exact ⟨⟨by linarith,by linarith⟩,Or.inr (by linarith)⟩

def chosen (w : region D → ℝ) := edge D ∩ w ⁻¹' Ioo (-5127:ℝ) (-5123)
def pair (w : region D → ℝ) :=
  edge D ∩ w ⁻¹' (Ioo (4989:ℝ) 4993 ∪ Ioo (7034:ℝ) 7038)

variable {D} {γ : ℝ → ℂ}

/-- Data at one cutoff. The first residual is at A and the second
at the opposite corner J. The last three fields concern only
possible returns on a single compact connected set of zeros. -/
structure Data (D : Cuts) (γ : ℝ → ℂ) where
  f : region D → ℝ
  g : region D → ℝ
  w : region D → ℝ
  cf : Continuous f
  cg : Continuous g
  cw : Continuous w
  hitA : ∀ x, f x = 0 ↔ other γ x.val ∈ range γ
  hitJ : ∀ x, g x = 0 ↔ apex γ x.val ∈ range γ
  lo : w (enter D) < -5127
  hi : -5123 < w (leave D)
  leftA : ∀ x ∈ edge D, w x = -5127 → f x < 0
  rightA : ∀ x ∈ edge D, w x = -5123 → 0 < f x
  leftJ : ∀ x ∈ edge D, w x = 4989 ∨ w x = 7038 → 0 < g x
  rightJ : ∀ x ∈ edge D, w x = 4993 ∨ w x = 7034 → g x < 0
  stays : ¬ Spans g (pair D w) (edge D \ pair D w)
  returns : ∀ S : Set (region D), IsCompact S → IsConnected S → (∀ x ∈ S, f x = 0) →
    (S ∩ chosen D w).Nonempty → ∀ x ∈ S, x ∈ edge D \ chosen D w → w x ∈ Ioo (5000:ℝ) 6800
  avoid : ∀ S : Set (region D), IsCompact S → IsConnected S → (∀ x ∈ S, f x = 0) →
    (S ∩ chosen D w).Nonempty → ∀ x ∈ S, ¬ inner D x.val ∧ x.val.1 ≠ 0 ∧ x.val.1 ≠ 1

variable (R : Data D γ)

/-- The two possible returns of the second residual use one jump
on the whole edge. The endpoints can occur in either parameter order. -/
theorem no_return (c : Curve γ) (miss : ¬ Exchange.HasCenteredSquare (range γ)) :
    ¬ Spans R.f (chosen D R.w) (edge D \ chosen D R.w) := by
  haveI := isCompact_iff_compactSpace.mp (compact D)
  rintro ⟨S,k,n,z,m,b,bs,hb⟩
  obtain ⟨a,ha,h⟩ := m
  have neg : R.w a ∈ Ioo (-5127:ℝ) (-5123) := h.2
  have pos := R.returns S k n z ⟨a,ha,h⟩ b bs hb
  let W : Window (fun x => -R.g x) (fun x => fold (R.w x)) 4989 4993 :=
    { K := edge D
      left := a
      right := b
      closed := (edge_info D).1
      conn := (edge_info D).2
      p := h.1
      q := hb.1
      cont := R.cw.min (continuous_const.sub R.cw)
      lo := lt_of_le_of_lt (min_le_left _ _) (by linarith [neg.2])
      order := by norm_num
      hi := lt_min (by linarith [pos.1]) (by linarith [pos.2])
      low := by
        intro x hx e
        refine neg_lt_zero.mpr (R.leftJ x hx ?_)
        unfold fold at e
        rcases min_choice (R.w x) (12027 - R.w x) with h|h
        · exact Or.inl (h.symm.trans e)
        exact Or.inr (by linarith [h.symm.trans e])
      high := by
        intro x hx e
        refine neg_pos.mpr (R.rightJ x hx ?_)
        unfold fold at e
        rcases min_choice (R.w x) (12027 - R.w x) with h|h
        · exact Or.inl (h.symm.trans e)
        exact Or.inr (by linarith [h.symm.trans e]) }
  have eq : start W = pair D R.w := by
    ext u
    exact and_congr_right (fun _ => fold_window (R.w u))
  have iso : Isolated W := by
    unfold Isolated
    rw [eq]
    rintro ⟨U,ku,nu,zu,u,v⟩
    exact R.stays ⟨U,ku,nu,fun y hy => neg_eq_zero.mp (zu y hy),u,v⟩
  obtain ⟨U,_,_,g,_,x,hx,s⟩ := transport W (liftable D) R.cg.neg iso k.isClosed
    n.isPreconnected ha bs
  exact miss (on_diagonal c (gap D x) ((R.hitJ _).mp (neg_eq_zero.mp (g x hx)))
    ((R.hitA _).mp (z x s)))

/-- With no square, some compact connected set of first-residual
zeros reaches one of the two gap floors from the selected seed box. -/
theorem reaches_floor (c : Curve γ) (miss : ¬ Exchange.HasCenteredSquare (range γ)) :
    Spans R.f (chosen D R.w) {x | floor D x.val} := by
  haveI := isCompact_iff_compactSpace.mp (compact D)
  let W : Window R.f R.w (-5127) (-5123) :=
    { K := edge D
      left := enter D
      right := leave D
      closed := (edge_info D).1
      conn := (edge_info D).2
      p := ⟨⟨le_rfl,by dsimp [enter]; linarith [D.order]⟩,by dsimp [enter]; ring⟩
      q := ⟨⟨by dsimp [leave]; linarith [D.order],le_rfl⟩,by dsimp [leave]; ring⟩
      cont := R.cw
      lo := R.lo
      order := by norm_num
      hi := R.hi
      low := R.leftA
      high := R.rightA }
  obtain ⟨T,sub,k,n,l,r⟩ := rim_test D
  obtain ⟨kt,nt⟩ := restrict_test (show T ⊆ region D from fun x h => (sub h).1) k n
  have iso : Isolated W := no_return R c miss
  obtain ⟨S,ks,ns,z,m,x,hx,xt⟩ := transport W (liftable D) R.cf iso kt.isClosed
    nt.isPreconnected l r
  have h := R.avoid S ks ns z m x hx
  refine ⟨S,ks,ns,z,m,x,hx,?_⟩
  rcases (sub xt).2 with e|e|e|e
  · exact (h.1 e).elim
  · exact (h.2.1 e).elim
  · exact (h.2.2 e).elim
  exact e

end SquarePeg.ProbePolygon
end
