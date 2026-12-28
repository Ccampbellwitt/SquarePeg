import SquarePeg.PairedDepthsPriorSigns
import SquarePeg.PairedDepthsLabelRun

/-!
# An interval with both endpoint directions on a single signed shift

In the second alternative the two retreats at common outer marks
are ordered. The intervening negative run has stationary endpoints
with opposite signs. It does not require the two original placements
to lie on different sheets of an angle lift.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.ShiftLine
open Set

variable {f g F G : ℝ → ℝ} {L T a s t h H u v y : ℝ} {E : Set DepthTriple}

def PositiveArc (f g : ℝ → ℝ) (E : Set DepthTriple) : Prop :=
  ∃ s t h m, (s,t,h) ∈ E ∧ h ≤ m ∧ m < min s t ∧ SignArc (A f g s t) (B f g s t) h m

theorem endpoint_arc (l : CornerLift (innerVector f g) L)
    (cf : Continuous f) (cg : Continuous g) (size : max s t ≤ L)
    (i : NonnegativeInner f g (s,t,h)) (gap : 0 < outerGap f g (s,t,h))
    (p : Prior f g (s,t,h) y) (past : y < min s t)
    (e : (leftShare f g (s,t,h) = 0 ∧ 0 < A f g s t y) ∨
      (leftShare f g (s,t,h) = 1 ∧ A f g s t y < 0)) :
    SignArc (A f g s t) (B f g s t) h y := by
  have nz (z) (hz : z ∈ Icc h y) :=
    nonzero l size (i.pos.le.trans hz.1) (hz.2.trans_lt past)
  apply sign_arc (continuous_A cf cg s t) (continuous_B cf cg s t) p.1 nz
    (fun z hz => by rw [sum]; exact p.2.2.2 z hz)
  have endzero := (sum f g s t y).trans p.2.2.1
  rcases e with ⟨lo,pos⟩|⟨hi,neg⟩
  · have z := (div_eq_iff gap.ne').mp lo
    rw [zero_mul] at z
    exact .inl ⟨by rw [(at_inner i).1]; exact z.le,by linarith only [endzero,pos]⟩
  have z := (div_eq_iff gap.ne').mp hi
  rw [one_mul] at z
  have same : A f g s t h = outerGap f g (s,t,h) := (at_inner i).1.trans z
  exact .inr ⟨by linarith only [same,at_sum i],neg.le⟩

theorem label_pair (l : CornerLift (innerVector f g) L)
    (cf : Continuous f) (cg : Continuous g) (all : AllShares f g E)
    (size : ∀ p ∈ E, cutoff p ≤ L)
    (past : ∀ p ∈ E, ∀ y, Prior f g p y → y < min p.1 p.2.1)
    (lo : (s,t,h) ∈ E) (hi : (s,t,H) ∈ E) (hh : h ≤ H)
    (p : Prior f g (s,t,h) u) (q : Prior f g (s,t,H) v)
    (opp : A f g s t u * A f g s t v < 0) (no : ¬ PositiveArc f g E) :
    h < H ∧ InsideRun f g s t h H ∧ Labelled f g s t h H := by
  have m := max_lt (past _ lo _ p) (past _ hi _ q)
  have low := p.1.trans (le_max_left u v)
  have no' : ¬ SignArc (A f g s t) (B f g s t) h (max u v) :=
    fun k => no ⟨s,t,h,max u v,lo,low,m,k⟩
  obtain ⟨σ,lab⟩ := root_label (continuous_A cf cg _ _) (continuous_B cf cg _ _)
    (fun y hy => nonzero l (size _ lo) ((all.inner _ lo).pos.le.trans hy.1) (hy.2.trans_lt m)) no'
  have endpt := lab.opposite le_rfl hh p.1 q.1 (le_max_left _ _) (le_max_right _ _)
    ((sum _ _ _ _ _).trans p.2.2.1) ((sum _ _ _ _ _).trans q.2.2.1)
    (fun y hy => by rw [sum]; exact p.2.2.2 y hy)
    (fun y hy => by rw [sum]; exact q.2.2.2 y hy) opp
  have strict := hh.lt_of_ne (by rintro rfl; exact endpt.not_le (mul_self_nonneg _))
  have sub := Icc_subset_Icc (le_refl h) (q.1.trans (le_max_right u v))
  have tag : Labelled f g s t h H := ⟨σ,⟨lab.cont,fun y hy => lab.nz y (sub hy),
    fun y hy => lab.agree y (sub hy)⟩,endpt⟩
  exact ⟨strict,tag.inside l cf cg (size _ lo) strict (all.inner _ lo) (all.inner _ hi)
    (sub_pos.mp (all.positive _ hi)),tag⟩

theorem dichotomy (l : CornerLift (innerVector f g) L)
    (cf : Continuous f) (cg : Continuous g) (all : AllShares f g E)
    (size : ∀ p ∈ E, cutoff p ≤ L) (exists_root : ∀ p ∈ E, ∃ y, Prior f g p y)
    (past : ∀ p ∈ E, ∀ y, Prior f g p y → y < min p.1 p.2.1) :
    PositiveArc f g E ∨ ∃ s t h H, (s,t,h) ∈ E ∧ (s,t,H) ∈ E ∧
      h < H ∧ InsideRun f g s t h H ∧ Labelled f g s t h H := by
  by_cases no : PositiveArc f g E
  · exact .inl no
  right
  rcases prior_signs l cf cg all size exists_root past with ⟨s,t,h,y,hp,p,e⟩|
    ⟨s,t,h,H,u,v,lo,hi,p,q,n,r,_⟩
  · exact False.elim (no ⟨s,t,h,y,hp,p.1,past _ hp _ p,endpoint_arc l cf cg (size _ hp)
      (all.inner _ hp) (all.positive _ hp) p (past _ hp _ p) e⟩)
  rcases le_total h H with small|big
  · exact ⟨s,t,h,H,lo,hi,label_pair l cf cg all size past lo hi small p q
      (mul_neg_of_neg_of_pos n r) no⟩
  exact ⟨s,t,H,h,hi,lo,label_pair l cf cg all size past hi lo big q p
    (mul_neg_of_pos_of_neg r n) no⟩

end SquarePeg.ArcReturn.PairedDepths.ShiftLine
end
