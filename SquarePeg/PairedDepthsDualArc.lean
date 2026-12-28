import SquarePeg.PairedDepthsDualLine

/-! # A second passage on the outer equation at the same shift -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.ShiftLine
open Set

variable {f g F G : ℝ → ℝ} {s t a b h H L T : ℝ}

def OuterArc (f g : ℝ → ℝ) (s t a b : ℝ) : Prop :=
  let l := min (retreatGap f g s t a) (retreatGap f g s t b)
  let r := max (retreatGap f g s t a) (retreatGap f g s t b)
  SignArc (outerA f g s t) (outerB f g s t) l r ∨
    SignArc (-(outerA f g s t)) (-(outerB f g s t)) l r

theorem Excursion.outer_arc (d : Excursion f g s t a b)
    (w : CornerLift (outerVector f g) L) (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g) (size : max s t ≤ 2*T) (tl : 6*T ≤ L)
    (lo : 0 ≤ a) (hi : b < min s t) : OuterArc f g s t a b := by
  let U := retreatGap f g s t
  have nz : ∀ u ∈ uIcc (U a) (U b), ¬ (outerA f g s t u = 0 ∧ outerB f g s t u = 0) := by
    rintro u hu ⟨x,y⟩
    have info := d.dual_marks (u := u) hf hg cf cg size lo hi hu
    have cut : max (s-u) (t-u) < 6*T := info.2.2.1
    have dep : 0 < min (s-u) (t-u) := info.1.trans info.2.1
    obtain ⟨l,r⟩ := max_le_iff.mp (cut.le.trans tl)
    obtain ⟨p,q⟩ := lt_min_iff.mp dep
    change leftChange f (s-u) (t-u) (f (s-u) + g (t-u)) = 0 at x
    change rightChange g (s-u) (t-u) (f (s-u) + g (t-u)) = 0 at y
    exact outer_no_zero (s := s-u) (t := t-u) w ⟨⟨p.le,l⟩,⟨q.le,r⟩,add_pos p q⟩ x y
  have ca : Continuous (outerA f g s t) := by unfold outerA leftChange earlierHeight; fun_prop
  have cb : Continuous (outerB f g s t) := by unfold outerB rightChange earlierHeight; fun_prop
  have x := at_stationary d.returns.1
  have y := at_stationary d.returns.2
  have start := (congrArg₂ (· + ·) x.2.1 x.2.2).trans d.start
  have finish := (congrArg₂ (· + ·) y.2.1 y.2.2).trans d.finish
  have opp := (congrArg₂ (· * ·) x.2.1 y.2.1).trans_lt d.opposite
  have ha : U a ∈ Icc (min (U a) (U b)) (max (U a) (U b)) :=
    ⟨min_le_left _ _,le_max_left _ _⟩
  have hb : U b ∈ Icc (min (U a) (U b)) (max (U a) (U b)) :=
    ⟨min_le_right _ _,le_max_right _ _⟩
  rcases arc_or_run ca cb (l := min (U a) (U b)) (r := max (U a) (U b)) nz ha hb start finish opp with
    pos|⟨i,j,li,ij,jr,_,_,_,_,c,k,ic,ck,kj,g,e⟩
  · exact .inl pos
  exact .inr ⟨c,k,li.trans ic,ck,kj.trans jr,g,e⟩

/-- The endpoints represent the same stationary configurations
on the two equations. Interior points need not correspond. -/
structure OrderedDual (f g F G : ℝ → ℝ) (s t h H a b : ℝ) : Prop where
  lo : h < a
  hi : b < H
  interval : Excursion f g s t a b
  inner_arc : SignArc (-(A f g s t)) (-(B f g s t)) a b
  outer_arc : OuterArc f g s t a b
  order : 0 < (depthAction F G (placement f g s t b) - depthAction F G (placement f g s t a)) *
    (retreatGap f g s t b - retreatGap f g s t a)
  mono : StrictMonoOn (fun y => depthAction F G (s,t,y)) (Icc a b) ∨
    StrictAntiOn (fun y => depthAction F G (s,t,y)) (Icc a b)

theorem InsideRun.ordered (run : InsideRun f g s t h H)
    (w : CornerLift (outerVector f g) L) (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (size : max s t ≤ 2*T) (tl : 6*T ≤ L)
    (hp : 0 < h) (bd : H < min s t) (gap : H < f s + g t) :
    ∃ a b, OrderedDual f g F G s t h H a b := by
  obtain ⟨a,b,ha,bH,d,i⟩ := run.excursion
  exact ⟨a,b,ha,bH,d,i,d.outer_arc w hf hg cf cg size tl (hp.trans ha).le (bH.trans bd),
    negative_order cf cg e j d.lt d.start d.finish d.neg,
    d.reference_action cf cg e j (bH.trans gap)⟩

end SquarePeg.ArcReturn.PairedDepths.ShiftLine
end
