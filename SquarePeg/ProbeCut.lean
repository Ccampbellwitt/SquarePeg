import SquarePeg.ExteriorTurn
import SquarePeg.InteriorContacts
import SquarePeg.ProbeSeed

/-! Geometric cut exclusions for the reverse and exterior triangles.
All turns here use two actual marks, with no order hypothesis on them. -/
noncomputable section
namespace SquarePeg.ProbeCut
open Set ChartBundle UpperCarrier StripEnds

variable {γ : ℝ → ℂ} (D : ChartData γ) {t ε : ℝ}

include D in
theorem curve : ProbeEnd.Curve γ := ⟨D.cont,D.periodic,D.inj⟩

/-- At a fixed exterior tangent disk even the physical distances alone
control the angular difference. -/
theorem local_turn (h : ExteriorTurn.BallAt γ D t) (pe : 0 < ε) :
    ∃ δ > 0, ∀ U V : ℂ, U ∈ range γ → V ∈ range γ → γ t ≠ U → γ t ≠ V →
      dist U (γ t) < δ → dist V (γ t) < δ →
      |D.χ (γ t) U - D.χ (γ t) V| < 1/2 + ε := by
  obtain ⟨P,hp,ball⟩ := h
  have ext := ball P (by simpa using hp)
  have cont : ContinuousOn (D.χ P) (range γ) := by
    refine D.χcont.comp (f := fun u => (P,u)) (by fun_prop) ?_
    intro u hu
    exact ⟨D.ρoutside P ext.le,hu,fun e => ext.ne ((congrArg D.ρ (show P = u from e)).trans
      ((D.ρboundary u).mpr hu))⟩
  obtain ⟨δ,pos,near⟩ := Metric.continuousWithinAt_iff.mp
    (cont _ (mem_range_self t)) (ε/2) (half_pos pe)
  refine ⟨δ,pos,?_⟩
  intro U V hu hv nu nv du dv
  have u := near hu du
  have v := near hv dv
  rw [Real.dist_eq,abs_lt] at u v
  have r := abs_lt.mp (ExteriorTurn.boundary_change D hp ball hu hv nu nv)
  rw [abs_lt]
  constructor <;> linarith

/-- A reverse side starts at the earlier mark at parameter t-g.
The observer, at t, is its right vertex. -/
def wide (t g : ℝ) : Prop :=
  ∃ V ∈ range γ, γ t ≠ γ (t-g) ∧ γ t ≠ V ∧
    dist V (γ t) = dist (γ (t-g)) (γ t) ∧
    3/4 ≤ |D.χ (γ t) (γ (t-g)) - D.χ (γ t) V|

/-- Every open interval beyond the starting attachments contains
a slice on which the earlier side has a positive gap floor. -/
theorem safe {X : Set Pt} (hits : ∀ x > t, ∀ g ∈ gaps X x, wide D x g) :
    ∀ v > t, ∃ x ∈ Ioo t v, 0 ∉ closure (gaps X x) := by
  intro v tv
  obtain ⟨x,hx,ball⟩ := InteriorContacts.dense_exterior D tv
  obtain ⟨δ,pos,ctrl⟩ := local_turn D (t := x) ball (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨r,pr,close⟩ := Metric.continuousAt_iff.mp
    (D.cont.continuousAt (x := x)) δ pos
  refine ⟨x,hx,?_⟩
  intro h
  obtain ⟨g,hg,sm⟩ := Metric.mem_closure_iff.mp h r pr
  obtain ⟨V,hV,ne,nv,eq,big⟩ := hits x hx.1 g hg
  have ub : dist (γ (x-g)) (γ x) < δ := close (x := x-g) (by
    rw [Real.dist_eq,show x-g-x = 0-g by ring,← Real.dist_eq]
    exact sm)
  have b := ctrl _ V (mem_range_self _) hV ne nv ub (eq.trans_lt ub)
  linarith

/-- Recover the continuous lift needed at the maximizing disk from
the calibrated boundary measurement on this exact triple. -/
theorem high {a b c : ℝ} (ab : a < b) (ca : c < a+1)
    (h : 1/2 ≤ D.χ (γ a) (γ b) - D.χ (γ a) (γ c)) :
    HighTurn γ a b c := by
  have good (x : ℝ) (hx : x ∈ Icc b c) := D.inj a x (ab.trans_le hx.1) (hx.2.trans_lt ca)
  have ct : ContinuousOn (fun x => D.χ (γ a) (γ x)) (Icc b c) := by
    refine D.χcont.comp (f := fun x => (γ a, γ x))
      (continuousOn_const.prodMk D.cont.continuousOn) ?_
    intro x hx
    exact ⟨D.ext_range (mem_range_self _),mem_range_self _,good x hx⟩
  refine ⟨fun x => 2 * Real.pi * TurnLabels.chordLift D a x,
    continuousOn_const.mul (continuousOn_const.add ct),?_,?_⟩
  · unfold TurnLabels.chordLift
    have a' := mul_le_mul_of_nonneg_left h Real.pi_pos.le
    ring_nf at a' ⊢
    linarith only [a']
  intro x hx
  have lift := TurnLabels.exp_chordLift D (ab.trans_le hx.1) (hx.2.trans_lt ca)
  rw [←Circle.coe_exp,lift]
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- Opposite ways to complete the ordered pair with gap p.2. -/
def first (γ : ℝ → ℂ) (p : Pt) :=
  γ p.1 + Complex.I * (γ (p.1-p.2) - γ p.1)

def second (γ : ℝ → ℂ) (p : Pt) :=
  γ (p.1-p.2) + Complex.I * (γ (p.1-p.2) - γ p.1)

theorem side_square {U V : ℂ} (hu : U ∈ range γ) (hv : V ∈ range γ)
    (ne : U ≠ V) (l : V + Complex.I * (U-V) ∈ range γ)
    (r : U + Complex.I * (U-V) ∈ range γ) : Exchange.HasCenteredSquare (range γ) := by
  have f : (1:ℂ) + Complex.I ≠ 0 := by
    intro e
    have h := congrArg Complex.re e
    norm_num at h
  refine Exchange.square_of_centered_diagonals hv hu r l ?_ ?_ (by ring)
  · rw [show U + Complex.I * (U-V) - V = (1+Complex.I)*(U-V) by ring]
    exact mul_ne_zero f (sub_ne_zero.mpr ne)
  linear_combination (V-U) * Complex.I_sq

include D in
theorem meet {p : Pt} (g : p.2 ∈ Ioo (0:ℝ) 1)
    (l : first γ p ∈ range γ) (r : second γ p ∈ range γ) :
    Exchange.HasCenteredSquare (range γ) :=
  side_square (mem_range_self (p.1-p.2)) (mem_range_self p.1)
    (D.inj _ _ (sub_lt_self _ g.1) (by linarith [g.2])) l r

private theorem closed_hit {X : Set Pt} {f : Pt → ℂ}
    (cf : Continuous f) (cl : IsClosed (range γ))
    (hit : ∀ p ∈ X, t < p.1 → f p ∈ range γ) :
    ∀ p ∈ closure X, t < p.1 → f p ∈ range γ := by
  let K := {p : Pt | p.1 ≤ t} ∪ f ⁻¹' range γ
  have closed : IsClosed K := (isClosed_le continuous_fst continuous_const).union (cl.preimage cf)
  have sub : X ⊆ K := fun p hp => or_iff_not_imp_left.mpr
    fun h => hit p hp (lt_of_not_ge h)
  intro p h late
  exact (closure_minimal sub closed h).resolve_left (not_le.mpr late)

include D in
/-- Only the parts strictly beyond the possible added segments
need to be genuine. The limit is taken at a fixed positive gap. -/
theorem separated {X Y : Set Pt}
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (left : ∀ p ∈ X, t < p.1 → first γ p ∈ range γ)
    (right : ∀ p ∈ Y, t < p.1 → second γ p ∈ range γ) :
    ∀ x > t, ∀ g ∈ Ioo (0:ℝ) 1, (x,g) ∈ closure X → (x,g) ∉ closure Y := by
  have cl := (RhoAlphaConstruction.isCompact_range D.cont D.periodic D.inj).isClosed
  have ct := D.cont
  have l : Continuous (first γ) := by unfold first; fun_prop
  have r : Continuous (second γ) := by unfold second; fun_prop
  intro x late g hg u v
  exact miss (meet D hg (closed_hit l cl left _ u late) (closed_hit r cl right _ v late))

/-- Apply the strict reverse bound directly to the two attached side
sets of a calibrated curve. The contacts beyond t obey the third
point equations, with the high reading on the earlier projection. -/
theorem bound {L R : Set Pt} {l d : ℝ} (ld : l < d) (dt : d < t)
    (left : Attached L (l,0)) (right : Attached R (d,0)) (sep : Disjoint L R)
    (farther : ∀ p ∈ L, ∃ q ∈ R, p.1 < q.1)
    (highs : ∀ x > t, ∀ g ∈ gaps L x, wide D x g)
    (genuineL : ∀ p ∈ L, t < p.1 → first γ p ∈ range γ)
    (genuineR : ∀ p ∈ R, t < p.1 → second γ p ∈ range γ)
    (limit : (t,0) ∈ closure L) (miss : ¬ Exchange.HasCenteredSquare (range γ)) :
    ∀ p ∈ R, p.1 < t :=
  reverse_bound ⟨L,R,l,d,ld,dt,left,right,sep,farther,safe D highs,
    separated D miss genuineL genuineR⟩ limit

/-- The tag includes the observer's actual parameter, the other two
boundary marks, and their turn in the chosen calibrated chart. -/
def tag (W : Set ℝ) (p : Pt) : Prop :=
  p.1 ∈ W ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧ first γ p ∈ range γ ∧
    3/4 ≤ |D.χ (γ p.1) (γ (p.1-p.2)) - D.χ (γ p.1) (first γ p)|

theorem tag_wide {W : Set ℝ} {p : Pt} (h : tag D W p) : wide D p.1 p.2 := by
  obtain ⟨-,g,c,m⟩ := h
  have ne := D.inj (p.1-p.2) p.1 (sub_lt_self _ g.1) (by linarith [g.2])
  have distEq : dist (first γ p) (γ p.1) = dist (γ (p.1-p.2)) (γ p.1) := by
    simp [dist_eq_norm,first,norm_mul]
  exact ⟨_,c,ne.symm,fun e => ne (dist_eq_zero.mp (distEq.symm.trans
    (dist_eq_zero.mpr e.symm))),distEq,m⟩

/-- Transfer the very same tagged triple at a noncollapsed limit.
No assumption on the behavior of the angle lift at the diagonal. -/
theorem tag_limit {W : Set ℝ} {X : Set Pt} {p : Pt} (cl : IsClosed W)
    (h : ∀ u ∈ X, tag D W u)
    (mem : p ∈ closure X) (g : p.2 ∈ Ioo (0:ℝ) 1) : tag D W p := by
  have ct := D.cont
  have left : Continuous (first γ) := by unfold first; fun_prop
  have rg := (RhoAlphaConstruction.isCompact_range D.cont D.periodic D.inj).isClosed
  have inW : p.1 ∈ W :=
    closure_minimal (fun x hx => (h x hx).1) (cl.preimage continuous_fst) mem
  let K := {u : Pt | u.2 ∈ Ioo (0:ℝ) 1 ∧ first γ u ∈ range γ}
  have sub : X ⊆ K := fun x hx => ⟨(h x hx).2.1,(h x hx).2.2.1⟩
  have ht : p ∈ K := ⟨g,closure_minimal (fun x hx => (h x hx).2.2.1) (rg.preimage left) mem⟩
  have dif (u : Pt) (hu : u ∈ K) : γ u.1 ≠ γ (u.1-u.2) :=
    (D.inj _ _ (sub_lt_self _ hu.1.1) (by linarith [hu.1.2])).symm
  have ca : ContinuousOn (fun u : Pt => D.χ (γ u.1) (γ (u.1-u.2))) K := by
    refine D.χcont.comp (f := fun u : Pt => (γ u.1, γ (u.1-u.2))) (show ContinuousOn _ K by fun_prop) ?_
    exact fun u hu => ⟨D.ext_range (mem_range_self _),mem_range_self _,dif u hu⟩
  have cb : ContinuousOn (fun u : Pt => D.χ (γ u.1) (first γ u)) K := by
    refine D.χcont.comp (f := fun u : Pt => (γ u.1, first γ u)) (show ContinuousOn _ K by fun_prop) ?_
    intro u hu
    refine ⟨D.ext_range (mem_range_self _),hu.2,?_⟩
    simpa [first,eq_comm,sub_eq_zero] using dif u hu
  have e := (((ca.sub cb).abs p ht).mono sub).mem_closure (t := Ici (3/4:ℝ))
    mem (fun u hu => (h u hu).2.2.2)
  rw [isClosed_Ici.closure_eq] at e
  exact ⟨inW,g,ht.2,e⟩

def TaggedSquare (W : Set ℝ) : Prop :=
  ∃ p, tag D W p ∧ second γ p ∈ range γ

theorem TaggedSquare.square {W : Set ℝ} (h : TaggedSquare D W) :
    Exchange.HasCenteredSquare (range γ) := by
  obtain ⟨_,m,n⟩ := h
  exact meet D m.2.1 m.2.2.1 n

/-- The strict barrier uses only exclusion of squares carrying the
turn at a specified observer in the same closed parameter interval. -/
theorem tagged_bound {L R : Set Pt} {l d : ℝ} {W : Set ℝ}
    (cl : IsClosed W) (ld : l < d) (dt : d < t)
    (left : Attached L (l,0)) (right : Attached R (d,0)) (sep : Disjoint L R)
    (farther : ∀ p ∈ L, ∃ q ∈ R, p.1 < q.1)
    (genuineL : ∀ p ∈ L, t < p.1 → tag D W p)
    (genuineR : ∀ p ∈ R, t < p.1 → second γ p ∈ range γ)
    (limit : (t,0) ∈ closure L) (miss : ¬ TaggedSquare D W) :
    ∀ p ∈ R, p.1 < t := by
  refine reverse_bound ⟨L,R,l,d,ld,dt,left,right,sep,farther,
    safe D (fun x hx g hg => tag_wide D (genuineL _ hg hx)),?_⟩ limit
  intro x hx g hg a b
  have late : IsOpen {y : Pt | t < y.1} := isOpen_lt continuous_const continuous_fst
  have h := late.inter_closure (show (x,g) ∈ {y : Pt | t < y.1} ∩ closure L from ⟨hx,a⟩)
  have ct := D.cont
  have rg := (RhoAlphaConstruction.isCompact_range D.cont D.periodic D.inj).isClosed
  exact miss ⟨_,tag_limit D cl (fun u hu => genuineL u hu.2 hu.1) h hg,
    closed_hit (by unfold second; fun_prop) rg genuineR _ b hx⟩

end SquarePeg.ProbeCut
end
