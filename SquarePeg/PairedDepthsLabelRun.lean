import SquarePeg.PairedDepthsRootLabel
import SquarePeg.PairedDepthsShiftLine

/-!
# From opposite top labels to a strict negative excursion

This argument uses only the labels on the interval between the two
given retreats. The outer marks need not be adjusted to find them.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set ShiftLine

namespace ShiftLine

/-- A negative run whose two endpoints are strictly inside the
retreat interval. A and B along this line use the actual inner
equation and therefore generally move the outer marks. -/
def InsideRun (f g : ℝ → ℝ) (s t h H : ℝ) : Prop :=
  ∃ a b, h < a ∧ a < b ∧ b < H ∧
    A f g s t a + B f g s t a = 0 ∧ A f g s t b + B f g s t b = 0 ∧
    A f g s t a * A f g s t b < 0 ∧
    (∀ z ∈ Ioo a b, A f g s t z + B f g s t z < 0) ∧
    SignArc (-(A f g s t)) (-(B f g s t)) a b

/-- The label is needed on the whole nonnegative part of the
interval, including points which are neither roots nor test hits. -/
def Labelled (f g : ℝ → ℝ) (s t h H : ℝ) :=
  ∃ σ, RootLabel (A f g s t) (B f g s t) h H σ ∧ σ h * σ H < 0

end ShiftLine

variable {f g : ℝ → ℝ} {s t h H L : ℝ}

private theorem label_end {A B tag : ℝ → ℝ}
    (ca : Continuous A) (cb : Continuous B)
    (lab : RootLabel A B h H tag) (hh : h < H)
    (p : 0 < A h+B h) (q : 0 < A H+B H) (opp : tag h * tag H < 0) :
    ∃ a b, h < a ∧ a < b ∧ b < H ∧ A a+B a = 0 ∧ A b+B b = 0 ∧
      A a * A b < 0 ∧ (∀ y ∈ Ioo a b, A y+B y < 0) := by
  let N := {y | 0 ≤ A y+B y} ∩ {y | tag y ≤ 0}
  let P := {y | 0 ≤ A y+B y} ∩ {y | 0 ≤ tag y}
  have c := ca.add cb
  have cn : IsClosed N := (isClosed_le continuous_const c).inter
    (isClosed_le lab.cont continuous_const)
  have cp : IsClosed P := (isClosed_le continuous_const c).inter
    (isClosed_le continuous_const lab.cont)
  have dis : ∀ y ∈ Icc h H, y ∈ N → y ∉ P :=
    fun y hy n m => lab.nz y hy n.1 (le_antisymm n.2 m.2)
  have ends : (h ∈ N ∧ H ∈ P) ∨ (h ∈ P ∧ H ∈ N) := by
    rcases mul_neg_iff.mp opp with ⟨l,r⟩|⟨l,r⟩
    · exact .inr ⟨⟨p.le,l.le⟩,q.le,r.le⟩
    exact .inl ⟨⟨p.le,l.le⟩,q.le,r.le⟩
  obtain ⟨a,b,ha,ab,bH,edges,none⟩ := sign_gap_between cn cp dis
    (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le) ends
  have neg (y) (hy : y ∈ Ioo a b) : A y+B y < 0 := by
    apply lt_of_not_ge
    intro le
    rcases le_total (tag y) 0 with n|n
    · exact (none y hy).1 ⟨le,n⟩
    exact (none y hy).2 ⟨le,n⟩
  have nonpos : Icc a b ⊆ {y | A y+B y ≤ 0} := by
    rw [← closure_Ioo ab.ne]
    exact closure_minimal (fun y hy => (neg y hy).le) (isClosed_le c continuous_const)
  have za := le_antisymm (show A a+B a ≤ 0 from nonpos (left_mem_Icc.mpr ab.le))
    (edges.elim (fun e => e.1.1) (fun e => e.1.1))
  have zb := le_antisymm (show A b+B b ≤ 0 from nonpos (right_mem_Icc.mpr ab.le))
    (edges.elim (fun e => e.2.1) (fun e => e.2.1))
  refine ⟨a,b,ha.lt_of_ne (by rintro rfl; exact p.ne' za),ab,
    bH.lt_of_ne (by rintro rfl; exact q.ne' zb),za,zb,?_,neg⟩
  have x := mul_pos_iff.mp (lab.agree _ ⟨ha,ab.le.trans bH⟩ za)
  have y := mul_pos_iff.mp (lab.agree _ ⟨ha.trans ab.le,bH⟩ zb)
  rcases edges with ⟨n,m⟩|⟨n,m⟩
  · exact mul_neg_of_neg_of_pos (x.resolve_left (fun w => w.1.not_le n.2)).2
      (y.resolve_right (fun w => w.1.not_le m.2)).2
  exact mul_neg_of_pos_of_neg (x.resolve_right (fun w => w.1.not_le n.2)).2
    (y.resolve_left (fun w => w.1.not_le m.2)).2

theorem ShiftLine.Labelled.inside (lab : Labelled f g s t h H)
    (l : CornerLift (innerVector f g) L) (cf : Continuous f) (cg : Continuous g)
    (size : max s t ≤ L) (hh : h < H)
    (lo : NonnegativeInner f g (s,t,h)) (hi : NonnegativeInner f g (s,t,H))
    (gap : H < f s + g t) : InsideRun f g s t h H := by
  obtain ⟨tag,lab,opp⟩ := lab
  have p : 0 < A f g s t h + B f g s t h := by
    rw [at_sum lo]
    exact sub_pos.mpr (hh.trans gap)
  have q : 0 < A f g s t H + B f g s t H := by rw [at_sum hi]; exact sub_pos.mpr gap
  have ca := continuous_A cf cg s t
  have cb := continuous_B cf cg s t
  obtain ⟨a,b,ha,ab,bH,za,zb,o,n⟩ := label_end ca cb lab hh p q opp
  have nz (z) (hz : z ∈ Icc a b) :=
    nonzero l size ((lo.pos.trans ha).le.trans hz.1) (hz.2.trans_lt (bH.trans hi.depth))
  rcases arc_or_run ca cb nz (left_mem_Icc.mpr ab.le) (right_mem_Icc.mpr ab.le)
    za zb o with ⟨i,j,ai,ij,jb,d,_⟩|⟨i,j,ai,ij,jb,x,y,z,r,k⟩
  · obtain ⟨m,im,mj⟩ := exists_between ij
    exact False.elim ((n m ⟨ai.trans_lt im,mj.trans_le jb⟩).not_le (d m ⟨im.le,mj.le⟩).2.2.le)
  exact ⟨i,j,ha.trans_le ai,ij,jb.trans_lt bH,x,y,z,r,k⟩

end SquarePeg.ArcReturn.PairedDepths
end
