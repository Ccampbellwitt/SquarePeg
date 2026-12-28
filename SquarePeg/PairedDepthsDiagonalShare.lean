import SquarePeg.PairedDepthsDiagonalTestBalance
import SquarePeg.PairedDepthsTransverseFamily

/-!
# Orientation of the equal-diagonal test at an exact contact

On the inner equation the sign threshold depends on the retreat.
If two shares in reverse order straddle their respective thresholds
at common outer marks, the shift is nonzero and fixes their order.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Diagonal

variable {f g F G : ℝ → ℝ} {s t h H a T : ℝ} {E : Set DepthTriple}

theorem equalTest_separates (f g : ℝ → ℝ) : SeparatesSigns f g (equalTest f g) := by
  intro D s t h st ne
  rw [equalTest_stationary st,mul_left_comm]
  exact mul_pos st.pos (mul_self_pos.mpr ne)

theorem diagonal_share (i : NonnegativeInner f g (s,t,h))
    (gap : 0 < outerGap f g (s,t,h)) :
    let m := h + (f s + g t)
    4 * equalTest f g (s,t,h) =
      outerGap f g (s,t,h) * (m * (2 * leftShare f g (s,t,h) - 1) + 2*(t-s)) := by
  have change : rise f g s t h =
      leftChange f s t h + (t-s) - outerGap f g (s,t,h)/2 := by
    unfold rise leftChange outerGap
    linarith only [i.inner]
  have form : meanSpan f g s t h = (h+(f s+g t))/2 := by
    unfold meanSpan
    rw [show f (s-h) + g (t-h) = h from i.inner]
  have eq : leftChange f s t h = outerGap f g (s,t,h) * leftShare f g (s,t,h) :=
    (mul_div_cancel₀ _ gap.ne').symm
  dsimp only [equalTest]
  rw [form,change,eq]
  unfold outerGap
  ring

theorem diagonal_order
    (i : NonnegativeInner f g (s,t,h)) (k : NonnegativeInner f g (s,t,H))
    (p : 0 < outerGap f g (s,t,h)) (q : 0 < outerGap f g (s,t,H))
    (n : equalTest f g (s,t,h) < 0) (r : 0 < equalTest f g (s,t,H))
    (le : leftShare f g (s,t,H) ≤ leftShare f g (s,t,h)) :
    0 < (t-s)*(h-H) := by
  let l := f s+g t
  let u := 2 * leftShare f g (s,t,h) - 1
  let v := 2 * leftShare f g (s,t,H) - 1
  have hp : 0 < h+l := add_pos i.pos (i.pos.trans (sub_pos.mp p))
  have kp : 0 < H+l := add_pos k.pos (k.pos.trans (sub_pos.mp q))
  have d : (h+l)*u+2*(t-s) < 0 := neg_of_mul_neg_right
    ((diagonal_share i p).symm.trans_lt (mul_neg_of_pos_of_neg (by norm_num) n)) p.le
  have e : 0 < (H+l)*v+2*(t-s) := pos_of_mul_pos_right
    ((mul_pos (by norm_num) r).trans_eq (diagonal_share k q)) q.le
  have vu : v ≤ u := by unfold v u; linarith only [le]
  have b := mul_le_mul_of_nonneg_left vu (mul_pos hp kp).le
  linarith only [mul_neg_of_pos_of_neg kp d,mul_pos hp e,b]

theorem diagonal_endpoints (i : NonnegativeInner f g (s,t,h))
    (p : 0 < outerGap f g (s,t,h)) (small : |t-s| < h) :
    (leftShare f g (s,t,h) = 0 → equalTest f g (s,t,h) < 0) ∧
    (leftShare f g (s,t,h) = 1 → 0 < equalTest f g (s,t,h)) := by
  have le : h < f s + g t := sub_pos.mp p
  have eq := diagonal_share i p
  dsimp only at eq
  obtain ⟨l,r⟩ := abs_lt.mp small
  constructor <;> intro k <;> rw [k] at eq
  · have n : (h+(f s+g t))*(2*0-1)+2*(t-s) < 0 := by linarith
    exact neg_of_mul_neg_right (eq.trans_lt (mul_neg_of_pos_of_neg p n)) (by norm_num)
  have n : 0 < (h+(f s+g t))*(2*1-1)+2*(t-s) := by linarith
  exact pos_of_mul_pos_right ((mul_pos p n).trans_eq eq.symm) (by norm_num)

theorem AllShares.exact_shift
    (all : AllShares f g (exactContacts f g F G a T (fun _ => 0)))
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (hp : (s,t,h) ∈ exactContacts f g F G a T (fun _ => 0)) : |t-s| < h := by
  obtain ⟨l,b,u,v,w,d⟩ := all.prior_segments hf hg cf cg e j hp
  simpa only [sub_sub_sub_cancel_right] using d.shift.trans (d.upper.1.trans d.upper.2)

structure DirectedPair (f g : ℝ → ℝ) (s t h H : ℝ) : Prop where
  lt : h < H
  opp : equalTest f g (s,t,h) * equalTest f g (s,t,H) < 0
  direction : 0 < (t-s) * equalTest f g (s,t,h)

theorem AllShares.diagonal_pair (all : AllShares f g E) (cf : Continuous f) (cg : Continuous g)
    (small : ∀ s t h, (s,t,h) ∈ E → |t-s| < h) (ne : ∀ p ∈ E, equalTest f g p ≠ 0) :
    ∃ s t h H, (s,t,h) ∈ E ∧ (s,t,H) ∈ E ∧ DirectedPair f g s t h H := by
  haveI : CompactSpace E := isCompact_iff_compactSpace.mp all.compact
  let l := fun p : E => leftShare f g p.val
  let m := fun p : E => outerMarks p.val
  have cl : Continuous l := by
    unfold l leftShare leftChange outerGap
    exact Continuous.div (by fun_prop) (by fun_prop)
      (fun p => (all.positive _ p.property).ne')
  have cm : Continuous m := by unfold m outerMarks; fun_prop
  have hit (θ : ℝ × ℝ → ℝ) (ct : Continuous θ) (rt : ∀ x, θ x ∈ Icc 0 1) :
      ∃ p, l p = θ (m p) := by
    obtain ⟨p,hp,eq⟩ := all.hit θ ct rt
    exact ⟨⟨p,hp⟩,eq⟩
  rcases signed_share_pair cl ((equalTest_cont cf cg).comp continuous_subtype_val) cm
    (fun p => leftShare_range (all.inner _ p.property) (all.positive _ p.property))
    (fun p => ne _ p.property) hit with ⟨p,alt⟩|⟨x,y,eq,n,r,le⟩
  · obtain ⟨⟨s,t,h⟩,hp⟩ := p
    have endpt := diagonal_endpoints (all.inner _ hp) (all.positive _ hp) (small _ _ _ hp)
    rcases alt with ⟨z,a⟩|⟨o,b⟩
    · exact False.elim (a.not_le (endpt.1 z).le)
    exact False.elim (b.not_le (endpt.2 o).le)
  obtain ⟨⟨s,t,h⟩,hx⟩ := x
  obtain ⟨⟨S,U,H⟩,hy⟩ := y
  change (s,t) = (S,U) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have d := diagonal_order (all.inner _ hx) (all.inner _ hy) (all.positive _ hx)
    (all.positive _ hy) n r le
  rcases mul_pos_iff.mp d with ⟨p,q⟩|⟨p,q⟩
  · exact ⟨s,t,H,h,hy,hx,sub_pos.mp q,mul_neg_of_pos_of_neg r n,mul_pos p r⟩
  exact ⟨s,t,h,H,hx,hy,sub_neg.mp q,mul_neg_of_neg_of_pos n r,mul_pos_of_neg_of_neg p n⟩

end SquarePeg.ArcReturn.PairedDepths
end
