import SquarePeg.PairedDepthsExactTrace
import SquarePeg.PairedDepthsEarlier

/-!
# An exact-action exit and an earlier stationary placement with the same shift

The earlier placement retains both zero gap equations. It need not
satisfy the contact switch. The construction also keeps two further
outer-gap roots with the exact original inner marks.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g F G : ℝ → ℝ} {a T L s t h : ℝ} {C : Set DepthTriple}

theorem ActionTrace.exit (z : ActionTrace f g F G a T (fun _ => 0) C)
    (hx : (s,t,h) ∈ C) (eq : depthAction F G (s,t,h) = 0) :
    ExitAt f g F G (max s t) s t h h := by
  have inner := (z.band hx).2
  have p := z.positive _ hx
  have l : h < f s + g t := sub_pos.mp p
  refine ⟨rfl,inner.depth,inner.pos,le_rfl,l,inner.inner,?_,inner.left,inner.right,(z.level _ hx).rule⟩
  simp only [depthAction] at eq
  linarith only [eq]

theorem ActionTrace.segments (z : ActionTrace f g F G a T (fun _ => 0) C)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ v, HasDerivAt F (f v) v) (j : ∀ v, HasDerivAt G (g v) v) :
    ∃ s t h, (s,t,h) ∈ C ∧ depthAction F G (s,t,h) = 0 ∧
      ExitAt f g F G (max s t) s t h h ∧
      ∃ u v d y r, EarlierSegments f g F G (s-h) (t-h) h u v d y r := by
  obtain ⟨⟨s,t,h⟩,hx,hit⟩ := z.exact_hit
  have ext := z.exit hx hit
  exact ⟨s,t,h,hx,hit,ext,earlier_segments hf hg cf cg e j (z.band hx).2 ext.outer hit⟩

/-- All cutoffs are positive, the first retreat is a full-length exit,
and the earlier stationary witness preserves its signed shift. The two
stationary changes sum to zero. The lift prevents either one vanishing. -/
theorem forced_fixed_shift (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ v, HasDerivAt F (f v) v) (j : ∀ v, HasDerivAt G (g v) v)
    (tp : 0 < T) (tl : 12*T ≤ L) :
    ∃ a ∈ Ioo 0 T, ∃ C, ActionTrace f g F G a T (fun _ => 0) C ∧
      ∃ s t h, (s,t,h) ∈ C ∧ depthAction F G (s,t,h) = 0 ∧
        ExitAt f g F G (max s t) s t h h ∧
        (∃ u v d y r, EarlierSegments f g F G (s-h) (t-h) h u v d y r) ∧
        ∃ S U k, FixedShiftStationary f g (t-s) S U k ∧
          S-k < s-h ∧ U-k < t-h ∧ max S U < 3 * max s t ∧
          leftChange f S U k = -rightChange g S U k ∧ leftChange f S U k ≠ 0 := by
  obtain ⟨a,ha,C,z⟩ := zero_action_trace w hf hg cf cg e j tp tl
  obtain ⟨s,t,h,hx,hit,ext,seg⟩ := z.segments hf hg cf cg e j
  obtain ⟨S,U,k,d,l,r,small⟩ := earlier_stationary hf hg cf cg e j
    (z.band hx).2 ext.outer hit
  have sum := d.opposite
  refine ⟨a,ha,C,z,s,t,h,hx,hit,ext,seg,S,U,k,d,l,r,small,eq_neg_of_add_eq_zero_left sum,?_⟩
  intro zero
  have hi : max s t ≤ T := (z.band hx).1.2
  have sl : max S U ≤ L := by linarith only [small,hi,tl,tp]
  obtain ⟨p,q⟩ := max_le_iff.mp sl
  obtain ⟨i,n⟩ := lt_min_iff.mp d.depth
  have ss := d.pos.trans i
  have uu := d.pos.trans n
  apply outer_no_zero w (s := S) (t := U) ⟨⟨ss.le,p⟩,⟨uu.le,q⟩,add_pos ss uu⟩
  · rwa [d.outer]
  rw [d.outer]
  linarith only [zero,sum]

end SquarePeg.ArcReturn.PairedDepths
end
