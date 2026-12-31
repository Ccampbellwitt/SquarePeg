import SquarePeg.SelectedJump
import Mathlib.Topology.Instances.Int

/-!
# A common weighted excursion

Use the two readings of one scalar potential on an interval. A change
between the readings on the closed positive side forces a single
negative excursion with unequal endpoint jumps. The weight on the
closed negative side is allowed to be supported on many components.
-/

noncomputable section
namespace SquarePeg.WeightedExcursion

open Set LocalDegree

variable {f g : ℝ → ℝ} {a b : ℝ} {w : ℝ → ℤ}

/-- A change in a discrete reading across a closed set is visible
on one gap of that set. The reading is only needed on the set. -/
theorem off_gap {S : Set ℝ} {v : ℝ → ℤ} (cl : IsClosed S)
    (c : ContinuousOn v S) (ab : a ≤ b)
    (ha : a ∈ S) (hb : b ∈ S) (ne : v a ≠ v b) :
    ∃ p q, a ≤ p ∧ p < q ∧ q ≤ b ∧ p ∈ S ∧ q ∈ S ∧
      v p ≠ v q ∧ ∀ t ∈ Ioo p q, t ∉ S := by
  have h (T : Set ℤ) : IsClosed (S ∩ v ⁻¹' T) :=
    c.preimage_isClosed_of_isClosed cl (isClosed_discrete T)
  obtain ⟨q,⟨⟨aq,qb⟩,fq,qe⟩,first⟩ :=
    ((isCompact_Icc (a := a) (b := b)).inter_right (h {j | v a ≠ j})).exists_isLeast
      ⟨b,⟨ab,le_rfl⟩,hb,ne⟩
  obtain ⟨p,⟨⟨ap,pq⟩,fp,pe⟩,last⟩ :=
    ((isCompact_Icc (a := a) (b := q)).inter_right (h {v a})).exists_isGreatest
      ⟨a,⟨le_rfl,aq⟩,ha,rfl⟩
  change v a ≠ v q at qe
  change v p = v a at pe
  have diff : v p ≠ v q := by rw [pe]; exact qe
  refine ⟨p,q,ap,pq.lt_of_ne (fun e => diff (congrArg _ e)),qb,fp,fq,diff,?_⟩
  intro x hx hs
  have ax : a ≤ x := ap.trans hx.1.le
  by_cases same : v a = v x
  · exact not_le_of_gt hx.1 (last ⟨⟨ax,hx.2.le⟩,hs,same.symm⟩)
  exact not_le_of_gt hx.2 (first ⟨⟨ax,hx.2.le.trans qb⟩,hs,same⟩)

/-- Split the positive side according to the initial integer reading.
Take the first different reading and then the last initial reading. -/
theorem gap (cf : Continuous f) (P : Potential f) (ab : a ≤ b)
    (fa : 0 ≤ f a) (fb : 0 ≤ f b) (ne : P.pos a ≠ P.pos b) :
    ∃ p q, a ≤ p ∧ p < q ∧ q ≤ b ∧ f p = 0 ∧ f q = 0 ∧
      P.neg p - P.pos p ≠ P.neg q - P.pos q ∧
      ∀ x ∈ Ioo p q, f x < 0 := by
  obtain ⟨p,q,ap,lt,qb,fp,fq,diff,away⟩ :=
    off_gap (isClosed_le continuous_const cf) P.cp ab fa fb ne
  have pq := lt.le
  have neg (x) (hx : x ∈ Ioo p q) : f x < 0 := lt_of_not_ge (away x hx)
  have all : Icc p q ⊆ {x | f x ≤ 0} := by
    rw [← closure_Ioo lt.ne]
    exact closure_minimal (fun x hx => (neg x hx).le) (isClosed_le cf continuous_const)
  have np := isPreconnected_Icc.constant (P.cn.mono all)
    (left_mem_Icc.mpr pq) (right_mem_Icc.mpr pq)
  refine ⟨p,q,ap,lt,qb,le_antisymm (all (left_mem_Icc.mpr pq)) fp,
    le_antisymm (all (right_mem_Icc.mpr pq)) fq,?_,neg⟩
  omega

/-- Weighting a selected zero by the sign of the other prediction.
The unweighted exterior can have arbitrary returns and shared arcs. -/
structure Test (f g : ℝ → ℝ) (w : ℝ → ℤ) (a b : ℝ) where
  ca : Continuous f
  cb : Continuous g
  weight : ContinuousOn w (Icc a b ∩ {x | f x ≤ 0})
  order : a ≤ b
  left : f a = 0
  right : f b = 0
  wa : w a = 0
  wb : w b = 0
  clear : ∀ x ∈ Ioo a b, f x = 0 → g x ≠ 0
  P : Potential f
  read : ∀ x ∈ Icc a b, f x = 0 →
    P.neg x - P.pos x = if g x < 0 then w x else 0
  charge : P.index a b ≠ 0

def Opp (x y : ℝ) := (x < 0 ∧ 0 < y) ∨ (y < 0 ∧ 0 < x)

theorem ends (T : Test f g w a b) :
    ∃ p q, a < p ∧ p < q ∧ q < b ∧ f p = 0 ∧ f q = 0 ∧
      Opp (g p) (g q) ∧ (∀ t ∈ Ioo p q, f t < 0) ∧
      w p ≠ 0 ∧ ∀ t ∈ Icc p q, w t = w p := by
  have i := T.charge
  simp only [Potential.index,Potential.value,T.left,T.right,le_refl,if_true] at i
  have u := T.read a (left_mem_Icc.mpr T.order) T.left
  have v := T.read b (right_mem_Icc.mpr T.order) T.right
  simp only [T.wa,T.wb,ite_self] at u v
  obtain ⟨p,q,ap,pq,qb,fp,fq,ne,neg⟩ := gap T.ca T.P T.order T.left.ge T.right.ge
    (by omega)
  have sub : Icc p q ⊆ Icc a b := Icc_subset_Icc ap qb
  have all : Icc p q ⊆ {x | f x ≤ 0} := by
    rw [← closure_Ioo pq.ne]
    exact closure_minimal (fun x hx => (neg x hx).le) (isClosed_le T.ca continuous_const)
  have same (t) (ht : t ∈ Icc p q) : w t = w p :=
    isPreconnected_Icc.constant (T.weight.mono (subset_inter sub all)) ht
      (left_mem_Icc.mpr pq.le)
  rw [T.read _ (sub (left_mem_Icc.mpr pq.le)) fp,
    T.read _ (sub (right_mem_Icc.mpr pq.le)) fq,
    same _ (right_mem_Icc.mpr pq.le)] at ne
  have nw : w p ≠ 0 := by
    intro h
    simp [h] at ne
  have pa : a < p := ap.lt_of_ne (by rintro rfl; exact nw T.wa)
  have qq : q < b :=
    qb.lt_of_ne (fun h => nw ((same q (right_mem_Icc.mpr pq.le)).symm.trans
      ((congrArg w h).trans T.wb)))
  refine ⟨p,q,pa,pq,qq,fp,fq,?_,neg,nw,same⟩
  rcases lt_or_gt_of_ne (T.clear _ ⟨pa,pq.trans qq⟩ fp) with h|h <;>
    rcases lt_or_gt_of_ne (T.clear _ ⟨pa.trans pq,qq⟩ fq) with j|j
  · simp [h,j] at ne
  · exact Or.inl ⟨h,j⟩
  · exact Or.inr ⟨j,h⟩
  simp [not_lt.mpr h.le,not_lt.mpr j.le] at ne

/-- A zero of the other prediction occurs strictly inside this
same weighted excursion, where the first prediction is exterior. -/
theorem linked (T : Test f g w a b) :
    ∃ p r q, a < p ∧ p < r ∧ r < q ∧ q < b ∧
      f p = 0 ∧ f q = 0 ∧ Opp (g p) (g q) ∧ g r = 0 ∧ f r < 0 ∧
      (∀ t ∈ Ioo p q, f t < 0) ∧ w p ≠ 0 ∧ ∀ t ∈ Icc p q, w t = w p := by
  obtain ⟨p,q,ap,pq,qb,fp,fq,op,neg,nw,same⟩ := ends T
  obtain ⟨r,hr,gr⟩ : 0 ∈ g '' Icc p q := by
    rcases op with ⟨l,h⟩|⟨l,h⟩
    · exact intermediate_value_Icc pq.le T.cb.continuousOn ⟨l.le,h.le⟩
    exact intermediate_value_Icc' pq.le T.cb.continuousOn ⟨l.le,h.le⟩
  have pr := hr.1.lt_of_ne (by rintro rfl; exact T.clear _ ⟨ap,pq.trans qb⟩ fp gr)
  have rq := hr.2.lt_of_ne (by rintro rfl; exact T.clear _ ⟨ap.trans pq,qb⟩ fq gr)
  exact ⟨p,r,q,ap,pr,rq,qb,fp,fq,op,gr,neg _ ⟨pr,rq⟩,neg,nw,same⟩

/-- On a second boundary the selected contact means that the
larger of two readings is zero and it is the first reading.
A nonzero weighted charge forces an excursion outside both. -/
theorem joint {u v : ℝ → ℝ}
    (T : Test (fun x => max (u x) (v x)) (fun x => v x - u x) w a b) :
    ∃ p r q, a < p ∧ p < r ∧ r < q ∧ q < b ∧
      ((u p = 0 ∧ v p < 0 ∧ v q = 0 ∧ u q < 0) ∨
       (v p = 0 ∧ u p < 0 ∧ u q = 0 ∧ v q < 0)) ∧
      u r = v r ∧ u r < 0 ∧ (∀ t ∈ Ioo p q, u t < 0 ∧ v t < 0) ∧
      w p ≠ 0 ∧ ∀ t ∈ Icc p q, w t = w p := by
  obtain ⟨p,r,q,ap,pr,rq,qb,hp,hq,op,gr,fr,neg,nw,same⟩ := linked T
  refine ⟨p,r,q,ap,pr,rq,qb,?_,(sub_eq_zero.mp gr).symm,
    (max_lt_iff.mp fr).1,fun t ht => max_lt_iff.mp (neg _ ht),nw,same⟩
  rcases op with ⟨l,h⟩|⟨l,h⟩
  · rw [max_eq_left (sub_neg.mp l).le] at hp
    rw [max_eq_right (sub_pos.mp h).le] at hq
    exact Or.inl ⟨hp, (sub_neg.mp l).trans_eq hp,hq,(sub_pos.mp h).trans_eq hq⟩
  rw [max_eq_left (sub_neg.mp l).le] at hq
  rw [max_eq_right (sub_pos.mp h).le] at hp
  exact Or.inr ⟨hp,(sub_pos.mp h).trans_eq hp,hq,(sub_neg.mp l).trans_eq hq⟩

/-- Isolate a change of sign on a compact subinterval where a
prescribed open condition holds throughout. No isolation of
individual contacts is assumed. -/
theorem local_change_at_cuts (cf : Continuous f) (P : Potential f) (ab : a ≤ b)
    (fa : f a = 0 → P.neg a - P.pos a = 0) (fb : f b = 0 → P.neg b - P.pos b = 0)
    (ne : P.index a b ≠ 0)
    (U : Set ℝ) (op : IsOpen U)
    (sel : ∀ x ∈ Icc a b, f x = 0 → P.neg x - P.pos x ≠ 0 → x ∈ U) :
    ∃ p q, a < p ∧ p < q ∧ q < b ∧ Icc p q ⊆ U ∧ Opp (f p) (f q) := by
  let S := Icc a b ∩ (U ∩ Ioo a b)ᶜ
  have cl : IsClosed S := isClosed_Icc.inter (op.inter isOpen_Ioo).isClosed_compl
  have eq (x) (hx : x ∈ S) (e : f x = 0) : P.neg x = P.pos x := by
    apply sub_eq_zero.mp
    by_contra n
    exact hx.2 ⟨sel _ hx.1 e n,hx.1.1.lt_of_ne (by rintro rfl; exact n (fa e)),
      hx.1.2.lt_of_ne (by rintro rfl; exact n (fb e))⟩
  have c : ContinuousOn P.value S := by
    rw [continuousOn_iff_continuous_restrict]
    let L := P.pull (Subtype.val : S → ℝ) continuous_subtype_val
    change Continuous L.value
    apply continuous_if_le (cf.comp continuous_subtype_val) continuous_const L.cn L.cp
    exact fun x h => eq x x.property h
  have ha : a ∈ S := ⟨left_mem_Icc.mpr ab,fun h => lt_irrefl _ h.2.1⟩
  have hb : b ∈ S := ⟨right_mem_Icc.mpr ab,fun h => lt_irrefl _ h.2.2⟩
  obtain ⟨p,q,ap,pq,qb,mp,mq,diff,away⟩ := off_gap cl c ab ha hb
    (fun e => ne (sub_eq_zero.mpr e))
  have sub : Ioo p q ⊆ U := by
    intro x h
    have ax := ap.trans_lt h.1
    have xb := h.2.trans_le qb
    exact (not_not.mp (fun e => away _ h ⟨⟨ax.le,xb.le⟩,e⟩) : x ∈ U ∩ Ioo a b).1
  have pos : ∃ x ∈ Ioo p q, 0 < f x := by
    by_contra! no
    have side : Icc p q ⊆ {x | f x ≤ 0} := by
      rw [← closure_Ioo pq.ne]
      exact closure_minimal (fun x h => no x h) (isClosed_le cf continuous_const)
    have same := isPreconnected_Icc.constant (P.cn.mono side)
      (left_mem_Icc.mpr pq.le) (right_mem_Icc.mpr pq.le)
    exact diff (by simp only [Potential.value,if_pos (show f p ≤ 0 from
      side (left_mem_Icc.mpr pq.le)),if_pos (show f q ≤ 0 from
      side (right_mem_Icc.mpr pq.le)),same])
  have neg : ∃ x ∈ Ioo p q, f x < 0 := by
    by_contra! no
    have side : Icc p q ⊆ {x | 0 ≤ f x} := by
      rw [← closure_Ioo pq.ne]
      exact closure_minimal (fun x h => no x h) (isClosed_le continuous_const cf)
    have same := isPreconnected_Icc.constant (P.cp.mono side)
      (left_mem_Icc.mpr pq.le) (right_mem_Icc.mpr pq.le)
    have h x (m : x ∈ S) (n : x ∈ Icc p q) : P.value x = P.pos x := by
      unfold Potential.value
      split
      · exact eq x m (le_antisymm (by assumption) (side n))
      rfl
    exact diff ((h p mp (left_mem_Icc.mpr pq.le)).trans
      (same.trans (h q mq (right_mem_Icc.mpr pq.le)).symm))
  obtain ⟨x,hx,xp⟩ := pos
  obtain ⟨y,hy,yn⟩ := neg
  rcases lt_trichotomy x y with e|e|e
  · exact ⟨x,y,ap.trans_lt hx.1,e,hy.2.trans_le qb,(Icc_subset_Ioo hx.1 hy.2).trans sub,
      Or.inr ⟨yn,xp⟩⟩
  · subst y
    exact (lt_asymm yn xp).elim
  exact ⟨y,x,ap.trans_lt hy.1,e,hx.2.trans_le qb,(Icc_subset_Ioo hy.1 hx.2).trans sub,
    Or.inl ⟨yn,xp⟩⟩


/-- Special case with both cuts off the zero locus. -/
theorem local_change (cf : Continuous f) (P : Potential f) (ab : a ≤ b)
    (fa : f a ≠ 0) (fb : f b ≠ 0) (ne : P.index a b ≠ 0)
    (U : Set ℝ) (op : IsOpen U)
    (sel : ∀ x ∈ Icc a b, f x = 0 → P.neg x - P.pos x ≠ 0 → x ∈ U) :
    ∃ p q, a < p ∧ p < q ∧ q < b ∧ Icc p q ⊆ U ∧ Opp (f p) (f q) := by
  exact local_change_at_cuts cf P ab (fun e => (fa e).elim) (fun e => (fb e).elim) ne U op sel

end SquarePeg.WeightedExcursion
end
