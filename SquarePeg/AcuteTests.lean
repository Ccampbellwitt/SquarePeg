import SquarePeg.PinOverlap
import SquarePeg.TerminalGerm
import SquarePeg.SpiralPins
import SquarePeg.CutSynchronization

/-! # An endpoint direction common to two different tests

For the two linear orders on a short diagonal, a small chord on
which the predicted contact is absent is needed for each order.
The two gaps can be different. All positions here are in one lift.
-/

namespace SquarePeg.Exchange
open Set

/-- Right vertex strictly before both acute endpoints. -/
def beforeAcute (γ : ℝ → ℂ) (l u v : ℝ) : Prop :=
  ∃ a ∈ Ico l u, γ a = γ u + ((1 + Complex.I) / 2) * (γ v - γ u)

/-- Complementary right vertex between the two acute endpoints. -/
def betweenAcute (γ : ℝ → ℂ) (u v : ℝ) : Prop :=
  ∃ q ∈ Ioo u v, γ q = γ u + ((1 - Complex.I) / 2) * (γ v - γ u)

/-- The first order always admits a missing terminal test,
regardless of turns and returns of the arc. -/
theorem before_terminal {γ : ℝ → ℂ} (hc : Continuous γ) {l p r : ℝ}
    (hr : 0 < r) (hl : l ≤ p-r) (hi : InjOn γ (Icc l p)) :
    ∃ t ∈ Ioo 0 r, ¬ beforeAcute γ l (p-t) p := by
  obtain ⟨t,ht,h⟩ := terminal_germ γ hc p hr (show r ≤ p-l by linarith)
    (by rw [sub_sub_cancel]; exact hi)
  refine ⟨t,ht,?_⟩
  rintro ⟨a,ha,he⟩
  apply h (p-a) ⟨by linarith [ha.2],by linarith [ha.1]⟩
  rw [sub_sub_cancel,he]
  ring

/-- Either both tests can be made at the same terminal parameter,
or both at the same initial parameter. The witnesses are independent. -/
theorem acute_tests {γ : ℝ → ℂ} (hc : Continuous γ) {l p r : ℝ}
    (hr : 0 < r) (hl : l ≤ p-r) (hi : InjOn γ (Icc l (p+r))) :
    ((∃ t ∈ Ioo 0 r, ¬ beforeAcute γ l (p-t) p) ∧
      ∃ t ∈ Ioo 0 r, ¬ betweenAcute γ (p-t) p) ∨
    ((∃ t ∈ Ioo 0 r, ¬ beforeAcute γ l p (p+t)) ∧
      ∃ t ∈ Ioo 0 r, ¬ betweenAcute γ p (p+t)) := by
  by_cases miss : ∃ t ∈ Ioo 0 r, ¬ betweenAcute γ (p-t) p
  · exact Or.inl ⟨before_terminal hc hr hl
      (hi.mono (Icc_subset_Icc_right (by linarith))), miss⟩
  push_neg at miss
  right
  constructor
  · by_contra! h
    refine pin_overlap γ hc l (p-r/2) p (p+r/2) (by linarith) (by linarith)
      (by linarith) (hi.mono (Icc_subset_Icc_right (by linarith))) ?_ ?_
    · intro y hy
      have hw := h (y-p) ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rwa [add_sub_cancel] at hw
    · intro x hx
      have hw := miss (p-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
      rwa [sub_sub_cancel] at hw
  · by_contra! h
    let x := fun t => γ (p-t) - γ p
    let y := fun t => γ (p+t) - γ p
    have m (t : ℝ) (ht : t ∈ Icc 0 (r/2)) : p-t ∈ Icc l (p+r) :=
      ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have n (t : ℝ) (ht : t ∈ Icc 0 (r/2)) : p+t ∈ Icc l (p+r) :=
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
    refine SpiralPins.no_opposite_hits (half_pos hr) x y
      (by unfold x; fun_prop) (by unfold y; fun_prop) ?_ ?_
      (by simp [x]) (by simp [y]) ?_ ?_ ?_
    · intro a ha b hb e
      have := hi (m a ha) (m b hb) (sub_left_inj.mp e)
      linarith
    · intro a ha b hb e
      exact add_left_cancel (hi (n a ha) (n b hb) (sub_left_inj.mp e))
    · intro t ht
      obtain ⟨q,hq,eq⟩ := miss t ⟨ht.1,by linarith [ht.2]⟩
      refine ⟨p-q,⟨by linarith [hq.2],by linarith [hq.1]⟩,?_⟩
      unfold x
      rw [sub_sub_cancel,eq]
      ring
    · intro t ht
      obtain ⟨q,hq,eq⟩ := h t ⟨ht.1,by linarith [ht.2]⟩
      refine ⟨q-p,⟨by linarith [hq.1],by linarith [hq.2]⟩,?_⟩
      unfold y
      rw [add_sub_cancel,eq]
      ring
    · rintro q (hq|hq) e
      · have := hi (m _ (Ioc_subset_Icc_self hq.1)) (n _ hq.2) (sub_left_inj.mp e)
        linarith [hq.1.1,hq.2.1]
      · have := hi (m _ hq.1) (n _ (Ioc_subset_Icc_self hq.2)) (sub_left_inj.mp e)
        linarith [hq.1.1,hq.2.1]

/-- A first transition either persists on the second list, or a
single fixed first cut sees changes arbitrarily close to itself. -/
theorem synchronized_or_split {D E : Set ℝ} (he : Dense E) {P Q : ℝ → Bool}
    (F : ℝ → ℝ → Bool)
    (left : ∀ x ∈ D, ∀ y ∈ E, x < y → F x y = P x)
    (right : ∀ x ∈ D, ∀ y ∈ E, y < x → F x y = Q y)
    {p : ℝ} (hp : CutChange D P p) :
    CutChange E Q p ∨ ∃ x ∈ D, CutChange E (F x) x := by
  by_cases h : ∃ x ∈ D, CutChange E (F x) x
  · exact Or.inr h
  left
  refine cut_change_transfer he F left right ?_ hp
  intro x hx
  have no : ¬ CutChange E (F x) x := fun k => h ⟨x,hx,k⟩
  obtain ⟨b,hb⟩ := not_forall.mp no
  obtain ⟨l,r,hlr,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isClosed_closure.isOpen_compl.mem_nhds hb)
  have val (y : ℝ) (hy : y ∈ E ∩ Ioo l r) : F x y = !b :=
    Bool.eq_not_of_ne fun e => sub hy.2 (subset_closure ⟨hy.1,e⟩)
  exact ⟨l,r,hlr,fun y hy z hz => (val y hy).trans (val z hz).symm⟩

/-- Select a common endpoint direction for both orders of the gap
comparison. P and Q are the two marginal counts and F their joint
restriction. In the split case the initial endpoint of the first
triangle is itself the cut, so the strict first-cut restriction
excludes that endpoint. The geometric construction of the three
counts is separate. -/
theorem nested_tests {γ : ℝ → ℂ} (hc : Continuous γ) {l r : ℝ} (hr : 0 < r)
    {D E : Set ℝ} (hd : Dense D) (he : Dense E) {P Q : ℝ → Bool}
    (pb : ∀ b, ∃ x ∈ D, P x = b) (qb : ∀ b, ∃ y ∈ E, Q y = b)
    (F : ℝ → ℝ → Bool)
    (left : ∀ x ∈ D, ∀ y ∈ E, x < y → F x y = P x)
    (right : ∀ x ∈ D, ∀ y ∈ E, y < x → F x y = Q y)
    (chart : ∀ p, CutChange D P p ∨ CutChange E Q p →
      l ≤ p-r ∧ InjOn γ (Icc l (p+r))) :
    ((∃ p, CutChange D P p ∧ ∃ t ∈ Ioo 0 r, ¬ betweenAcute γ (p-t) p) ∧
      ∃ q, CutChange E Q q ∧ ∃ t ∈ Ioo 0 r, ¬ beforeAcute γ l (q-t) q) ∨
    ((∃ p, CutChange D P p ∧ ∃ t ∈ Ioo 0 r, ¬ betweenAcute γ p (p+t)) ∧
      ((∃ q, CutChange E Q q ∧ ∃ t ∈ Ioo 0 r, ¬ beforeAcute γ l q (q+t)) ∨
        ∃ x ∈ D, CutChange E (F x) x)) := by
  obtain ⟨p,hp⟩ := cut_change hd pb
  obtain ⟨hl,hi⟩ := chart p (.inl hp)
  rcases acute_tests hc hr hl hi with ⟨_,ht⟩ | ⟨hu,hv⟩
  · obtain ⟨q,hq⟩ := cut_change he qb
    obtain ⟨hl',hi'⟩ := chart q (.inr hq)
    exact .inl ⟨⟨p,hp,ht⟩,q,hq,before_terminal hc hr hl'
      (hi'.mono (Icc_subset_Icc_right (by linarith)))⟩
  · exact .inr ⟨⟨p,hp,hv⟩,(synchronized_or_split he F left right hp).imp_left
      fun h => ⟨p,h,hu⟩⟩

end SquarePeg.Exchange
