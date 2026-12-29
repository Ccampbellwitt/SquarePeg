import SquarePeg.OppositeStrip

/-! # One order of the partners works on the entire open arc

Fix two excluded marks b and c. The complementary arcs are the two signs
of the chord determinant, normalized to be positive at a chosen mark a.
The component in three_marks is fixed before choosing any further mark. -/

noncomputable section
namespace SquarePeg.Quadrant
open Set Real Support RelativePhase Exchange

def OnSameSide (a b c t : Circle) : Prop :=
  0 < score a (b,c) * score t (b,c)

def OnOtherSide (a b c t : Circle) : Prop :=
  score a (b,c) * score t (b,c) < 0

private theorem pos_mark {b c : Circle} (bc : b ≠ c) : ∃ t, 0 < score t (b,c) := by
  let δ := -cut 0 (c/b)
  have e : b = c * Circle.exp δ := by
    unfold δ
    rw [Circle.exp_neg,exp_cut,inv_div,mul_div_cancel]
  let w := (c/b) / Circle.exp 0 * Circle.exp π
  have bounds : 0 ≤ δ ∧ δ < 2*π := by
    change 0 ≤ -((w : ℂ).arg + 0 - π) ∧ -((w : ℂ).arg + 0 - π) < 2*π
    constructor <;> linarith [Complex.arg_le_pi (w:ℂ),Complex.neg_pi_lt_arg (w:ℂ)]
  have dp := bounds.1.lt_of_ne (fun h => bc (by
    rw [← h,Circle.exp_zero,mul_one] at e
    exact e))
  refine ⟨c * Circle.exp (δ/2),?_⟩
  exact e.symm ▸ score_pos c bounds.2 (half_pos dp) (half_lt_self dp)

private theorem preserve {K : Set Pair} (conn : IsPreconnected K)
    {f : Pair → ℝ} (cf : Continuous f) (nz : ∀ p ∈ K, f p ≠ 0)
    {x : Pair} (hx : x ∈ K) (pos : 0 < f x) : ∀ y ∈ K, 0 < f y := by
  intro y hy
  by_contra! bad
  obtain ⟨z,hz,e⟩ := conn.intermediate_value hy hx cf.continuousOn
    (show (0 : ℝ) ∈ Icc (f y) (f x) from ⟨bad,pos.le⟩)
  exact nz z hz e

theorem same_at_mark {a b c : Circle} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    OnSameSide a b c a := by
  have nz : score a (b,c) ≠ 0 :=
    fun e => ((score_zero (p := (b,c)) bc).mp e).elim ab.symm ac.symm
  exact mul_self_pos.mpr nz

/-- No choice of a continuous selection is required. The same order works
for all marks in the open arc containing a. -/
theorem partner_coverage {γ : Circle → ℂ} {ρ : ℂ → ℝ} {a b c : Circle}
    (d : Defining γ ρ) (cg : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ)) (ess : Essential ∅ (halfTest (phase γ ρ)))
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hb : CornerAt γ b) (hc : CornerAt γ c) :
    (∀ t, OnSameSide a b c t → ∃ u, OnOtherSide a b c u ∧ (t,u) ∈ inside γ ρ) ∨
    (∀ t, OnSameSide a b c t → ∃ u, OnOtherSide a b c u ∧ (u,t) ∈ inside γ ρ) := by
  obtain ⟨x,hx,_,all⟩ := three_marks d cg inj miss ess
  let K := pathComponentIn x (inside γ ρ)
  have conn : IsPreconnected K :=
    (isPathConnected_pathComponentIn hx).isConnected.isPreconnected
  let f := fun t => score a (b,c) * score t (b,c)
  have cf : Continuous f := by
    unfold f score
    exact continuous_const.mul (((Complex.continuous_im.comp
      (continuous_coe (continuous_id.div' continuous_const))).sub
      (Complex.continuous_im.comp (continuous_coe (continuous_id.div' continuous_const)))).sub
        continuous_const)
  have fa : 0 < f a := same_at_mark ab ac bc
  have na : score a (b,c) ≠ 0 := left_ne_zero_of_mul (ne_of_gt fa)
  have tips (t : Circle) (ne : f t ≠ 0) : t ≠ b ∧ t ≠ c := by
    have nn : score t (b,c) ≠ 0 := right_ne_zero_of_mul ne
    exact ⟨fun e => nn ((score_zero bc).mpr (.inl e.symm)),
           fun e => nn ((score_zero bc).mpr (.inr e.symm))⟩
  obtain ⟨_,sb⟩ := hb
  obtain ⟨_,sc⟩ := hc
  have nb (p) (hp : p ∈ K) :=
    (RightAngleSupport.of_curve d sb).exclude d (pathComponentIn_subset hp)
  have nc (p) (hp : p ∈ K) :=
    (RightAngleSupport.of_curve d sc).exclude d (pathComponentIn_subset hp)
  have cover (t : Circle) (ht : f t ≠ 0) : ∃ p ∈ K, p.1 = t ∨ p.2 = t := by
    obtain ⟨l,r⟩ := tips t ht
    obtain ⟨p,hp,_,_,hit⟩ := all t b c l r bc
    exact ⟨p,hp,hit.resolve_right (not_or.mpr ⟨not_or.mpr (nb p hp),not_or.mpr (nc p hp)⟩)⟩
  have nz₁ (p) (hp : p ∈ K) : f p.1 ≠ 0 := mul_ne_zero na fun e =>
    ((score_zero bc).mp e).elim (nb p hp).1.symm (nc p hp).1.symm
  have nz₂ (p) (hp : p ∈ K) : f p.2 ≠ 0 := mul_ne_zero na fun e =>
    ((score_zero bc).mp e).elim (nb p hp).2.symm (nc p hp).2.symm
  obtain ⟨v,hv⟩ : ∃ v, f v < 0 := by
    rcases lt_or_gt_of_ne na with n|g
    · obtain ⟨v,hv⟩ := pos_mark bc
      exact ⟨v,mul_neg_of_neg_of_pos n hv⟩
    obtain ⟨v,hv⟩ := pos_mark bc.symm
    rw [show score v (c,b) = -score v (b,c) from score_swap v (b,c)] at hv
    exact ⟨v,mul_neg_of_pos_of_neg g (neg_pos.mp hv)⟩
  obtain ⟨p,hp,pa⟩ := cover a fa.ne'
  obtain ⟨q,hq,qv⟩ := cover v hv.ne
  have c₁ := cf.comp (continuous_fst (Y := Circle))
  have c₂ := cf.comp (continuous_snd (X := Circle))
  rcases pa with pa | pa
  · have pos := preserve conn c₁ nz₁ hp (show 0 < f p.1 by rwa [pa])
    have ev := qv.resolve_left fun e => (not_lt.mpr hv.le) (e ▸ (show 0 < f q.1 from pos q hq))
    have neg := preserve conn c₂.neg (fun z hz => neg_ne_zero.mpr (nz₂ z hz)) hq
      (show 0 < -f q.2 by rw [ev]; exact neg_pos.mpr hv)
    left
    intro t ht
    obtain ⟨⟨u,w⟩,hm,hit⟩ := cover t (ne_of_gt ht)
    have hw : f w < 0 := neg_pos.mp (neg _ hm)
    rcases hit with e|e
    · change u = t at e
      subst t
      exact ⟨w,hw,pathComponentIn_subset hm⟩
    change w = t at e
    subst t
    exact (not_le.mpr hw (le_of_lt ht)).elim
  have pos := preserve conn c₂ nz₂ hp (show 0 < f p.2 by rwa [pa])
  have ev := qv.resolve_right fun e => (not_lt.mpr hv.le) (e ▸ (show 0 < f q.2 from pos q hq))
  have neg := preserve conn c₁.neg (fun z hz => neg_ne_zero.mpr (nz₁ z hz)) hq
    (show 0 < -f q.1 by rw [ev]; exact neg_pos.mpr hv)
  right
  intro t ht
  obtain ⟨⟨u,w⟩,hm,hit⟩ := cover t (ne_of_gt ht)
  have hu : f u < 0 := neg_pos.mp (neg _ hm)
  rcases hit with e|e
  · change u = t at e
    subst t
    exact (not_le.mpr hu (le_of_lt ht)).elim
  change w = t at e
  subst t
  exact ⟨u,hu,pathComponentIn_subset hm⟩

end SquarePeg.Quadrant
