import SquarePeg.SlantedSeparation

/-! A uniform positive scale along all single-mark motions with separated ends. -/
noncomputable section
namespace SquarePeg.Slanted
open Set Real Support
open scoped unitInterval

variable {γ : Circle → ℂ} {δ : ℝ}

/-- Chords of length at least δ have their angular parameter gaps in
one common compact interval strictly inside a full turn. -/
private theorem angular_window (hγ : Continuous γ) (pos : 0 < δ) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 2 * π ∧
      ∀ u : Circle, ∀ t ∈ Ioo 0 (2 * π),
        δ ≤ ‖γ (u * Circle.exp t) - γ u‖ → t ∈ Icc a b := by
  let L := fun p : Circle × ℝ => ‖γ (p.1 * Circle.exp p.2) - γ p.1‖
  have c : Continuous L := ((hγ.comp (continuous_fst.mul
    (Circle.exp.continuous.comp continuous_snd))).sub (hγ.comp continuous_fst)).norm
  let S := (univ ×ˢ Icc 0 (2 * π)) ∩ {p | δ ≤ L p}
  have compact : IsCompact S := (isCompact_univ.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const c)
  have ends (p : Circle × ℝ) (hp : p ∈ S) : p.2 ∈ Ioo 0 (2 * π) := by
    have h : 0 < L p := pos.trans_le hp.2
    exact ⟨lt_of_le_of_ne hp.1.2.1 (fun e => by simp [L,e.symm] at h),
      lt_of_le_of_ne hp.1.2.2 (fun e => by simp [L,e,Circle.exp_two_pi] at h)⟩
  by_cases ex : S.Nonempty
  · obtain ⟨u,hu,lo⟩ := compact.exists_isMinOn ex continuous_snd.continuousOn
    obtain ⟨v,hv,hi⟩ := compact.exists_isMaxOn ex continuous_snd.continuousOn
    refine ⟨u.2,v.2,(ends _ hu).1,lo hv,(ends _ hv).2,?_⟩
    intro w t ht e
    have hw : (w,t) ∈ S := ⟨⟨mem_univ w,ht.1.le,ht.2.le⟩,e⟩
    exact ⟨lo hw,hi hw⟩
  · refine ⟨π,π,pi_pos,le_rfl,by linarith [pi_pos],?_⟩
    intro w t ht e
    exact (ex ⟨(w,t),⟨mem_univ w,ht.1.le,ht.2.le⟩,e⟩).elim

/-- The scale depends only on the curve and the lower bound for its two
end chords. It does not depend on k, the selected gap or its fixed contact. -/
theorem motion_scale (hγ : Continuous γ) (inj : Function.Injective γ) (pos : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {k : ℝ} {f : I → Position} {x y : I}, Motion k γ f →
      δ ≤ ‖γ (f x).2.2 - γ (f x).2.1‖ →
      δ ≤ ‖γ (f y).2.2 - γ (f y).2.1‖ →
      ∀ t ∈ Icc x y, ε ≤ ‖γ (f t).2.2 - γ (f t).2.1‖ := by
  obtain ⟨a,b,ha,ab,hb,window⟩ := angular_window hγ pos
  let L := fun p : Circle × ℝ => ‖γ (p.1 * Circle.exp p.2) - γ p.1‖
  have c : Continuous L := ((hγ.comp (continuous_fst.mul
    (Circle.exp.continuous.comp continuous_snd))).sub (hγ.comp continuous_fst)).norm
  have compact : IsCompact ((univ : Set Circle) ×ˢ Icc a b) := isCompact_univ.prod isCompact_Icc
  obtain ⟨p,hp,least⟩ := compact.exists_isMinOn
    ⟨(1,a),mem_univ _,le_rfl,ab⟩ c.continuousOn
  have lp : 0 < L p := by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    apply inj.ne
    intro eq
    have one : Circle.exp p.2 = 1 := mul_left_cancel (eq.trans (mul_one _).symm)
    exact ChordAngle.apart (ha.trans_le hp.2.1) (by simpa using hp.2.2.trans_lt hb)
      (by rw [one,Circle.exp_zero])
  refine ⟨L p,lp,?_⟩
  intro k f x y motion hx hy t ht
  obtain ⟨cf,fi,ok,hn,fix⟩ := motion
  obtain ⟨d,cd,ed⟩ := chord_gap cf.snd.fst cf.snd.snd (fun u => (ok u).1)
  have di : Function.Injective d := by
    intro u v e
    apply fi
    refine Prod.ext ((hn u).trans (hn v).symm) ?_
    rcases fix with l|r
    · have eq := (l u).trans (l v).symm
      exact Prod.ext eq (by rw [← (ed u).2,← (ed v).2,eq,e])
    · have eq := (r u).trans (r v).symm
      refine Prod.ext (mul_right_cancel (b := Circle.exp (d u)) ?_) eq
      rw [(ed u).2,e,(ed v).2,eq]
  have dx := window (f x).2.1 (d x) (ed x).1 (by rw [(ed x).2]; exact hx)
  have dy := window (f y).2.1 (d y) (ed y).1 (by rw [(ed y).2]; exact hy)
  have dt : d t ∈ Icc a b := by
    rcases cd.strictMono_of_inj di with m|m
    · exact ⟨dx.1.trans (m.monotone ht.1),(m.monotone ht.2).trans dy.2⟩
    · exact ⟨dy.1.trans (m.antitone ht.2),(m.antitone ht.1).trans dx.2⟩
  have lt : L p ≤ L ((f t).2.1,d t) := least ⟨mem_univ _,dt⟩
  simpa only [L,(ed t).2] using lt

/-- All sufficiently negative tilts work simultaneously, and on every
selected gap the two marks stay at a common positive distance. -/
theorem uniform_gap_scale (hγ : Continuous γ) (inj : Function.Injective γ) :
    ∃ k₀ ε : ℝ, k₀ < 0 ∧ 0 < ε ∧ ∀ k ≤ k₀, Separate k γ ∧
      ∀ {f : I → Position} {x y : I}, Gap k γ f x y →
        ∀ t ∈ Icc x y, ε ≤ ‖γ (f t).2.2 - γ (f t).2.1‖ := by
  obtain ⟨k₀,δ,neg,pos,gap⟩ := uniform_separation hγ inj
  obtain ⟨ε,epos,bound⟩ := motion_scale hγ inj pos
  refine ⟨k₀,ε,neg,epos,?_⟩
  intro k hk
  have edge (p : Position) (hp : p ∈ pairs k γ) : δ ≤ ‖γ p.2.2 - γ p.2.1‖ := by
    have h := gap k hk p hp
    rw [← depth_sub] at h
    let z := (γ p.2.2 - γ p.2.1) / (p.1 : ℂ)
    have he : ‖z‖ = ‖γ p.2.2 - γ p.2.1‖ := by simp [z,norm_div,Circle.norm_coe]
    exact h.le.trans ((le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans he.le))
  constructor
  · intro p hp e
    have h := edge p hp
    rw [e,sub_self,norm_zero] at h
    exact (pos.trans_le h).false
  · intro f x y g
    exact bound g.motion (edge _ g.left) (edge _ g.right)

end SquarePeg.Slanted
