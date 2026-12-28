import SquarePeg.ArcReturnRays
/-! Vary the angle and origin while keeping both moving corners strictly inside.
The two controls may also depend on the ordered pair itself. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence RelativePhase
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {k : ℝ}
variable {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
variable {P : X × PairSpace → ℂ} {θ : X × PairSpace → ℝ}

omit [ConnectedSpace X] in
theorem moving_ends (c : Continuous γ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (cp : Continuous P) (ct : Continuous θ)
    (inside : ∀ x, 0 < ρ (P x)) (angles : ∀ x, θ x ∈ Ioo 0 (2*π)) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1/2 ∧ ∀ x z,
      turn γ z (P x) l < θ x ∧ θ x < turn γ z (P x) (1-l) := by
  let F : ℝ × ((X × PairSpace) × Circle) → ℝ := fun v =>
    turn γ v.2.2 (P v.2.1) v.1 - θ v.2.1
  have clear (x) : P x ∉ range γ := fun h => (inside x).ne' ((bd _).mpr h)
  have cf : Continuous F := (turn_c c (continuous_snd.comp continuous_snd)
    (cp.comp (continuous_fst.comp continuous_snd)) continuous_fst
    (fun p => clear p.2.1)).sub (ct.comp (continuous_fst.comp continuous_snd))
  let G := fun v : ℝ × ((X × PairSpace) × Circle) => F (1-v.1,v.2)
  have cg : Continuous G := cf.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  have sub : ({(0:ℝ)} : Set ℝ) ×ˢ (univ : Set ((X × PairSpace) × Circle)) ⊆
      {v | F v < 0} ∩ {v | 0 < G v} := by
    rintro ⟨t,x,z⟩ ⟨h,_⟩
    change t = 0 at h
    subst t
    change turn γ z (P x) 0 - θ x < 0 ∧ 0 < turn γ z (P x) (1-0) - θ x
    refine ⟨sub_neg.mpr ?_,sub_pos.mpr ?_⟩
    · simpa [turn,Mirror.change_const] using (angles x).1
    · rw [sub_zero,pos _ (inside x)]
      exact (angles x).2
  obtain ⟨U,V,op,_,a,b,g⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    ((isOpen_lt cf continuous_const).inter (isOpen_lt continuous_const cg)) sub
  obtain ⟨δ,dp,m⟩ := Metric.isOpen_iff.mp op _ (a (mem_singleton _))
  let l := min (δ/2) (1/2)
  have lp : 0 < l := lt_min (half_pos dp) (by norm_num)
  have lU : l ∈ U := by
    apply m
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos lp]
    exact (min_le_left _ _).trans_lt (half_lt_self dp)
  refine ⟨l,lp,min_le_right _ _,fun x z => ?_⟩
  have j := g (show (l,x,z) ∈ U ×ˢ V from ⟨lU,b (mem_univ _)⟩)
  exact ⟨sub_neg.mp j.1,sub_pos.mp j.2⟩

def Moves (γ : Circle → ℂ) (ρ : ℂ → ℝ) (k : ℝ)
    (P : X × PairSpace → ℂ) (θ : X × PairSpace → ℝ) (p : X × PairSpace) :=
  Inner ρ k (γ p.2.1) (γ p.2.2) ∧
    bearing (P p-γ p.2.2) / bearing (P p-γ p.2.1) = Circle.exp (θ p)

theorem moving_angles (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ)) (wrap : Essential ∅ (test γ ρ (1/2)))
    (kp : 0 < k) (cp : Continuous P) (ct : Continuous θ)
    (inside : ∀ x, 0 < ρ (P x)) (angles : ∀ x, θ x ∈ Ioo 0 (2*π)) :
    ∃ C : Set (X × PairSpace), IsCompact C ∧ IsConnected C ∧
      (∀ p ∈ C, Moves γ ρ k P θ p) ∧ ∀ x, ∃ q, (x,q) ∈ C := by
  obtain ⟨l,lp,lh,ends⟩ := moving_ends c pos bd cp ct inside angles
  obtain ⟨v,S,cs,con,yes,u,w⟩ := inside_band c inj cr bd miss wrap kp lp lh
  letI : ConnectedSpace S := isConnected_iff_connectedSpace.mp con
  letI : CompactSpace S := isCompact_iff_compactSpace.mp cs
  let f := fun p : X × ↥S => (p.1,orbit p.2.val)
  have cf : Continuous f := continuous_fst.prodMk
    (orbit_c.comp (continuous_subtype_val.comp continuous_snd))
  let g := fun p : X × ↥S => turn γ p.2.val.2 (P (f p)) p.2.val.1 - θ (f p)
  have off (x) : P x ∉ range γ := fun e => (inside x).ne' ((bd _).mpr e)
  have d : Continuous fun p : X × ↥S => p.2.val := continuous_subtype_val.comp continuous_snd
  have cg : Continuous g := (turn_c c (continuous_snd.comp d) (cp.comp cf)
    (continuous_fst.comp d) (fun p => off (f p))).sub (ct.comp cf)
  obtain ⟨C,ck,cn,h,all⟩ := Exchange.continuum_projection g cg ⟨_,u⟩ ⟨_,w⟩
    (fun x => sub_neg.mpr (ends _ _).1) (fun x => sub_pos.mpr (ends _ _).2)
  refine ⟨f '' C,ck.image cf,cn.image _ cf.continuousOn,?_,?_⟩
  · rintro _ ⟨p,m,rfl⟩
    refine ⟨yes _ p.2.property,?_⟩
    have t : turn γ p.2.val.2 (P (f p)) p.2.val.1 = θ (f p) := sub_eq_zero.mp (h _ m)
    rw [← t,turn_exp c (off _)]
    rfl
  intro x
  obtain ⟨p,m⟩ := all x
  exact ⟨_,(x,p),m,rfl⟩

end SquarePeg.ArcReturn
