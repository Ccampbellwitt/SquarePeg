import SquarePeg.UniformSelection

/-! A single open passage with both predictions inside and opposite contact roles at its ends. -/

noncomputable section
namespace SquarePeg.Slanted
open Set Real Support Exchange SideIndex
open scoped unitInterval

variable {x y : I}

private theorem rise {v : I → ℝ} (xy : x ≤ y) (cv : ContinuousOn v (Icc x y))
    (low : v x < 0) (high : π/2 < v y) :
    ∃ a b : I, x < a ∧ a < b ∧ b < y ∧ v a = 0 ∧ v b = π/2 ∧
      ∀ t ∈ Ioo a b, v t ∈ Ioo 0 (π/2) := by
  have pos := half_pos pi_pos
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc xy cv
    (show π/2 ∈ Icc (v x) (v y) from ⟨(low.trans pos).le,high.le⟩)
  let T := Icc x y ∩ v ⁻¹' {π/2}
  have ct : IsClosed T := cv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨b,⟨⟨xb,by'⟩,eb⟩,first⟩ := ct.isCompact.exists_isLeast ⟨u,hu,eu⟩
  change v b = π/2 at eb
  have cv' := cv.mono (Icc_subset_Icc_right by')
  obtain ⟨w,hw,ew⟩ := intermediate_value_Icc xb cv'
    (show (0:ℝ) ∈ Icc (v x) (v b) from ⟨low.le,pos.le.trans eb.ge⟩)
  let S := Icc x b ∩ v ⁻¹' {0}
  have cs : IsClosed S := cv'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨a,⟨⟨xa,ab⟩,ea⟩,last⟩ := cs.isCompact.exists_isGreatest ⟨w,hw,ew⟩
  change v a = 0 at ea
  refine ⟨a,b,xa.lt_of_ne (by rintro rfl; linarith),ab.lt_of_ne (by rintro rfl; linarith),
    by'.lt_of_ne (by rintro rfl; linarith),ea,eb,?_⟩
  rintro t ⟨at',tb⟩
  constructor
  · apply lt_of_not_ge
    intro h
    obtain ⟨s,hs,es⟩ := intermediate_value_Icc tb.le
      (cv'.mono (Icc_subset_Icc_left (xa.trans at'.le)))
      (show (0:ℝ) ∈ Icc (v t) (v b) from ⟨h,pos.le.trans eb.ge⟩)
    exact not_le_of_gt (at'.trans_le hs.1) (last (show s ∈ S from ⟨⟨xa.trans (at'.le.trans hs.1),hs.2⟩,es⟩))
  · apply lt_of_not_ge
    intro h
    obtain ⟨s,hs,es⟩ := intermediate_value_Icc at'.le (cv'.mono (Icc_subset_Icc xa tb.le))
      (show π/2 ∈ Icc (v a) (v t) from ⟨ea.trans_le pos.le,h⟩)
    exact not_le_of_gt (hs.2.trans_lt tb)
      (first (show s ∈ T from ⟨⟨xa.trans hs.1,hs.2.trans (tb.le.trans by')⟩,es⟩))

private theorem cut_bounds {z : Circle} (avoid : ∀ t ∈ Icc 0 (π/2), z ≠ Circle.exp t) :
    π/2 - 2*π < cut 0 z ∧ cut 0 z < 0 := by
  constructor
  · rw [← cut_fixed avoid (show π/2 ∈ Icc 0 (π/2) from ⟨by positivity,le_rfl⟩)]
    unfold cut
    linarith [(Complex.arg_mem_Ioc ((z / Circle.exp (π/2) * Circle.exp π : Circle) : ℂ)).1]
  · apply lt_of_le_of_ne
    · unfold cut
      linarith [(Complex.arg_mem_Ioc ((z / Circle.exp 0 * Circle.exp π : Circle) : ℂ)).2]
    · intro e
      exact avoid 0 ⟨le_rfl,by positivity⟩ ((exp_cut 0 z).symm.trans (congrArg Circle.exp e))

private theorem above {A B l : ℝ} (less : A + 2*π ≤ B)
    (rise : B + π/2 - 2*π < l) : π/2 < l - A := by linarith

/-- A change of lift forces an entire open quarter passage. During that
passage the phase can backtrack, but it cannot leave the open quadrant. -/
theorem quarter_passage {z : I → Circle} (xy : x ≤ y)
    (ax : ∀ t ∈ Icc 0 (π/2), z x ≠ Circle.exp t)
    (ay : ∀ t ∈ Icc 0 (π/2), z y ≠ Circle.exp t) (jump : Changes z x y) :
    ∃ a b : I, x < a ∧ a < b ∧ b < y ∧
      ((z a = Circle.exp 0 ∧ z b = Circle.exp (π/2)) ∨
       (z a = Circle.exp (π/2) ∧ z b = Circle.exp 0)) ∧
      ∀ t ∈ Ioo a b, ∃ s ∈ Ioo 0 (π/2), z t = Circle.exp s := by
  obtain ⟨L,c,e,change⟩ := jump
  let A := L x - cut 0 (z x)
  let B := L y - cut 0 (z y)
  have ea : Circle.exp A = 1 := by
    rw [show A = _ from rfl,Circle.exp_sub,e x (left_mem_Icc.mpr xy),exp_cut,div_self']
  have eb : Circle.exp B = 1 := by
    rw [show B = _ from rfl,Circle.exp_sub,e y (right_mem_Icc.mpr xy),exp_cut,div_self']
  have lx : A + π/2 - 2*π < L x ∧ L x < A := by
    unfold A
    constructor <;> linarith [(cut_bounds ax).1,(cut_bounds ax).2]
  have ly : B + π/2 - 2*π < L y ∧ L y < B := by
    unfold B
    constructor <;> linarith [(cut_bounds ay).1,(cut_bounds ay).2]
  rcases lt_or_gt_of_ne (show A ≠ B from change) with l|r
  · have less : A + 2*π ≤ B :=
      le_of_not_gt (fun h => ChordAngle.apart l h (eb.trans ea.symm))
    have angle (u : I) (hu : u ∈ Icc x y) : z u = Circle.exp (L u - A) := by
      rw [Circle.exp_sub,e u hu,ea,div_one]
    obtain ⟨a,b,xa,ab,by',ua,ub,openI⟩ := rise xy (c.sub (continuousOn_const (c := A)))
      (sub_lt_zero.mpr lx.2) (above less ly.1)
    refine ⟨a,b,xa,ab,by',.inl ⟨?_,?_⟩,?_⟩
    · rw [angle a ⟨xa.le,(ab.trans by').le⟩,ua]
    · rw [angle b ⟨(xa.trans ab).le,by'.le⟩,ub]
    · intro t ht
      exact ⟨_,openI _ ht,angle t ⟨(xa.trans ht.1).le,(ht.2.trans by').le⟩⟩
  · have less : B + 2*π ≤ A :=
      le_of_not_gt (fun h => ChordAngle.apart r h (ea.trans eb.symm))
    have angle (u : I) (hu : u ∈ Icc x y) : z u = Circle.exp (L u - B) := by
      rw [Circle.exp_sub,e u hu,eb,div_one]
    let v := fun u => π/2 - (L u - B)
    have cv : ContinuousOn v (Icc x y) := continuousOn_const.sub (c.sub continuousOn_const)
    obtain ⟨a,b,xa,ab,by',ua,ub,openI⟩ := rise xy cv
      (sub_lt_zero.mpr (above less lx.1))
      (by simpa using sub_lt_sub_left (sub_lt_zero.mpr ly.2) (π/2))
    unfold v at ua ub openI
    refine ⟨a,b,xa,ab,by',.inr ⟨?_,?_⟩,?_⟩
    · rw [angle a ⟨xa.le,(ab.trans by').le⟩,(sub_eq_zero.mp ua).symm]
    · rw [angle b ⟨(xa.trans ab).le,by'.le⟩,sub_eq_self.mp ub]
    · intro t ht
      refine ⟨L t - B,?_,angle t ⟨(xa.trans ht.1).le,(ht.2.trans by').le⟩⟩
      exact ⟨(sub_lt_self_iff _).mp (openI t ht).2,sub_pos.mp (openI t ht).1⟩

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {k : ℝ} {f : I → Position}

def FirstOn (γ : Circle → ℂ) (ρ : ℂ → ℝ) (p : Position) : Prop :=
  ρ (first (γ p.2.1) (γ p.2.2)) = 0 ∧ 0 < ρ (second (γ p.2.1) (γ p.2.2))

def SecondOn (γ : Circle → ℂ) (ρ : ℂ → ℝ) (p : Position) : Prop :=
  0 < ρ (first (γ p.2.1) (γ p.2.2)) ∧ ρ (second (γ p.2.1) (γ p.2.2)) = 0

/-- The complementary contacts occur at the ends of one interval.
Both missing corners are strictly inside for its entire open duration. -/
theorem Gap.inside_interval (g : Gap k γ f x y) (sep : Separate k γ) (d : Defining γ ρ)
    (inj : Function.Injective γ) (miss : ¬ HasCenteredSquare (range γ))
    (chg : Changes (readPhase (phase γ ρ) ∘ f) x y) :
    ∃ a b : I, x < a ∧ a < b ∧ b < y ∧
      ((FirstOn γ ρ (f a) ∧ SecondOn γ ρ (f b)) ∨
       (SecondOn γ ρ (f a) ∧ FirstOn γ ρ (f b))) ∧
      ∀ t ∈ Ioo a b, BothInside γ ρ (f t) := by
  let z := readPhase (phase γ ρ) ∘ f
  obtain ⟨a,b,xa,ab,by',ends,mid⟩ := quarter_passage (z := z) g.lt.le
    (avoid sep d g.left) (avoid sep d g.right) chg
  have pos (t) := norm_pos_iff.mpr (d.nonzero miss inj (g.motion.2.2.1 t).1)
  have data (t) (r : ℝ) (er : z t = Circle.exp r) :=
    phase_coords (x := (f t).2.1) (y := (f t).2.2) (γ := γ) (ρ := ρ) er
  have firstOn (t) (e : z t = Circle.exp (π/2)) : FirstOn γ ρ (f t) := by
    obtain ⟨u,v⟩ := data t _ e
    unfold FirstOn
    simpa [u,v] using pos t
  have secondOn (t) (e : z t = Circle.exp 0) : SecondOn γ ρ (f t) := by
    obtain ⟨u,v⟩ := data t _ e
    unfold SecondOn
    simpa [u,v] using pos t
  refine ⟨a,b,xa,ab,by',?_,?_⟩
  · rcases ends with ⟨u,v⟩|⟨u,v⟩
    · exact .inr ⟨secondOn a u,firstOn b v⟩
    · exact .inl ⟨firstOn a u,secondOn b v⟩
  · intro t ht
    obtain ⟨s,hs,e⟩ := mid t ht
    obtain ⟨u,v⟩ := data t s e
    unfold BothInside
    rw [u,v]
    exact ⟨mul_pos (pos t) (cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos (half_pos pi_pos)).trans hs.1,hs.2⟩),
      mul_pos (pos t) (sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (half_lt_self pi_pos)))⟩

/-- The same positive bounds hold on a full passage at every sufficiently
negative tilt, including the two opposite third contacts. -/
theorem uniform_inside_intervals (d : Defining γ ρ) (hγ : Continuous γ)
    (inj : Function.Injective γ) (miss : ¬ HasCenteredSquare (range γ))
    (ess : RelativePhase.Essential ∅ (halfTest (phase γ ρ))) :
    ∃ k₀ ε τ : ℝ, k₀ < 0 ∧ 0 < ε ∧ 0 < τ ∧ ∀ k ≤ k₀,
      ∃ (f : I → Position) (x y a b : I), Gap k γ f x y ∧
        Changes (readPhase (phase γ ρ) ∘ f) x y ∧ x < a ∧ a < b ∧ b < y ∧
        ((FirstOn γ ρ (f a) ∧ SecondOn γ ρ (f b)) ∨
         (SecondOn γ ρ (f a) ∧ FirstOn γ ρ (f b))) ∧
        (∀ t ∈ Ioo a b, BothInside γ ρ (f t)) ∧
        ∀ t ∈ Icc x y, ε ≤ ‖γ (f t).2.2 - γ (f t).2.1‖ ∧
          τ ≤ ‖probe ρ (γ (f t).2.1) (γ (f t).2.2)‖ := by
  obtain ⟨k₀,ε,neg,pe,all⟩ := uniform_gap_scale hγ inj
  obtain ⟨τ,pt,margin⟩ := probe_margin d hγ inj miss pe
  refine ⟨k₀,ε,τ,neg,pe,pt,fun k hk => ?_⟩
  obtain ⟨sep,scale⟩ := all k hk
  obtain ⟨f,x,y,g,c,_,_⟩ := selection sep d hγ inj miss ess
  obtain ⟨a,b,xa,ab,by',ends,openI⟩ := g.inside_interval sep d inj miss c
  refine ⟨f,x,y,a,b,g,c,xa,ab,by',ends,openI,?_⟩
  intro s hs
  have l := scale g s hs
  exact ⟨l,margin _ _ l⟩

end SquarePeg.Slanted
