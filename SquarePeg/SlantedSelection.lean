import SquarePeg.SlantedSeparation

/-! The slanted sweep for the actual side probe. -/
noncomputable section
namespace SquarePeg.Slanted
open Set Real Support Exchange RelativePhase SideIndex
open scoped unitInterval
variable {k : ℝ} {γ : Circle → ℂ} {ρ : ℂ → ℝ} {p : Position}

theorem lower_point (d : Defining γ ρ) (k : ℝ) (n : Circle) {z : ℂ} (pos : 0 < ρ z) :
    ∃ a, 0 ≤ ρ a ∧ back k n a < back k n z := by
  let f := fun t : ℝ => z + ((t : ℂ) * Complex.I) * (n : ℂ)
  have cf : Continuous (fun t => ρ (f t)) := d.cont.comp (by unfold f; fun_prop)
  obtain ⟨ε,hε,full⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const cf) 0
    (show 0 < ρ (f 0) by simpa [f] using pos)
  refine ⟨f (ε/2),le_of_lt (show 0 < ρ (f (ε/2)) from full ?_),?_⟩
  · simpa [Real.dist_eq,abs_of_pos hε] using half_lt_self hε
  · simp [back,depth,f,add_div,mul_div_cancel_right₀ _ n.coe_ne_zero]
    linarith

theorem bounds (d : Defining γ ρ) (hp : p ∈ pairs k γ)
    {z : ℂ} (hz : 0 ≤ ρ z) :
    back k p.1 (γ p.2.1) ≤ back k p.1 z ∧ depth p.1 z ≤ depth p.1 (γ p.2.2) := by
  have dc : Continuous (depth p.1) := depth_cont.comp (continuous_const.prodMk continuous_id)
  have bc : Continuous (back k p.1) := (back_cont k).comp (continuous_const.prodMk continuous_id)
  obtain ⟨a,ha,lo⟩ := d.region.exists_isMinOn ⟨z,hz⟩ bc.continuousOn
  obtain ⟨b,hb,hi⟩ := d.region.exists_isMaxOn ⟨z,hz⟩ dc.continuousOn
  have za : ρ a = 0 := by
    apply le_antisymm _ ha
    by_contra! h
    obtain ⟨w,hw,lt⟩ := lower_point d k p.1 h
    exact not_le.mpr lt (lo hw)
  have zb : ρ b = 0 := by
    apply le_antisymm _ hb
    by_contra! h
    obtain ⟨_,w,_,hw,_,lt⟩ := perturb d p.1 h
    exact not_le.mpr lt (hi hw)
  obtain ⟨u,rfl⟩ := (d.zero _).mp za
  obtain ⟨v,rfl⟩ := (d.zero _).mp zb
  exact ⟨(hp u).1.trans (lo hz),(hi hz).trans (hp v).2⟩

theorem strict_bounds (d : Defining γ ρ) (hp : p ∈ pairs k γ)
    {z : ℂ} (hz : 0 < ρ z) :
    back k p.1 (γ p.2.1) < back k p.1 z ∧ depth p.1 z < depth p.1 (γ p.2.2) := by
  obtain ⟨w,hw,lo⟩ := lower_point d k p.1 hz
  obtain ⟨_,v,_,hv,_,hi⟩ := perturb d p.1 hz
  exact ⟨(bounds d hp hw).1.trans_lt lo,hi.trans_le (bounds d hp hv).2⟩

def Y (n : Circle) (z : ℂ) := (z / (n : ℂ)).im

theorem coords (n : Circle) (b u : ℂ) :
    depth n (first b u) = depth n b + (Y n b - Y n u) ∧
    Y n (first b u) = Y n b + (depth n u - depth n b) ∧
    depth n (second b u) = depth n u + (Y n b - Y n u) ∧
    Y n (second b u) = Y n u + (depth n u - depth n b) := by
  simp only [depth,Y,first,second,add_div,mul_div_assoc,sub_div,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.I_re,Complex.I_im]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem width (sep : Separate k γ) (hp : p ∈ pairs k γ) :
    depth p.1 (γ p.2.1) < depth p.1 (γ p.2.2) := by
  apply lt_of_le_of_ne (hp p.2.1).2
  intro e
  apply sep (p.1,p.2.1,p.2.1) _ rfl
  exact fun v => ⟨(hp v).1,(hp v).2.trans e.ge⟩

theorem avoid (sep : Separate k γ) (d : Defining γ ρ) (hp : p ∈ pairs k γ)
    (t : ℝ) (ht : t ∈ Icc 0 (π/2)) : readPhase (phase γ ρ) p ≠ Circle.exp t := by
  intro hit
  obtain ⟨e,f⟩ := phase_coords (x := p.2.1) (y := p.2.2) (γ := γ) (ρ := ρ) hit
  have a := mul_nonneg (norm_nonneg (probe ρ (γ p.2.1) (γ p.2.2)))
    (cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith [ht.1,pi_pos],ht.2⟩))
  have b := mul_nonneg (norm_nonneg (probe ρ (γ p.2.1) (γ p.2.2)))
    (sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos]))
  rw [← e] at a
  rw [← f] at b
  have h := width sep hp
  have l := (hp p.2.2).1
  have m := (bounds d hp a).1
  have r := (bounds d hp b).2
  simp only [back,show ∀ z : ℂ, (z / (p.1 : ℂ)).im = Y p.1 z from fun z => rfl] at l m
  obtain ⟨c1,c2,c3,_⟩ := coords p.1 (γ p.2.1) (γ p.2.2)
  rw [c1,c2] at m
  rw [c3] at r
  rcases le_total 0 k with hk | hk
  · have z := mul_nonneg hk (sub_nonneg.mpr h.le)
    have y : Y p.1 (γ p.2.1) = Y p.1 (γ p.2.2) := by linarith
    rw [y] at m
    linarith
  · have z := mul_nonneg_of_nonpos_of_nonpos hk
      (show Y p.1 (γ p.2.1) - Y p.1 (γ p.2.2) ≤ 0 by linarith)
    linarith

theorem Gap.inside {f : I → Position} {x y : I} (sep : Separate k γ) (g : Gap k γ f x y)
    (d : Defining γ ρ) (hγ : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ))
    (chg : Changes (readPhase (phase γ ρ) ∘ f) x y) : InsideRoles γ ρ f x y := by
  have hit := g.hit (d.phase_cont hγ inj miss) (fun _ hp => avoid sep d hp) chg
  have fc := g.motion.1
  let len := fun s => ‖γ (f s).2.2 - γ (f s).2.1‖
  have c : Continuous len := by unfold len; fun_prop
  obtain ⟨s,_,lo⟩ := isCompact_univ.exists_isMinOn univ_nonempty c.continuousOn
  have ne (w) := (g.motion.2.2.1 w).1
  have pos (w) := norm_pos_iff.mpr (d.nonzero miss inj (ne w))
  refine ⟨len s,norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne (ne s).symm)),
    fun w => lo (mem_univ w),?_,?_⟩
  · obtain ⟨u,hu,e⟩ := hit (π/2) ⟨by positivity,le_rfl⟩
    obtain ⟨i,j⟩ := phase_coords (x := (f u).2.1) (y := (f u).2.2) (γ := γ) (ρ := ρ) e
    refine ⟨u,hu,(d.zero _).mp (by simpa using i),?_⟩
    simpa [j] using pos u
  · obtain ⟨v,hv,e⟩ := hit 0 ⟨le_rfl,by positivity⟩
    obtain ⟨i,j⟩ := phase_coords (x := (f v).2.1) (y := (f v).2.2) (γ := γ) (ρ := ρ) e
    refine ⟨v,hv,(d.zero _).mp (by simpa using j),?_⟩
    simpa [i] using pos v

def BothInside (γ : Circle → ℂ) (ρ : ℂ → ℝ) (p : Position) : Prop :=
  0 < ρ (first (γ p.2.1) (γ p.2.2)) ∧ 0 < ρ (second (γ p.2.1) (γ p.2.2))

/-- A single moving gap supports the two complementary third contacts and
a configuration having both remaining corners strictly inside. -/
theorem selection (sep : Separate k γ) (d : Defining γ ρ)
    (hγ : Continuous γ) (inj : Function.Injective γ) (miss : ¬ HasCenteredSquare (range γ))
    (ess : Essential ∅ (halfTest (phase γ ρ))) :
    ∃ (f : I → Position) (x y : I), Gap k γ f x y ∧
      Changes (readPhase (phase γ ρ) ∘ f) x y ∧ InsideRoles γ ρ f x y ∧
      ∃ t ∈ Ioo x y, BothInside γ ρ (f t) := by
  have cf := d.phase_cont hγ inj miss
  obtain ⟨f,x,y,g,c⟩ := sweep sep hγ inj cf ess (fun _ hp => avoid sep d hp)
  obtain ⟨t,ht,e⟩ := g.hit cf (fun _ hp => avoid sep d hp) c (π/4)
    ⟨by positivity,by linarith [pi_pos]⟩
  have pos := norm_pos_iff.mpr (d.nonzero miss inj (g.motion.2.2.1 t).1)
  refine ⟨f,x,y,g,c,g.inside sep d hγ inj miss c,t,ht,?_⟩
  obtain ⟨a,b⟩ := phase_coords (x := (f t).2.1) (y := (f t).2.2) (γ := γ) (ρ := ρ) e
  unfold BothInside
  rw [a,b,Real.cos_pi_div_four,Real.sin_pi_div_four]
  constructor <;> positivity

end SquarePeg.Slanted
