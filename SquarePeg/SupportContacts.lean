import SquarePeg.SupportSweep
import SquarePeg.ProtectedMidpoint
import SquarePeg.SideIndex

/-!
# Both actual inside-contact roles on the same support gap

A continuous defining function for the curve is positive inside.
Only its zero set and compactness of the nonnegative region matter.
The global winding input concerns the side test on one parameter
half-turn. The result does not assume any support contact data.
-/

noncomputable section
namespace SquarePeg.Support
open Set Real Exchange RelativePhase AlignedIncidence SideIndex
open scoped unitInterval

structure Defining (γ : Circle → ℂ) (ρ : ℂ → ℝ) : Prop where
  cont : Continuous ρ
  zero : ∀ z, ρ z = 0 ↔ z ∈ range γ
  region : IsCompact {z | 0 ≤ ρ z}

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {p : Position}

theorem depth_translate (n : Circle) (z : ℂ) (r : ℝ) :
    depth n (z + (r : ℂ) * (n : ℂ)) = depth n z + r := by
  simp only [depth,add_div,mul_div_cancel_right₀ _ n.coe_ne_zero,Complex.add_re,
    Complex.ofReal_re]

theorem perturb (d : Defining γ ρ) (n : Circle) {z : ℂ} (pos : 0 < ρ z) :
    ∃ a b, 0 ≤ ρ a ∧ 0 ≤ ρ b ∧ depth n a < depth n z ∧ depth n z < depth n b := by
  let f := fun t : ℝ => z + (t:ℂ) * (n:ℂ)
  have cf : Continuous (fun t => ρ (f t)) := d.cont.comp (by unfold f; fun_prop)
  obtain ⟨ε,hε,full⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const cf) 0
    (show 0 < ρ (f 0) by simpa [f] using pos)
  have h (t : ℝ) (ht : |t| < ε) : 0 ≤ ρ (f t) :=
    le_of_lt (show 0 < ρ (f t) from full (by simpa [Metric.mem_ball,Real.dist_eq] using ht))
  refine ⟨f (-(ε/2)),f (ε/2),h _ ?_,h _ ?_,?_,?_⟩
  · rw [abs_neg,abs_of_pos (half_pos hε)]; linarith
  · rw [abs_of_pos (half_pos hε)]; linarith
  · unfold f; rw [depth_translate]; linarith
  · unfold f; rw [depth_translate]; linarith

theorem Defining.bounds (d : Defining γ ρ) (hp : p ∈ Pivots γ)
    {z : ℂ} (hz : 0 ≤ ρ z) :
    depth p.1 (γ p.2.1) ≤ depth p.1 z ∧ depth p.1 z ≤ depth p.1 (γ p.2.2) := by
  have dc : Continuous (depth p.1) := depth_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨a,ha,lo⟩ := d.region.exists_isMinOn ⟨z,hz⟩ dc.continuousOn
  obtain ⟨b,hb,hi⟩ := d.region.exists_isMaxOn ⟨z,hz⟩ dc.continuousOn
  have za : ρ a = 0 := by
    apply le_antisymm _ ha
    by_contra! h
    obtain ⟨w,_,hw,_,lt,_⟩ := perturb d p.1 h
    exact not_le.mpr lt (lo hw)
  have zb : ρ b = 0 := by
    apply le_antisymm _ hb
    by_contra! h
    obtain ⟨_,w,_,hw,_,lt⟩ := perturb d p.1 h
    exact not_le.mpr lt (hi hw)
  obtain ⟨u,rfl⟩ := (d.zero _).mp za
  obtain ⟨v,rfl⟩ := (d.zero _).mp zb
  exact ⟨(hp u).1.trans (lo hz),(hi hz).trans (hp v).2⟩

theorem Defining.strict_bounds (d : Defining γ ρ) (hp : p ∈ Pivots γ)
    {z : ℂ} (hz : 0 < ρ z) :
    depth p.1 (γ p.2.1) < depth p.1 z ∧ depth p.1 z < depth p.1 (γ p.2.2) := by
  obtain ⟨a,b,ha,hb,left,right⟩ := perturb d p.1 hz
  exact ⟨(d.bounds hp ha).1.trans_lt left,right.trans_le (d.bounds hp hb).2⟩

def first (q c : ℂ) := q + Complex.I * (c - q)
def second (q c : ℂ) := c + Complex.I * (c - q)

theorem Defining.no_both (d : Defining γ ρ) (miss : ¬ HasCenteredSquare (range γ))
    (inj : Function.Injective γ) {x y : Circle} (ne : x ≠ y) :
    ¬ (ρ (first (γ x) (γ y)) = 0 ∧ ρ (second (γ x) (γ y)) = 0) := by
  rintro ⟨e,f⟩
  have hγ : γ x ≠ γ y := inj.ne ne
  apply miss
  have per : first (γ x) (γ y) - γ y = Complex.I * (second (γ x) (γ y) - γ x) := by
    unfold first second
    linear_combination (γ x - γ y) * Complex.I_sq
  have neq : second (γ x) (γ y) - γ x ≠ 0 := by
    intro eq
    rw [eq,mul_zero] at per
    unfold first at per
    unfold second at eq
    exact hγ (sub_eq_zero.mp (by linear_combination (per - eq) / 2))
  exact square_of_centered_diagonals ⟨x,rfl⟩ ⟨y,rfl⟩ ((d.zero _).mp f) ((d.zero _).mp e)
    neq per (by unfold first second; ring)

def phase (γ : Circle → ℂ) (ρ : ℂ → ℝ) (x y : Circle) :=
  bearing (probe ρ (γ x) (γ y))

theorem probe_coords (ρ : ℂ → ℝ) (x y : ℂ) :
    (probe ρ x y).re = ρ (first x y) ∧ (probe ρ x y).im = ρ (second x y) := by
  simp [probe,first,second]

variable {x y : Circle}

theorem Defining.nonzero (d : Defining γ ρ) (miss : ¬ HasCenteredSquare (range γ))
    (inj : Function.Injective γ) (ne : x ≠ y) : probe ρ (γ x) (γ y) ≠ 0 := by
  intro eq
  obtain ⟨e,f⟩ := probe_coords ρ (γ x) (γ y)
  rw [eq,Complex.zero_re] at e
  rw [eq,Complex.zero_im] at f
  exact d.no_both miss inj ne ⟨e.symm,f.symm⟩

theorem phase_coords {t : ℝ} (eq : phase γ ρ x y = Circle.exp t) :
    ρ (first (γ x) (γ y)) = ‖probe ρ (γ x) (γ y)‖ * cos t ∧
    ρ (second (γ x) (γ y)) = ‖probe ρ (γ x) (γ y)‖ * sin t := by
  have k := Exchange.radial (probe ρ (γ x) (γ y))
  unfold phase at eq
  rw [eq,Circle.coe_exp] at k
  rw [← (probe_coords ρ (γ x) (γ y)).1,← (probe_coords ρ (γ x) (γ y)).2]
  constructor
  · simpa [Complex.mul_re,Complex.exp_ofReal_mul_I_re] using congrArg Complex.re k.symm
  · simpa [Complex.mul_im,Complex.exp_ofReal_mul_I_im] using congrArg Complex.im k.symm

theorem Defining.avoid (d : Defining γ ρ) (miss : ¬ HasCenteredSquare (range γ))
    (hγ : Continuous γ) (inj : Function.Injective γ) (hp : p ∈ Pivots γ)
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
  have same : depth p.1 (first (γ p.2.1) (γ p.2.2)) - depth p.1 (γ p.2.1) =
      depth p.1 (second (γ p.2.1) (γ p.2.2)) - depth p.1 (γ p.2.2) := by
    rw [← depth_sub,← depth_sub,first,second,add_sub_cancel_left,add_sub_cancel_left]
  apply d.no_both miss inj (pivot_allowed hγ inj hp).1
  constructor
  · apply le_antisymm _ a
    by_contra! k
    linarith [(d.strict_bounds hp k).1,(d.bounds hp b).2]
  · apply le_antisymm _ b
    by_contra! k
    linarith [(d.strict_bounds hp k).2,(d.bounds hp a).1]

theorem Defining.phase_cont (d : Defining γ ρ) (hγ : Continuous γ)
    (inj : Function.Injective γ) (miss : ¬ HasCenteredSquare (range γ)) :
    ContinuousOn (fun p : Circle × Circle => phase γ ρ p.1 p.2) {p | p.1 ≠ p.2} := by
  apply continuousOn_iff_continuous_restrict.mpr
  have hρ := d.cont
  apply continuous_bearing
  · unfold probe; fun_prop
  · exact fun p => d.nonzero miss inj p.property

/-- Two genuine ordered-base contacts with a strictly interior missing
point, one of each role. They lie in the same gap with the same fixed
endpoint. Their base lengths share one positive lower bound. -/
def InsideRoles (γ : Circle → ℂ) (ρ : ℂ → ℝ) (f : I → Position) (x y : I) : Prop :=
  ∃ δ : ℝ,
      0 < δ ∧ (∀ s, δ ≤ ‖γ (f s).2.2 - γ (f s).2.1‖) ∧
      (∃ s ∈ Ioo x y, first (γ (f s).2.1) (γ (f s).2.2) ∈ range γ ∧
        0 < ρ (second (γ (f s).2.1) (γ (f s).2.2))) ∧
      (∃ s ∈ Ioo x y, second (γ (f s).2.1) (γ (f s).2.2) ∈ range γ ∧
        0 < ρ (first (γ (f s).2.1) (γ (f s).2.2)))

theorem Gap.inside {f : I → Position} {x y : I} (g : Gap γ f x y)
    (d : Defining γ ρ) (hγ : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ))
    (chg : Changes (readPhase (phase γ ρ) ∘ f) x y) : InsideRoles γ ρ f x y := by
  have hit := g.hit (d.phase_cont hγ inj miss) (fun _ hp => d.avoid miss hγ inj hp) chg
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

theorem Defining.support_contacts (d : Defining γ ρ)
    (hγ : Continuous γ) (inj : Function.Injective γ) (miss : ¬ HasCenteredSquare (range γ))
    (ess : Essential ∅ (halfTest (phase γ ρ))) :
    ∃ (f : I → Position) (x y : I), Gap γ f x y ∧
      Changes (readPhase (phase γ ρ) ∘ f) x y ∧ InsideRoles γ ρ f x y := by
  obtain ⟨f,x,y,g,chg⟩ := support_sweep hγ inj (d.phase_cont hγ inj miss) ess
    (fun _ hp => d.avoid miss hγ inj hp)
  exact ⟨f,x,y,g,chg,g.inside d hγ inj miss chg⟩

end SquarePeg.Support
