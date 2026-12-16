import SquarePeg.PerpendicularCarrier

/-!
# A real chord angle on the universal strip

All angles here use radians. The strip s < t < s + 2π is convex.
We use compactness of the homotopy interval, without any compactness
assumption on the strip.
-/

noncomputable section
namespace SquarePeg.ChordAngle
open Set Real RelativePhase AlignedIncidence
open scoped unitInterval

private theorem along (f : I → Circle) (hf : Continuous f) (f0 : f 0 = 1) :
    ∃ g : I → ℝ, Continuous g ∧ (∀ t, Circle.exp (g t) = f t) ∧ g 0 = 0 := by
  have h : ¬ Essential {0} f := by
    intro h
    have k : Essential ({0} : Set I) (fun _ => (1:Circle)) := by
      apply essential_homotopy h (fun p : I × I => f (min p.1 p.2))
        (hf.comp (continuous_fst.min continuous_snd)) 1 0
      · intro t; rw [min_eq_right (show t ≤ (1:I) from le_top)]
      · intro t; rw [min_eq_left (show (0:I) ≤ t from bot_le),f0]
      · rintro t y hy
        have z : y = 0 := hy
        rw [z,min_eq_right (show (0:I) ≤ t from bot_le)]
    exact k ⟨fun _ => 0,continuous_const,fun _ => Circle.exp_zero,fun _ _ => rfl⟩
  obtain ⟨g,hg,e,z⟩ := not_not.mp h
  exact ⟨g,hg,e,z 0 rfl⟩

/-- A homotopy starting at one lifts continuously at its terminal slice. -/
theorem terminal_lift {X : Type*} [TopologicalSpace X]
    (F : X × I → Circle) (hc : Continuous F) (f0 : ∀ x, F (x,0) = 1) :
    ∃ l : X → ℝ, Continuous l ∧ ∀ x, Circle.exp (l x) = F (x,1) := by
  choose g hg he hz using fun x => along (fun t => F (x,t))
    (hc.comp (continuous_const.prodMk continuous_id)) (f0 x)
  refine ⟨fun x => g x 1,?_,fun x => he x 1⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  let Q := fun p : X × I => F p / F (x,p.2)
  have hQ : Continuous Q := hc.div' (hc.comp (continuous_const.prodMk continuous_snd))
  let V := {p : X × I | (Q p : ℂ) ∈ Complex.slitPlane}
  have hV : IsOpen V := Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp hQ)
  have sub : ({x} : Set X) ×ˢ (univ : Set I) ⊆ V := by
    rintro ⟨a,t⟩ ⟨ha,_⟩
    have eq : a = x := ha
    subst a
    change (↑(F (x,t) / F (x,t)) : ℂ) ∈ Complex.slitPlane
    rw [div_self',Circle.coe_one]
    exact Complex.one_mem_slitPlane
  obtain ⟨U,W,op,_,hx,full,box⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hV sub
  have all (a) (ha : a ∈ U) (t) : (a,t) ∈ V :=
    box (show (a,t) ∈ U ×ˢ W from ⟨ha,full (mem_univ _)⟩)
  have cx : ContinuousAt (fun a => Complex.arg (Q (a,1) : ℂ) + g x 1) x :=
    (ContinuousAt.comp' (f := fun a => (Q (a,1) : ℂ)) (x := x)
      (Complex.continuousAt_arg (all x (hx (mem_singleton x)) 1))
      (continuous_subtype_val.comp (hQ.comp
        (continuous_id.prodMk continuous_const))).continuousAt).add continuousAt_const
  apply cx.congr
  apply (op.eventually_mem (hx (mem_singleton x))).mono
  intro a ha
  let l := fun t => Complex.arg (Q (a,t) : ℂ) + g x t
  have hl : Continuous l := by
    apply Continuous.add _ (hg x)
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ContinuousAt.comp' (f := fun t => (Q (a,t) : ℂ))
      (Complex.continuousAt_arg (all a ha t)) (continuous_subtype_val.comp
        (hQ.comp (continuous_const.prodMk continuous_id))).continuousAt
  have eq : l = g a := by
    apply (T2Space.isSeparatedMap Circle.exp).eq_of_comp_eq
      isLocalHomeomorph_circleExp.isLocallyInjective hl (hg a) _ 0
    · simp [l,Q,hz,f0]
    · ext1 t
      simp only [Function.comp_apply,l,Q,Circle.exp_add,Circle.exp_arg,he,div_mul_cancel]
  exact congrFun eq 1

def strip : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 < p.1 + 2 * π}

theorem convex_strip : Convex ℝ strip := by
  let f := LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ
  have e : strip = {p | 0 < f p} ∩ {p | f p < 2 * π} := by
    ext p
    simp only [strip,mem_setOf_eq,mem_inter_iff,f,LinearMap.sub_apply,LinearMap.snd_apply,
      LinearMap.fst_apply,sub_pos]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [e]
  exact (convex_halfSpace_gt f.isLinear 0).inter (convex_halfSpace_lt f.isLinear _)

/-- Exponential is injective across a strict forward gap of less than one turn. -/
theorem apart {s t : ℝ} (a : s < t) (b : t < s + 2 * π) :
    Circle.exp t ≠ Circle.exp s := by
  intro h
  obtain ⟨m,e⟩ := Circle.exp_eq_exp.mp h
  rcases le_or_gt m 0 with hn|hp
  · have k : (m:ℝ) ≤ 0 := by exact_mod_cast hn
    linarith [mul_nonpos_of_nonpos_of_nonneg k two_pi_pos.le]
  · have k : (1:ℝ) ≤ m := by exact_mod_cast (show (1:ℤ) ≤ m by omega)
    linarith [mul_le_mul_of_nonneg_right k two_pi_pos.le]

def chord (γ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ := γ p.2 - γ p.1

def turn (p : ℝ × ℝ) := (p.2,p.1 + 2*π)

theorem turn_mem {p} (hp : p ∈ strip) : turn p ∈ strip := by
  exact ⟨hp.2,add_lt_add_right hp.1 _⟩

theorem turn_cont : Continuous turn :=
  continuous_snd.prodMk (continuous_fst.add continuous_const)

theorem chord_cont {γ} (hc : Continuous γ) : Continuous (chord γ) :=
  (hc.comp continuous_snd).sub (hc.comp continuous_fst)

/-- A real lift on the entire strip of ordered pairs. -/
theorem strip_lift {γ : ℝ → ℂ} (hc : Continuous γ)
    (sep : ∀ p ∈ strip, chord γ p ≠ 0) :
    ∃ T : ℝ × ℝ → ℝ, ContinuousOn T strip ∧
      ∀ p ∈ strip, Circle.exp (T p) = bearing (chord γ p) := by
  classical
  let a : ℝ × ℝ := (0,π)
  have ha : a ∈ strip := ⟨pi_pos,by dsimp [a]; linarith [pi_pos]⟩
  let H := fun p : ↥strip × I => (1-p.2.val) • a + p.2.val • p.1.val
  have ch : Continuous H := by unfold H; fun_prop
  have mem (p : ↥strip × I) : H p ∈ strip :=
    convex_strip ha p.1.property (sub_nonneg.mpr p.2.property.2) p.2.property.1
      (sub_add_cancel _ _)
  let B := bearing (chord γ a)
  let F := fun p => bearing (chord γ (H p)) / B
  have cf : Continuous F :=
    (continuous_bearing ((chord_cont hc).comp ch) (fun p => sep _ (mem p))).div' continuous_const
  obtain ⟨l,hl,le⟩ := terminal_lift F cf (by intro x; simp [F,H,B])
  let T := fun p => if h : p ∈ strip then l ⟨p,h⟩ + Complex.arg (B : ℂ) else 0
  refine ⟨T,continuousOn_iff_continuous_restrict.mpr ?_,?_⟩
  · have e : strip.restrict T = fun p => l p + Complex.arg (B : ℂ) := by
      ext p
      simp [Set.restrict,T]
    rw [e]
    exact hl.add continuous_const
  · intro p hp
    simp only [T,dif_pos hp,Circle.exp_add,le,Circle.exp_arg]
    simp [F,H]

/-- The real angle gained by a forward swap is constant on the strip. -/
theorem swap_constant {γ : ℝ → ℂ} (per : Function.Periodic γ (2*π))
    (sep : ∀ p ∈ strip, chord γ p ≠ 0)
    {T : ℝ × ℝ → ℝ} (ht : ContinuousOn T strip)
    (he : ∀ p ∈ strip, Circle.exp (T p) = bearing (chord γ p)) :
    ∀ p ∈ strip, ∀ q ∈ strip, T (turn p) - T p = T (turn q) - T q := by
  intro p hp q hq
  apply (T2Space.isSeparatedMap Circle.exp).eqOn_of_comp_eqOn
    isLocalHomeomorph_circleExp.isLocallyInjective convex_strip.isPreconnected
    ((ht.comp turn_cont.continuousOn (fun _ h => turn_mem h)).sub ht)
    (continuousOn_const (c := T (turn q) - T q)) _ hq rfl hp
  intro u hu
  have neg (v) (hv : v ∈ strip) :
      Circle.exp (T (turn v) - T v) = Circle.exp π := by
    have e : chord γ (turn v) = - chord γ v := by simp [chord,turn,per _]
    rw [Circle.exp_sub,he _ (turn_mem hv),he _ hv,e,div_eq_iff_eq_mul]
    apply Circle.ext
    rw [Circle.coe_mul,Circle.coe_exp,Complex.exp_pi_mul_I,neg_one_mul]
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sep _ hv)))
    rw [mul_neg,Exchange.radial]
    simpa only [norm_neg] using Exchange.radial (-chord γ v)
  exact (neg _ hu).trans (neg _ hq).symm

end SquarePeg.ChordAngle
