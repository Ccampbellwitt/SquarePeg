import SquarePeg.FirstLastAngle

/-!
# Direction of a chord relative to its initial parameter

The signed degree of the directed chord angle is +1 or -1.
The correction term is a continuous real function on the full
open cylinder. Its value at a reversed chord is determined
exactly, without an integer ambiguity.
-/

noncomputable section
namespace SquarePeg.ChordAngle
open Set Real AlignedIncidence Exchange

variable {γ : Circle → ℂ}

/-- An argument in a strict positive turn for every parameter different from one. -/
theorem positive_arg {w : Circle} (ne : w ≠ 1) :
    ∃ t ∈ Ioo (0:ℝ) (2*π), Circle.exp t = w := by
  let t := Complex.arg (w:ℂ)
  have ht : t ∈ Ioc (-π) π := Complex.arg_mem_Ioc _
  have e : Circle.exp t = w := Circle.exp_arg w
  have hn : t ≠ 0 := by intro h; rw [h,Circle.exp_zero] at e; exact ne e.symm
  rcases lt_or_gt_of_ne hn with h|h
  · exact ⟨t+2*π,⟨by linarith [ht.1,pi_pos],by linarith⟩,(Circle.exp_add_two_pi t).trans e⟩
  · exact ⟨t,⟨h,by linarith [ht.2,pi_pos]⟩,e⟩

private theorem support (hc : Continuous γ) (hin : Function.Injective γ) :
    ∃ a : ℝ, (∀ x : ℝ, (γ (Circle.exp a)).re ≤ (γ (Circle.exp x)).re) ∧
      ∃ t ∈ Ioo (0:ℝ) (2*π), (γ (Circle.exp a)).re < (γ (Circle.exp (a+t))).re := by
  haveI : ConnectedSpace Circle :=
    Function.Surjective.connectedSpace (f := Circle.exp)
      (fun z => ⟨_,Circle.exp_arg z⟩) Circle.exp.continuous
  obtain ⟨u,_,lo⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := Circle))
    (Complex.continuous_re.comp hc).continuousOn
  have low (w : Circle) : (γ u).re ≤ (γ w).re := lo (mem_univ w)
  have high : ∃ w, (γ u).re < (γ w).re := by
    by_contra! no
    have same (w) := le_antisymm (no w) (low w)
    have h : Continuous antipode := by
      apply (continuous_induced_rng (f := fun z : Circle => (z : ℂ)) (g := antipode)).2
      have hv : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
      exact hv.neg
    obtain ⟨z,e⟩ := equalize antipode h (fun z => Circle.ext (neg_neg (z:ℂ)))
      (Complex.continuous_im.comp hc)
    have eq := hin (show γ (antipode z) = γ z from
      Complex.ext ((same _).trans (same _).symm) e)
    exact z.coe_ne_zero ((neg_eq_self ℝ ℂ).mp
      (congrArg (fun y : Circle => (y:ℂ)) eq))
  obtain ⟨w,hw⟩ := high
  have ne : w / u ≠ 1 := by
    intro h
    exact hw.ne (congrArg (fun z => (γ z).re) (div_eq_one.mp h).symm)
  obtain ⟨t,ht,e⟩ := positive_arg ne
  refine ⟨Complex.arg (u:ℂ),?_,t,ht,?_⟩
  · rw [Circle.exp_arg]
    exact fun _ => low _
  · rw [Circle.exp_add,Circle.exp_arg,e,mul_div_cancel]
    exact hw

/-- Actual directed chords admit a single lift whose real swap
increment is a signed half-turn everywhere. -/
theorem directed_degree (hc : Continuous γ) (hin : Function.Injective γ) :
    ∃ (T : ℝ × ℝ → ℝ) (m : ℝ), (m = 1 ∨ m = -1) ∧ ContinuousOn T strip ∧
      (∀ p ∈ strip, Circle.exp (T p) = bearing (chord (γ ∘ Circle.exp) p)) ∧
      ∀ p ∈ strip, T (turn p) = T p + m*π := by
  obtain ⟨a,low,t,ht,high⟩ := support hc hin
  let G := fun s => γ (Circle.exp (a+s))
  have cg : Continuous G := hc.comp (Circle.exp.continuous.comp (continuous_const.add continuous_id))
  have pg : Function.Periodic G (2*π) := by
    intro s
    unfold G
    rw [← add_assoc,Circle.exp_add_two_pi]
  have sep (p) (hp : p ∈ strip) : chord G p ≠ 0 := by
    intro h
    have eq := hin (sub_eq_zero.mp h)
    exact apart (show a+p.1 < a+p.2 by linarith [hp.1])
      (by linarith [hp.2]) eq
  obtain ⟨T,cT,eT⟩ := strip_lift cg sep
  obtain ⟨m,hm,swap⟩ := half_turn cg pg sep
    (by intro x; simp only [G,add_zero]; exact low _)
    ⟨t,ht,by simpa [G] using high⟩ cT eT
  let shift := fun p : ℝ × ℝ => (p.1-a,p.2-a)
  have s (p) (hp : p ∈ strip) : shift p ∈ strip := by
    simp only [shift,strip,mem_setOf_eq]
    constructor <;> linarith [hp.1,hp.2]
  have cs : Continuous shift :=
    (continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const)
  refine ⟨T ∘ shift,m,hm,cT.comp cs.continuousOn s,?_,?_⟩
  · intro p hp
    rw [Function.comp_apply,eT _ (s p hp)]
    simp [chord,shift,G]
  · intro p hp
    have e : shift (turn p) = turn (shift p) := Prod.ext rfl (by dsimp [shift,turn]; ring)
    simp only [Function.comp_apply,e,swap _ (s p hp)]

def start (p : Band) := endpoint (flip p)
def gap (p : Band) := (2*π)*p.1.val
def genuine := {p : Band | 0 < gap p ∧ gap p < 2*π}

theorem start_cont : Continuous start := continuous_endpoint.comp continuous_flip
theorem gap_cont : Continuous gap :=
  continuous_const.mul (continuous_subtype_val.comp continuous_fst)

theorem gap_flip (p : Band) : gap (flip p) = 2*π - gap p := by
  simp only [gap,Exchange.flip,unitInterval.coe_symm_eq]
  ring

theorem start_flip (p : Band) : start (flip p) = endpoint p := by simp [start,flip_flip]

theorem start_gap (p : Band) : start p * Circle.exp (gap p) = endpoint p := by
  have a : antipode p.2 = p.2 * Circle.exp π := by
    apply Circle.ext
    rw [Circle.coe_mul,Circle.coe_exp,Complex.exp_pi_mul_I,mul_neg_one]
    rfl
  simp only [start,endpoint,Exchange.flip,a,unitInterval.coe_symm_eq,gap,mul_assoc,← Circle.exp_add]
  rw [show π + π * (1-p.1.val) + 2*(π*p.1.val) = π*p.1.val + 2*π by ring,
    Circle.exp_add_two_pi]

theorem genuine_of_ne {p : Band} (ne : chordLength γ p ≠ 0) : p ∈ genuine := by
  have h : Circle.exp (gap p) ≠ 1 := by
    intro e
    have k := start_gap p
    rw [e,mul_one] at k
    exact ne (dist_eq_zero.mpr (congrArg γ k))
  have a := mul_nonneg two_pi_pos.le p.1.property.1
  have b := mul_le_of_le_one_right two_pi_pos.le p.1.property.2
  refine ⟨lt_of_le_of_ne a ?_,lt_of_le_of_ne b ?_⟩
  · exact fun e => h ((congrArg Circle.exp e.symm).trans Circle.exp_zero)
  · exact fun e => h ((congrArg Circle.exp e).trans Circle.exp_two_pi)

theorem flip_genuine {p} (h : p ∈ genuine) : flip p ∈ genuine := by
  simp only [genuine,mem_setOf_eq,gap_flip]
  constructor <;> linarith [h.1,h.2]

private theorem descend {T : ℝ × ℝ → ℝ} {m : ℝ} (ht : ContinuousOn T strip)
    (swap : ∀ p ∈ strip, T (turn p) = T p + m*π) :
    ∃ b : Band → ℝ, ContinuousOn b genuine ∧
      ∀ p ∈ genuine, ∀ s, Circle.exp s = start p → b p = T (s,s + gap p) - m*s := by
  let arg := fun p => Complex.arg (start p : ℂ)
  let b := fun p => T (arg p,arg p + gap p) - m * arg p
  have rep (p) (hp : p ∈ genuine) (s : ℝ) (e : Circle.exp s = start p) :
      b p = T (s,s+gap p) - m*s := by
    have per : Function.Periodic (fun x : ℝ => T (x,x+gap p) - m*x) (2*π) := by
      intro x
      have hx : (x,x+gap p) ∈ strip := ⟨by dsimp; linarith [hp.1],
        by dsimp; linarith [hp.2]⟩
      have f := swap _ hx
      have g := swap _ (turn_mem hx)
      dsimp only [turn] at f g
      dsimp only
      rw [show x + 2*π + gap p = x + gap p + 2*π by ring,g,f]
      ring
    obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp (e.trans (Circle.exp_arg (start p)).symm)
    rw [hn]
    exact (per.int_mul n (arg p)).symm
  refine ⟨b,?_,rep⟩
  intro p hp
  let a := fun q => Complex.arg ((start q / start p : Circle) : ℂ) + arg p
  have ha : ContinuousAt a p := by
    have slit : ((start p / start p : Circle) : ℂ) ∈ Complex.slitPlane := by
      rw [div_self',Circle.coe_one]
      exact Complex.one_mem_slitPlane
    exact (ContinuousAt.comp' (f := fun q => ((start q / start p : Circle) : ℂ))
      (Complex.continuousAt_arg slit)
      (continuous_subtype_val.comp (start_cont.div' continuous_const)).continuousAt).add
      continuousAt_const
  have ea (q) : Circle.exp (a q) = start q := by
    simp only [a,arg,Circle.exp_add,Circle.exp_arg,div_mul_cancel]
  have op : IsOpen strip := (isOpen_lt continuous_fst continuous_snd).inter
    (isOpen_lt continuous_snd (continuous_fst.add continuous_const))
  have mem : (a p,a p+gap p) ∈ strip := ⟨by dsimp; linarith [hp.1],
    by dsimp; linarith [hp.2]⟩
  have v : ContinuousAt (fun q => T (a q,a q+gap q) - m*a q) p :=
    (ContinuousAt.comp' (f := fun q => (a q,a q + gap q)) (x := p)
      (ht.continuousAt (op.mem_nhds mem)) (ha.prodMk_nhds (ha.add gap_cont.continuousAt))).sub (continuousAt_const.mul ha)
  exact v.continuousWithinAt.congr (fun q hq => rep q hq _ (ea q)) (rep p hp _ (ea p))

/-- The real correction to the chord angle relative to the starting angle,
with exact swap law on the full open cylinder. -/
theorem angle_correction (hc : Continuous γ) (hin : Function.Injective γ) :
    ∃ (m : ℝ) (b : Band → ℝ), (m = 1 ∨ m = -1) ∧ ContinuousOn b genuine ∧
      (∀ p ∈ genuine, ∀ s, Circle.exp s = start p →
        Circle.exp (m*s + b p) = bearing (vector γ p)) ∧
      ∀ p ∈ genuine, b (flip p) = b p + m*(π-gap p) := by
  obtain ⟨T,m,hm,ht,he,swap⟩ := directed_degree hc hin
  obtain ⟨b,hb,rep⟩ := descend ht swap
  have mem (p) (hp : p ∈ genuine) (s : ℝ) : (s,s+gap p) ∈ strip :=
    ⟨by dsimp; linarith [hp.1],by dsimp; linarith [hp.2]⟩
  refine ⟨m,b,hm,hb,?_,?_⟩
  · intro p hp s e
    rw [rep p hp s e,add_sub_cancel,he _ (mem p hp s)]
    simp only [chord,Function.comp_apply,Circle.exp_add,e,start_gap]
    rfl
  · intro p hp
    let s := Complex.arg (start p : ℂ)
    have e : Circle.exp s = start p := Circle.exp_arg _
    have f : Circle.exp (s+gap p) = start (flip p) := by
      rw [Circle.exp_add,e,start_gap,start_flip]
    have g := swap _ (mem p hp s)
    dsimp only [turn] at g
    rw [rep _ (flip_genuine hp) _ f,rep _ hp _ e,gap_flip,
      show s+gap p+(2*π-gap p) = s+2*π by ring,g]
    ring

end SquarePeg.ChordAngle
