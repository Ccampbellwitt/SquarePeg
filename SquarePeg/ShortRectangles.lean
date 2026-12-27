import SquarePeg.PhysicalLevel

/-!
# Long-side rectangles on arbitrarily short parameter arcs

Choose the physical diagonal tests, with no angular lift. The downward
direction forces equal diagonals and a strictly negative scalar product.
The latter selects the longer pair of opposite sides. Taking the sum
of their parameter gaps small then collapses the whole rectangle.
-/

noncomputable section
namespace SquarePeg.ShortRectangles
open Set Real ChartBundle PolygonChart InvariantFour BalancedContinuum
  GapSlice GapContinuation PhysicalLevel BalancedCoverage Exchange
open scoped unitInterval

variable {γ : ℝ → ℂ} {β : ℝ} {q : Four}

def Long (q : Four) : Prop := imbalance q = 0 ∧ dot q < 0

private theorem shape_ne (hn : ¬ HasCenteredSquare (range γ))
    (hg : Genuine (range γ) q) : shape q ≠ 0 := by
  intro e
  have er : imbalance q = 0 := congrArg Complex.re e
  have ei : 2 * dot q = 0 := congrArg Complex.im e
  exact hn (square_of_joint_zero hg (by linarith) er)

/-- Under square exclusion, any prescribed gap sum supports an
ordered rectangle whose corresponding sides are strictly longer. -/
theorem long_rectangle (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (hb : β ∈ Ioo (0:ℝ) 1) : ∃ q ∈ roots γ β, Long q := by
  obtain ⟨l,hl,h⟩ := compact_spacing (b := fun _ => β) continuous_const (fun _ => hb)
  have cn := continuous_shape
  have nz : ∀ q ∈ band γ l, shape q ≠ 0 := by
    rintro q ⟨s,hs,hq⟩
    exact shape_ne hn (genuine_root D (interior_of_band hl hs) hq).1
  obtain ⟨S,hS,_,_,cover⟩ := continue_on_band D (b := fun _ => β) continuous_const hl h
    cn.continuousOn (fun q _ => shape_rot q) nz
    (w := fun _ => -Complex.I) continuous_const (by simp)
  obtain ⟨q,hq⟩ := cover 0
  obtain ⟨hr,e⟩ := hS hq
  change shape q = (‖shape q‖ : ℂ) * -Complex.I at e
  have pos := norm_pos_iff.mpr (nz q ⟨β,h 0,hr⟩)
  have re : imbalance q = 0 := by
    change (shape q).re = 0
    rw [e]
    simp
  have im : 2 * dot q = -‖shape q‖ := by
    change (shape q).im = _
    rw [e]
    simp
  exact ⟨q,hr,re,by linarith⟩

theorem long_geometry {A B D C : ℂ}
    (hm : B + C = A + D) (h : Long ((A,B),(D,C))) :
    ‖D-B‖ < ‖B-A‖ ∧
      (B-A).re * (D-B).re + (B-A).im * (D-B).im = 0 := by
  have e : C-B = D-B - (B-A) := by linear_combination hm
  have f : D-A = (D-B) + (B-A) := by abel
  obtain ⟨hi,hd⟩ := h
  simp only [imbalance,dot,firstDiag,secondDiag,e,f] at hi hd
  have ed : ((D-B)+(B-A)).re * ((D-B)-(B-A)).re +
      ((D-B)+(B-A)).im * ((D-B)-(B-A)).im = ‖D-B‖^2 - ‖B-A‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im]
    ring
  rw [ed] at hd
  constructor
  · exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_neg.mp hd)
  · simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im] at hi ⊢
    linear_combination hi / 4

/-- On any closed subinterval of (0,1), all directed chords have
a common positive length lower bound. -/
theorem gap_floor (D : ChartData γ) {η : ℝ} (he : 0 < η) (he' : η ≤ 1/2) :
    ∃ r > (0:ℝ), ∀ u v : ℝ, v-u ∈ Icc η (1-η) → r ≤ ‖γ v - γ u‖ := by
  let K := Icc (0:ℝ) 1 ×ˢ Icc η (1-η)
  let f := fun p : ℝ × ℝ => ‖γ (p.1+p.2) - γ p.1‖
  have ne : K.Nonempty := ⟨(0,η),⟨le_rfl,zero_le_one⟩,le_rfl,by linarith⟩
  have ck : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have cf : Continuous f := by have hc := D.cont; unfold f; fun_prop
  obtain ⟨⟨x,y⟩,⟨_,hy⟩,hm⟩ := ck.exists_isMinOn ne cf.continuousOn
  refine ⟨f (x,y),norm_pos_iff.mpr (sub_ne_zero.mpr
    (D.inj x (x+y) (by linarith [hy.1]) (by linarith [hy.2])).symm),?_⟩
  intro u v h
  have h₁ := hm (show (Int.fract u,v-u) ∈ K from
    ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,h⟩)
  change _ ≤ ‖γ (Int.fract u+(v-u)) - γ (Int.fract u)‖ at h₁
  rw [show Int.fract u+(v-u) = v - ⌊u⌋ by unfold Int.fract; ring,
    D.calibrated.int_period,Int.fract,D.calibrated.int_period] at h₁
  exact h₁

/-- Both parallel sides of the longer pair are traversed as
successive short forward chords, with one gap between them. -/
def OnArc (γ : ℝ → ℂ) (a b d c : ℝ) : Prop :=
  a < b ∧ b < d ∧ d < c ∧ c < a+1 ∧
    γ b + γ c = γ a + γ d ∧ Long ((γ a,γ b),(γ d,γ c))

theorem swap_arc (D : ChartData γ) {a b d c : ℝ} (h : OnArc γ a b d c) :
    OnArc γ d c (a+1) (b+1) := by
  obtain ⟨u,v,w,e,hm,hl⟩ := h
  refine ⟨w,e,by linarith,by linarith,?_,?_⟩
  · rw [D.periodic,D.periodic,add_comm,hm,add_comm]
  · rw [D.periodic,D.periodic]
    change Long (rot (rot ((γ a,γ b),(γ d,γ c))))
    simpa only [Long,imbalance_rot,dot_rot,neg_neg] using hl

theorem arc_of_root (D : ChartData γ) (hb : β ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ roots γ β) (hg : Long q) :
    ∃ a b d c, OnArc γ a b d c ∧ (b-a)+(c-d) = β ∧ side q = ‖γ b - γ a‖ := by
  obtain ⟨a,b,d,c,u,v,w,z,rfl,eq⟩ := coordinates D hb hq
  have hz : γ b + γ c = γ a + γ d := by
    have ht := hq.1
    simp only [defect] at ht
    linear_combination ht
  exact ⟨a,b,d,c,⟨u,v,w,z,hz,hg⟩,eq,rfl⟩

theorem short (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    {η : ℝ} (hη : 0 < η) :
    ∃ a b d c, OnArc γ a b d c ∧ c - a < η := by
  let e := min (η/2) (1/4)
  have he : 0 < e := lt_min (half_pos hη) (by norm_num)
  have he' : e ≤ 1/2 := (min_le_right _ _).trans (by norm_num)
  have hem : e ≤ η/2 := min_le_left _ _
  obtain ⟨r,hr,far⟩ := gap_floor D he he'
  obtain ⟨m,hm,sm⟩ := side_small D hr
  obtain ⟨β,hl,hh⟩ := exists_between (lt_min he hm)
  have hb : β ∈ Ioo (0:ℝ) 1 := ⟨hl,by linarith [(lt_min_iff.mp hh).1]⟩
  obtain ⟨q,hq,hg⟩ := long_rectangle D hn hb
  obtain ⟨a,b,d,c,ha,eq,es⟩ := arc_of_root D hb hq hg
  have ns := sm β ⟨hl,(lt_min_iff.mp hh).2⟩ q hq
  rw [es] at ns
  have ne : ‖γ d - γ b‖ < r :=
    (long_geometry ha.2.2.2.2.1 ha.2.2.2.2.2).1.trans ns
  rcases lt_or_ge (d-b) e with h|h
  · exact ⟨a,b,d,c,ha,by linarith [(lt_min_iff.mp hh).1]⟩
  have hd : 1-e < d-b := lt_of_not_ge (fun l => (not_le.mpr ne) (far b d ⟨h,l⟩))
  exact ⟨d,c,a+1,b+1,swap_arc D ha,by linarith⟩

end SquarePeg.ShortRectangles
end
