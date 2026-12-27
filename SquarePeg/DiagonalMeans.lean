import SquarePeg.JordanChart

/-!
# A parallelogram for every pair of diagonal means

Choose four increasing lifts a,b,d,c of the boundary parameters. Prescribe
(a+d)/2 = s and (b+c)/2 = s + β/2 with 0 < β < 1. The free variables are
the first and second gaps as fractions of β and 1-β. On the boundary of
the unit square the midpoint mismatch traces one entire chord loop in
reverse. Its nonzero change forces a zero in the open square.
-/

noncomputable section
namespace SquarePeg.DiagonalMeans
open Set Real Mirror AlignedIncidence ChartBundle PolygonChart JordanChart AnchoredChart
open scoped unitInterval ComplexConjugate

abbrev Box := I × I

def a (s β : ℝ) (p : Box) : ℝ := s - (β * p.1 + (1-β) * p.2) / 2
def b (s β : ℝ) (p : Box) : ℝ := s + (β * p.1 - (1-β) * p.2) / 2
def d (s β : ℝ) (p : Box) : ℝ := s + (β * p.1 + (1-β) * p.2) / 2
def c (s β : ℝ) (p : Box) : ℝ := s + β - (β * p.1 - (1-β) * p.2) / 2

/-- Twice the difference of the diagonal midpoints, in the order BC minus AD. -/
def mismatch (γ : ℝ → ℂ) (s β : ℝ) (p : Box) : ℂ :=
  γ (b s β p) + γ (c s β p) - γ (a s β p) - γ (d s β p)

def chord (γ : ℝ → ℂ) (β t : ℝ) : ℂ := γ (t+β) - γ t

def Inside (p : Box) : Prop :=
  p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1

variable {γ : ℝ → ℂ} {s β : ℝ} {p : Box}

theorem continuous_mismatch (hc : Continuous γ) (s β : ℝ) :
    Continuous (mismatch γ s β) := by
  unfold mismatch a b c d
  fun_prop

theorem gaps (s β : ℝ) (p : Box) :
    b s β p - a s β p = β * p.1 ∧ d s β p - b s β p = (1-β) * p.2 ∧
    c s β p - d s β p = β * (1-(p.1 : ℝ)) ∧
    a s β p + 1 - c s β p = (1-β) * (1-(p.2 : ℝ)) := by
  unfold a b c d
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem prescribed (s β : ℝ) (p : Box) :
    (a s β p + d s β p)/2 = s ∧ (b s β p + c s β p)/2 = s + β/2 := by
  unfold a b c d
  constructor <;> ring

theorem ordered (hβ : β ∈ Ioo (0:ℝ) 1) (h : Inside p) (s : ℝ) :
    a s β p < b s β p ∧ b s β p < d s β p ∧
    d s β p < c s β p ∧ c s β p < a s β p + 1 := by
  have hk := sub_pos.mpr hβ.2
  have pos (x : I) (hx : x ≠ 0) : (0:ℝ) < x :=
    lt_of_le_of_ne x.property.1 (fun e => hx (Subtype.ext e.symm))
  have neg (x : I) (hx : x ≠ 1) : (0:ℝ) < 1 - (x : ℝ) :=
    sub_pos.mpr (lt_of_le_of_ne x.property.2 (fun e => hx (Subtype.ext e)))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := gaps s β p
  exact ⟨sub_pos.mp (h₁.symm ▸ mul_pos hβ.1 (pos _ h.1)),
    sub_pos.mp (h₂.symm ▸ mul_pos hk (pos _ h.2.2.1)),
    sub_pos.mp (h₃.symm ▸ mul_pos hβ.1 (neg _ h.2.1)),
    sub_pos.mp (h₄.symm ▸ mul_pos hk (neg _ h.2.2.2))⟩

/-! Along the four edges the mismatch is always the same β-chord.
Only its initial parameter changes. -/

theorem bottom (γ : ℝ → ℂ) (s β : ℝ) (t : I) :
    mismatch γ s β (t,0) = chord γ β (s - β*t/2) := by
  simp only [mismatch,a,b,c,d,chord,show ((0 : I) : ℝ) = 0 from rfl,mul_zero,add_zero,sub_zero]
  rw [show s + β - β*(t : ℝ)/2 = s - β*t/2 + β by ring]
  abel

theorem right (γ : ℝ → ℂ) (s β : ℝ) (t : I) :
    mismatch γ s β (1,t) = chord γ β (s - (β + (1-β)*t)/2) := by
  simp only [mismatch,a,b,c,d,chord,show ((1 : I) : ℝ) = 1 from rfl,mul_one]
  rw [show s + (β - (1-β)*(t : ℝ))/2 = s - (β + (1-β)*t)/2 + β by ring,
    show s + β - (β - (1-β)*(t : ℝ))/2 = s + (β + (1-β)*t)/2 by ring]
  abel

theorem left (γ : ℝ → ℂ) (s β : ℝ) (t : I) :
    mismatch γ s β (0,t) = chord γ β (s + (1-β)*t/2) := by
  simp only [mismatch,a,b,c,d,chord,show ((0 : I) : ℝ) = 0 from rfl,mul_zero,zero_add,zero_sub]
  rw [show s + (-((1-β)*(t : ℝ)))/2 = s - (1-β)*t/2 by ring,
    show s + β - (-((1-β)*(t : ℝ)))/2 = s + (1-β)*t/2 + β by ring]
  abel

theorem top (hp : Function.Periodic γ 1) (s β : ℝ) (t : I) :
    mismatch γ s β (t,1) = chord γ β (s + (β*t + (1-β))/2) := by
  simp only [mismatch,a,b,c,d,chord,show ((1 : I) : ℝ) = 1 from rfl,mul_one]
  rw [show s + β - (β*(t : ℝ) - (1-β))/2 = s - (β*t + (1-β))/2 + 1 by ring,
    show s + (β*(t : ℝ) + (1-β))/2 + β = s + (β*t - (1-β))/2 + 1 by ring,
    hp,hp]
  abel

theorem chord_ne (D : ChartData γ) (hβ : β ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    chord γ β t ≠ 0 :=
  sub_ne_zero.mpr (D.inj t (t+β) (by linarith [hβ.1]) (by linarith [hβ.2])).symm

theorem zero_inside (D : ChartData γ) (hβ : β ∈ Ioo (0:ℝ) 1)
    (hz : mismatch γ s β p = 0) : Inside p := by
  obtain ⟨x,y⟩ := p
  change x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    rw [left] at hz
    exact chord_ne D hβ _ hz
  · rintro rfl
    rw [right] at hz
    exact chord_ne D hβ _ hz
  · rintro rfl
    rw [bottom] at hz
    exact chord_ne D hβ _ hz
  · rintro rfl
    rw [top D.periodic] at hz
    exact chord_ne D hβ _ hz

def angle (D : ChartData γ) (β t : ℝ) : ℝ :=
  2 * π * (D.χ (γ t) (γ (t+β)) + t)

theorem angle_period (D : ChartData γ) (β t : ℝ) :
    angle D β (t+1) = angle D β t + 2 * π := by
  rw [angle,angle,show t+1+β = t+β+1 by ring,D.periodic,D.periodic]
  ring

theorem chord_reads (D : ChartData γ) (hβ : β ∈ Ioo (0:ℝ) 1)
    {f : I → ℝ} (hf : Continuous f) :
    Reads (fun t => chord γ β (f t)) (fun t => angle D β (f t)) := by
  have ne (t : I) : γ (f t) ≠ γ (f t+β) :=
    D.inj _ _ (by linarith [hβ.1]) (by linarith [hβ.2])
  have H : Continuous (fun t => D.χ (γ (f t)) (γ (f t+β))) :=
    D.χcont.comp_continuous
      ((D.cont.comp hf).prodMk (D.cont.comp (hf.add continuous_const)))
      (fun t => ⟨D.ext_range (mem_range_self _),mem_range_self _,ne t⟩)
  refine ⟨continuous_const.mul (H.add hf),fun t => ?_⟩
  change Circle.exp (angle D β (f t)) = bearing (γ (f t + β) - γ (f t))
  rw [angle,mul_add,Circle.exp_add,
    D.χlift _ (D.ext_range (mem_range_self _)) _ (ne t),D.param,div_mul_cancel]

/-- The sign convention is right minus left minus top plus bottom. -/
def circulation (f : Box → ℂ) : ℝ :=
  change (fun t => f (1,t)) - change (fun t => f (0,t)) -
    (change (fun t => f (t,1)) - change (fun t => f (t,0)))

theorem boundary_turn (D : ChartData γ) (s : ℝ) (hβ : β ∈ Ioo (0:ℝ) 1) :
    circulation (mismatch γ s β) = -(2 * π) := by
  have hr := chord_reads D hβ
    (f := fun t => s - (β + (1-β)*t)/2) (by fun_prop)
  have hl := chord_reads D hβ
    (f := fun t => s + (1-β)*t/2) (by fun_prop)
  have ht := chord_reads D hβ
    (f := fun t => s + (β*t + (1-β))/2) (by fun_prop)
  have hb := chord_reads D hβ
    (f := fun t => s - β*t/2) (by fun_prop)
  simp only [circulation,right,left,top D.periodic,bottom]
  rw [hr.eval,hl.eval,ht.eval,hb.eval]
  simp only [show ((0 : I) : ℝ) = 0 from rfl,show ((1 : I) : ℝ) = 1 from rfl,
    mul_zero,mul_one,zero_add,add_zero,sub_zero,zero_div]
  rw [show s + (β + (1-β))/2 = (s - (β + (1-β))/2) + 1 by ring,
    angle_period]
  ring

theorem exists_zero_of_chart (D : ChartData γ) (s : ℝ) (hβ : β ∈ Ioo (0:ℝ) 1) :
    ∃ p : Box, Inside p ∧ mismatch γ s β p = 0 := by
  by_contra h
  have nz (p : Box) : mismatch γ s β p ≠ 0 :=
    fun e => h ⟨p,zero_inside D hβ e,e⟩
  have eq := Mirror.rectangle (continuous_mismatch D.cont s β) nz
  have ht := boundary_turn D s hβ
  unfold circulation at ht
  linarith only [eq,ht,Real.pi_pos]

variable (hc : Continuous γ) (hp : Function.Periodic γ 1)
  (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)

include hc hp hi in
theorem exists_zero (s : ℝ) (hβ : β ∈ Ioo (0:ℝ) 1) :
    ∃ p : Box, Inside p ∧ mismatch γ s β p = 0 := by
  obtain ⟨O,hO,hw,_⟩ := WindingClassification.exists_orientation hc hp hi
  rcases hw with h | h
  · obtain ⟨D⟩ := (chartData_iff_exists_winding_one hc hp hi).mpr ⟨O,hO,h⟩
    exact exists_zero_of_chart D s hβ
  · let g := fun t => conj (γ t)
    have cg : Continuous g := Complex.continuous_conj.comp hc
    have pg : Function.Periodic g 1 := fun t => congrArg conj (hp t)
    have ig : ∀ u v : ℝ, u < v → v < u + 1 → g u ≠ g v :=
      fun u v huv hvu e => hi u v huv hvu (by simpa [g] using congrArg conj e)
    have ho : conj O ∉ range g := by
      rintro ⟨t,ht⟩
      exact hO ⟨t,by simpa [g] using congrArg conj ht⟩
    have wo : winding g (conj O) = 1 := by
      rw [show winding g (conj O) = _ from WindingClassification.winding_conj hc hO,h,neg_neg]
    obtain ⟨D⟩ := (chartData_iff_exists_winding_one cg pg ig).mpr ⟨_,ho,wo⟩
    obtain ⟨p,hp,hp'⟩ := exists_zero_of_chart D s hβ
    exact ⟨p,hp,by simpa [mismatch,g] using congrArg conj hp'⟩

include hc hp hi in
/-- Unrestricted prescribed diagonal means, in the given parametrization
and orientation. Four distinct collinear points are allowed. -/
theorem parallelogram (s : ℝ) (hβ : β ∈ Ioo (0:ℝ) 1) :
    ∃ t₀ t₁ t₂ t₃ : ℝ, t₀ < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₀ + 1 ∧
      (t₀ + t₂)/2 = s ∧ (t₁ + t₃)/2 = s + β/2 ∧
      γ t₀ + γ t₂ = γ t₁ + γ t₃ := by
  obtain ⟨p,h,hz⟩ := exists_zero hc hp hi s hβ
  obtain ⟨u,v,w,z⟩ := ordered hβ h s
  obtain ⟨e,f⟩ := prescribed s β p
  refine ⟨_,_,_,_,u,v,w,z,e,f,?_⟩
  unfold mismatch at hz
  linear_combination -hz

end SquarePeg.DiagonalMeans
end
