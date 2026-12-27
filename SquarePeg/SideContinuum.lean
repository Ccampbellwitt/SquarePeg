import SquarePeg.PhysicalLevel

/-!
# At prescribed side length, both strict rhombi and a rectangle

With no square, one compact connected set of ordered inscribed
parallelograms realizes every direction of the lifted shape at the
same side length r. In particular one can move in a connected set
from one strict diagonal imbalance to the other, through a rectangle.
There is no claim that the whole set consists of rhombi.
-/

noncomputable section
namespace SquarePeg.SideContinuum
open Set Real ChartBundle PolygonChart InvariantFour BalancedContinuum
  GapSlice GapContinuation PreferredShape PhysicalLevel Exchange
open scoped unitInterval

variable {γ : ℝ → ℂ} {q : Four}

def sweep (t : I) : ℂ := Circle.exp (2 * π * t - π)

theorem sweep_cont : Continuous sweep :=
  continuous_subtype_val.comp (Circle.exp.continuous.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const))

theorem sweep_norm (t : I) : ‖sweep t‖ = 1 := Circle.norm_coe _

theorem sweep_surj {z : ℂ} (hz : ‖z‖ = 1) : ∃ t, sweep t = z := by
  have h : 0 < 2*π := by positivity
  let x := (Complex.arg z + π) / (2*π)
  have hx : x ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg z]) h.le,
      (div_le_one h).mpr ?_⟩
    linarith [Complex.arg_le_pi z]
  refine ⟨⟨x,hx⟩,?_⟩
  change (Circle.exp (2*π*x-π) : ℂ) = z
  rw [show 2*π*x-π = Complex.arg z by
    unfold x; rw [mul_div_cancel₀ _ h.ne']; ring]
  simpa [hz,Circle.coe_exp] using Complex.norm_mul_exp_arg_mul_I z

def Covers (D : ChartData γ) (r : ℝ) (S : Set Four) : Prop :=
  IsCompact S ∧ IsConnected S ∧
    (∀ q ∈ S, (∃ β ∈ Ioo (0:ℝ) 1, q ∈ roots γ β) ∧ side q = r) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∃ q ∈ S, preferred D q = (‖preferred D q‖:ℂ) * z

theorem covers (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ, ∃ S, Covers D r S := by
  obtain ⟨δ,hd,h⟩ := constant_side D hn
  refine ⟨δ,hd,?_⟩
  intro r hr
  obtain ⟨b,_,hb,hz⟩ := h r hr
  obtain ⟨S,hS,cs,ks,cover⟩ := hz (fun p => sweep p.1)
    (sweep_cont.comp continuous_fst) (fun _ => sweep_norm _)
  have c : Continuous (fun p : I × Family => p.2.2) := continuous_snd.comp continuous_snd
  refine ⟨_,cs.image c,ks.image _ c.continuousOn,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨⟨hx,_⟩,he⟩ := hS hp
    exact ⟨⟨_,hb p.2.1,hx⟩,he⟩
  · intro z hnorm
    obtain ⟨t,rfl⟩ := sweep_surj hnorm
    obtain ⟨p,hp⟩ := cover t
    exact ⟨p.2,⟨(t,p),hp,rfl⟩,(hS hp).1.2⟩


/-- Two strict rhombi of opposite imbalance and a rectangle are in
the same connected set. The direction of the path in the circle of
shape values need not be a parametrization of the set of roots. -/
theorem witnesses {D : ChartData γ} {r : ℝ} {S : Set Four} (h : Covers D r S)
    (hn : ¬ HasCenteredSquare (range γ)) :
    (∀ sg : ℝ, sg = 1 ∨ sg = -1 → ∃ q ∈ S, StrictRhombus sg q) ∧
    (∃ q ∈ S, imbalance q = 0 ∧ 0 < (preferred D q).im) := by
  have pos (q : Four) (hq : q ∈ S) : 0 < ‖preferred D q‖ := by
    obtain ⟨⟨_,hb,hx⟩,_⟩ := h.2.2.1 q hq
    exact norm_pos_iff.mpr (preferred_ne D hn (ordered_root D hb hx) hx.1)
  constructor
  · intro sg hs
    obtain ⟨q,hq,e⟩ := h.2.2.2 (sg:ℂ) (by rcases hs with rfl|rfl <;> simp)
    obtain ⟨⟨_,hb,hx⟩,_⟩ := h.2.2.1 q hq
    have er : imbalance q = ‖preferred D q‖ * sg := by
      simpa [preferred_re] using congrArg Complex.re e
    have ei : (preferred D q).im = 0 := by simpa using congrArg Complex.im e
    refine ⟨q,hq,?_,positive_quarter D (ordered_root D hb hx) ei⟩
    rw [er]
    rcases hs with rfl|rfl <;> simpa using pos q hq
  · obtain ⟨q,hq,e⟩ := h.2.2.2 Complex.I Complex.norm_I
    refine ⟨q,hq,?_,?_⟩
    · simpa [preferred_re] using congrArg Complex.re e
    · rw [e]
      simpa using pos q hq

/-- The hypotheses refer only to the original embedding. -/
theorem square_or_covers {Γ : Circle → ℂ} (hc : Continuous Γ) (hi : Function.Injective Γ) :
    HasCenteredSquare (range Γ) ∨
    ∃ g : ℝ → ℂ, range g = range Γ ∧ ∃ D : ChartData g,
      ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ, ∃ S, Covers D r S := by
  by_cases hs : HasCenteredSquare (range Γ)
  · exact Or.inl hs
  obtain ⟨g,hg,⟨D⟩⟩ := JordanChart.chart_on_range hc hi
  exact Or.inr ⟨g,hg,D,covers D (by rwa [hg])⟩

end SquarePeg.SideContinuum
end
