import SquarePeg.GapContinuation
import SquarePeg.GapOpenCrossing

/-!
# Continuation through the entire open spacing interval

A fixed direction, or any continuous motion of directions as a
function of spacing, can be followed by one connected set of
actual ordered parallelograms under square exclusion. The proof
selects no continuous branch of roots. Each internal closed band
has a uniform positive separation for all six pairs of vertices.
-/

noncomputable section
namespace SquarePeg.GlobalDirections
open Set Real ChartBundle PolygonChart InvariantFour BalancedContinuum
  GapSlice GapContinuation PreferredShape CrossingMask GapOpenCrossing Exchange
open scoped unitInterval

variable {γ : ℝ → ℂ} {w : ℝ → ℂ} {a b : ℝ}

def locus (D : ChartData γ) (w : ℝ → ℂ) : Set (ℝ × Four) :=
  {p | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ roots γ p.1 ∧
    preferred D p.2 = (‖preferred D p.2‖:ℂ) * w p.1}

private def gap (a b : ℝ) (t : I) : ℝ := a + (b-a)*t

private theorem continuous_gap (a b : ℝ) : Continuous (gap a b) := by
  unfold gap
  fun_prop

private theorem cover_gap (h : a < b) : range (gap a b) = Icc a b := by
  ext r
  constructor
  · rintro ⟨t,rfl⟩
    unfold gap
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.le) t.property.1),
      by linarith [mul_le_of_le_one_right (sub_nonneg.mpr h.le) t.property.2]⟩
  · intro hr
    obtain ⟨t,_,e⟩ := isPreconnected_univ.intermediate_value
      (mem_univ (0:I)) (mem_univ (1:I)) (continuous_gap a b).continuousOn
      (show r ∈ Icc (gap a b 0) (gap a b 1) by simpa [gap] using hr)
    exact ⟨t,e⟩

private theorem gap_interior (ha : 0 < a) (h : a < b) (hb : b < 1) (t : I) :
    gap a b t ∈ Ioo (0:ℝ) 1 := by
  have ht := (cover_gap h) ▸ mem_range_self (f := gap a b) t
  exact ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩

private def push (a b : ℝ) (p : I × Four) := (gap a b p.1,p.2)

private theorem continuous_push (a b : ℝ) : Continuous (push a b) :=
  ((continuous_gap a b).comp continuous_fst).prodMk continuous_snd

private theorem strip_eq (D : ChartData γ) (w : ℝ → ℂ)
    (ha : 0 < a) (h : a < b) (hb : b < 1) :
    strip (locus D w) a b =
      push a b '' pathRoots γ (gap a b) (preferred D) (w ∘ gap a b) := by
  ext p
  constructor
  · rintro ⟨⟨_,hq,he⟩,hs⟩
    obtain ⟨t,ht⟩ := (cover_gap h).symm ▸ hs
    exact ⟨(t,p.2),⟨by change p.2 ∈ roots γ (gap a b t); rwa [ht],
      by simpa only [Function.comp_apply,ht] using he⟩,Prod.ext ht rfl⟩
  · rintro ⟨⟨t,q⟩,⟨hq,he⟩,rfl⟩
    exact ⟨⟨gap_interior ha h hb t,hq,he⟩,
      (show gap a b t ∈ Icc a b by rw [← cover_gap h]; exact mem_range_self t)⟩

theorem compact_strip (D : ChartData γ) (cw : ContinuousOn w (Ioo (0:ℝ) 1))
    (ha : 0 < a) (h : a < b) (hb : b < 1) :
    IsCompact (strip (locus D w) a b) := by
  rw [strip_eq D w ha h hb]
  apply IsCompact.image _ (continuous_push a b)
  have cp := compact_trace D (continuous_gap a b)
  have cg : ContinuousOn (fun z : I × Four => preferred D z.2)
      {z : I × Four | z.2 ∈ roots γ (gap a b z.1)} :=
    (continuous_preferred D).comp continuous_snd.continuousOn
      (fun z hz => ordered_root D (gap_interior ha h hb z.1) hz)
  have cz : Continuous (w ∘ gap a b) :=
    cw.comp_continuous (continuous_gap a b) (gap_interior ha h hb)
  have cc := cp.isClosed.isClosed_eq cg
    ((Complex.continuous_ofReal.comp_continuousOn cg.norm).mul
      (cz.comp continuous_fst).continuousOn)
  exact cp.of_isClosed_subset cc (fun _ hp => hp.1)

theorem crosses_strip (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (cw : ContinuousOn w (Ioo (0:ℝ) 1)) (uw : ∀ r ∈ Ioo (0:ℝ) 1, ‖w r‖ = 1)
    (ha : 0 < a) (h : a < b) (hb : b < 1) :
    ∃ S ⊆ strip (locus D w) a b, IsCompact S ∧ IsConnected S ∧
      ∀ r ∈ Icc a b, ∃ x, (r,x) ∈ S := by
  have cz : Continuous (w ∘ gap a b) :=
    cw.comp_continuous (continuous_gap a b) (gap_interior ha h hb)
  obtain ⟨S,hS,cs,ks,full⟩ := preferred_crossing D hn (continuous_gap a b)
    (gap_interior ha h hb) cz (fun t => uw _ (gap_interior ha h hb t))
  rw [strip_eq D w ha h hb]
  refine ⟨push a b '' S,image_mono hS,cs.image (continuous_push a b),
    ks.image _ (continuous_push a b).continuousOn,?_⟩
  intro r hr
  rw [← cover_gap h] at hr
  obtain ⟨t,rfl⟩ := hr
  obtain ⟨q,hq⟩ := full t
  exact ⟨q,(t,q),hq,rfl⟩

/-- This continuum may accumulate on collapsed configurations at the
two absent end levels. Every point of the set itself is genuine. -/
theorem all_spacings (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (cw : ContinuousOn w (Ioo (0:ℝ) 1)) (uw : ∀ r ∈ Ioo (0:ℝ) 1, ‖w r‖ = 1) :
    ∃ S ⊆ locus D w, IsConnected S ∧ ∀ r ∈ Ioo (0:ℝ) 1, ∃ x, (r,x) ∈ S :=
  global_crossing (fun _ _ => compact_strip D cw) (fun _ _ => crosses_strip D hn cw uw)

/-- Both strict imbalances occur on connected families that each
span all admissible spacings, considered one sign at a time. -/
theorem rhombus_family (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    ∃ S : Set (ℝ × Four), IsConnected S ∧
      (∀ p ∈ S, p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ roots γ p.1 ∧
        StrictRhombus sg p.2 ∧ (preferred D p.2).im = 0) ∧
      ∀ r ∈ Ioo (0:ℝ) 1, ∃ x, (r,x) ∈ S := by
  have hz : ‖(sg:ℂ)‖ = 1 := by rcases hsg with rfl|rfl <;> simp
  obtain ⟨S,hS,ks,cover⟩ := all_spacings D hn (w := fun _ => (sg:ℂ)) continuousOn_const
    (fun _ _ => hz)
  refine ⟨S,ks,?_,cover⟩
  intro p hp
  obtain ⟨hb,hq,e⟩ := hS hp
  have h := ordered_root D hb hq
  have pos := norm_pos_iff.mpr (preferred_ne D hn h hq.1)
  have er : imbalance p.2 = ‖preferred D p.2‖ * sg := by
    simpa only [preferred_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero] using congrArg Complex.re e
  have ei : (preferred D p.2).im = 0 := by simpa using congrArg Complex.im e
  refine ⟨hb,hq,⟨?_,positive_quarter D h ei⟩,ei⟩
  rw [er]
  rcases hsg with rfl|rfl <;> simpa using pos

end SquarePeg.GlobalDirections
end
