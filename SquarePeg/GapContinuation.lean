import SquarePeg.GapCycle
import SquarePeg.CrossingMask

/-!
# Continuing a chosen direction through arbitrary spacings

A continuous mask on the root locus would deform the test to a
constant, preserving its index. This forces a connected family on
which the test points in the prescribed moving direction. In
particular the two strict diagonal imbalances can be treated
separately on any compact gap interval.
-/

noncomputable section
namespace SquarePeg.GapContinuation
open Set Real ChartBundle PolygonChart InvariantFour BalancedContinuum
  GapSlice GapCycle PreferredShape CrossingMask TurnIndex Exchange
open scoped unitInterval

variable {γ : ℝ → ℂ} {b : I → ℝ} {g : Four → ℂ} {z : I → ℂ} {l β : ℝ}

def blend (t : ℝ) (v w : ℂ) := (1-(t:ℂ))*v - (t:ℂ)*w

theorem ray_of_zero {t : ℝ} {v w : ℂ} (ht : t ∈ Icc (0:ℝ) 1)
    (hw : ‖w‖ = 1) (h : blend t v w = 0) : v = (‖v‖:ℂ)*w := by
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have hl : t < 1 := lt_of_le_of_ne ht.2 (by
    rintro rfl
    simp [blend,hn] at h)
  have hp : 0 < 1-t := sub_pos.mpr hl
  have e : v = ((t/(1-t) : ℝ):ℂ) * w := by
    have hne : (1:ℂ) - t ≠ 0 := by exact_mod_cast hp.ne'
    rw [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,div_mul_eq_mul_div]
    exact (eq_div_iff hne).mpr (by rw [mul_comm]; exact sub_eq_zero.mp h)
  have hv : ‖v‖ = t/(1-t) := by
    rw [e,norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ht.1 hp.le)]
  rwa [hv]


/-- An ambient test with no zeros anywhere can be contracted while
the defect and the spacing are fixed. -/
theorem ambient_zero (D : ChartData γ) (hb : β ∈ Ioo (0:ℝ) 1)
    (cg : Continuous g) (ng : ∀ q, g q ≠ 0) (ch : charged (piece γ β g)) : False := by
  let f := fun p : I × Four => g ((1-(p.1:ℝ)) • p.2)
  have cf : Continuous f := by unfold f; fun_prop
  have h : charged (piece γ β (fun q => f (0,q))) := by simpa [f] using ch
  have e := move_test D (b := fun _ => β) continuous_const (fun _ => hb)
    cf (fun _ _ _ => ng _) h
  exact constant_impossible e (z := g 0) (fun q => by simp [f])

variable {w : I × Four → ℂ}

def fieldRoots (γ : ℝ → ℂ) (b : I → ℝ) (g : Four → ℂ) (w : I × Four → ℂ) :=
  {p : I × Four | p.2 ∈ roots γ (b p.1) ∧ g p.2 = (‖g p.2‖:ℂ) * w p}

theorem compact_field (D : ChartData γ) (cb : Continuous b) (cg : Continuous g)
    (cz : Continuous w) : IsCompact (fieldRoots γ b g w) :=
  (compact_trace D cb).inter_right
    (isClosed_eq (cg.comp continuous_snd) (by fun_prop))

theorem continue_field (D : ChartData γ) (cb : Continuous b)
    (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1) (cg : Continuous g)
    (ng : ∀ t, ∀ q ∈ roots γ (b t), g q ≠ 0)
    (ch : charged (piece γ (b 0) g)) (cz : Continuous w) (uz : ∀ t, ‖w t‖ = 1) :
    Crosses (fieldRoots γ b g w) := by
  by_contra hn
  obtain ⟨f,cf,h₀,h₁,sep,bound⟩ := mask (compact_field D cb cg cz) hn
  let h := fun p : I × Four => blend (f p) (g p.2) (w p)
  have c : Continuous h := by unfold h blend; fun_prop
  have hh (t) (q) (hq : q ∈ roots γ (b t)) : h (t,q) ≠ 0 := by
    intro e
    have hv := ray_of_zero (bound (t,q)) (uz (t,q))
      (show blend (f (t,q)) (g q) (w (t,q)) = 0 from e)
    have nz : w (t,q) ≠ 0 := norm_ne_zero_iff.mp (by rw [uz]; exact one_ne_zero)
    rcases sep (t,q) ⟨hq,hv⟩ with eq|eq <;> simp [h,blend,eq,ng t q hq,nz] at e
  have he : (fun q => h (0,q)) = g := by funext q; simp [h,blend,h₀]
  have init : charged (piece γ (b 0) (fun q => h (0,q))) := by rwa [he]
  apply ambient_zero D (hb 1) (c.comp (continuous_const.prodMk continuous_id))
    _ (move_test D cb hb c hh init)
  intro q
  have nz : w (1,q) ≠ 0 := norm_ne_zero_iff.mp (by rw [uz]; exact one_ne_zero)
  simp [h,blend,h₁,nz]

def pathRoots (γ : ℝ → ℂ) (b : I → ℝ) (g : Four → ℂ) (z : I → ℂ) :=
  {p : I × Four | p.2 ∈ roots γ (b p.1) ∧ g p.2 = (‖g p.2‖:ℂ) * z p.1}

theorem compact_spacing (cb : Continuous b) (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1) :
    ∃ l : ℝ, 0 < l ∧ ∀ t, b t ∈ Icc l (1-l) := by
  have c : Continuous (fun t => min (b t) (1-b t)) := cb.min (continuous_const.sub cb)
  obtain ⟨s,_,hs⟩ := isCompact_univ.exists_isMinOn univ_nonempty c.continuousOn
  refine ⟨_,lt_min (hb s).1 (sub_pos.mpr (hb s).2),?_⟩
  intro t
  have h : min (b s) (1-b s) ≤ min (b t) (1-b t) := hs (mem_univ t)
  exact ⟨(le_min_iff.mp h).1, by linarith [(le_min_iff.mp h).2]⟩

/-- A single compact connected family survives along the prescribed
path of both gap sums and directions of the test. -/
theorem continue_on_band (D : ChartData γ) (cb : Continuous b)
    (hl : 0 < l) (hb : ∀ t, b t ∈ Icc l (1-l))
    (cg : ContinuousOn g (band γ l)) (flip : ∀ q ∈ band γ l, g (rot q) = -g q)
    (ng : ∀ q ∈ band γ l, g q ≠ 0) (cz : Continuous w) (uz : ∀ t, ‖w t‖ = 1) :
    Crosses (fieldRoots γ b g w) := by
  obtain ⟨f,cf,nf,hf⟩ := GapSlice.extend (compact_band D l) (fun _ => band_rot D) cg flip
  have nz (q) (hq : q ∈ band γ l) : f q ≠ 0 := by rw [hf hq]; exact ng q hq
  have ch := charged_slice D cf nf hl (hb 0) nz
  obtain ⟨S,hS,cs,ks,e⟩ := continue_field D cb
    (fun t => interior_of_band hl (hb t)) cf (fun t q hq => nz q ⟨_,hb t,hq⟩) ch cz uz
  refine ⟨S,?_,cs,ks,e⟩
  intro p hp
  obtain ⟨hq,eq⟩ := hS hp
  rw [hf (show p.2 ∈ band γ l from ⟨_,hb p.1,hq⟩)] at eq
  exact ⟨hq,eq⟩

theorem preferred_field (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (cb : Continuous b) (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1)
    (cz : Continuous w) (uz : ∀ t, ‖w t‖ = 1) :
    Crosses (fieldRoots γ b (preferred D) w) := by
  obtain ⟨l,hl,hb'⟩ := compact_spacing cb hb
  have ho : band γ l ⊆ {q | Ordered γ q} := by
    rintro q ⟨β,hβ,hq⟩
    exact ordered_root D (interior_of_band hl hβ) hq
  refine continue_on_band D cb hl hb' ((continuous_preferred D).mono ho)
    (fun _ hq => preferred_rot D (ho hq)) ?_ cz uz
  intro q hq
  apply preferred_ne D hn (ho hq)
  obtain ⟨_,_,h⟩ := hq
  exact h.1

theorem preferred_crossing (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (cb : Continuous b) (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1)
    (cz : Continuous z) (uz : ∀ t, ‖z t‖ = 1) :
    Crosses (pathRoots γ b (preferred D) z) := by
  exact preferred_field D hn cb hb (w := z ∘ Prod.fst)
    (cz.comp continuous_fst) (fun p => uz p.1)

theorem preferred_direction (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (hb : β ∈ Ioo (0:ℝ) 1) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ q ∈ roots γ β, ∃ r : ℝ, 0 < r ∧ preferred D q = (r:ℂ) * w := by
  obtain ⟨S,hS,_,_,cover⟩ := preferred_crossing D hn
    (b := fun _ => β) continuous_const (fun _ => hb)
    (z := fun _ => w) continuous_const (fun _ => hw)
  obtain ⟨q,hq⟩ := cover 0
  obtain ⟨h,e⟩ := hS hq
  exact ⟨q,h,_,norm_pos_iff.mpr (preferred_ne D hn (ordered_root D hb h) h.1),e⟩

/-- The sign specifies which diagonal is longer. The direction of
the quarter turn is fixed, even when the length ratio varies. -/
def StrictRhombus (sg : ℝ) (q : Four) : Prop :=
  0 < sg * imbalance q ∧
    ∃ r : ℝ, 0 < r ∧ secondDiag q = (r:ℂ) * (Complex.I * firstDiag q)

theorem rhombi (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (cb : Continuous b) (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1)
    {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    Crosses {p : I × Four | p.2 ∈ roots γ (b p.1) ∧ StrictRhombus sg p.2} := by
  have hz : ‖(sg:ℂ)‖ = 1 := by rcases hsg with rfl|rfl <;> simp
  obtain ⟨S,hS,cs,ks,cover⟩ := preferred_crossing D hn cb hb
    (z := fun _ => (sg:ℂ)) continuous_const (fun _ => hz)
  refine ⟨S,?_,cs,ks,cover⟩
  intro p hp
  obtain ⟨hq,e⟩ := hS hp
  have h := ordered_root D (hb p.1) hq
  have pos := norm_pos_iff.mpr (preferred_ne D hn h hq.1)
  have er : imbalance p.2 = ‖preferred D p.2‖ * sg := by
    simpa only [preferred_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero] using congrArg Complex.re e
  have ei : (preferred D p.2).im = 0 := by
    simpa using congrArg Complex.im e
  refine ⟨hq,?_,positive_quarter D h ei⟩
  rw [er]
  rcases hsg with rfl|rfl <;> simpa using pos

theorem rectangles (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (cb : Continuous b) (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1)
    {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    Crosses {p : I × Four | p.2 ∈ roots γ (b p.1) ∧ imbalance p.2 = 0 ∧
      0 < sg * (preferred D p.2).im} := by
  have hz : ‖(sg:ℂ) * Complex.I‖ = 1 := by rcases hsg with rfl|rfl <;> simp
  obtain ⟨S,hS,cs,ks,cover⟩ := preferred_crossing D hn cb hb
    (z := fun _ => (sg:ℂ)*Complex.I) continuous_const (fun _ => hz)
  refine ⟨S,?_,cs,ks,cover⟩
  intro p hp
  obtain ⟨hq,e⟩ := hS hp
  have h := ordered_root D (hb p.1) hq
  have pos := norm_pos_iff.mpr (preferred_ne D hn h hq.1)
  have er : imbalance p.2 = 0 := by
    simpa [preferred_re] using congrArg Complex.re e
  have ei : (preferred D p.2).im = ‖preferred D p.2‖ * sg := by
    simpa using congrArg Complex.im e
  refine ⟨hq,er,?_⟩
  rw [ei]
  rcases hsg with rfl|rfl <;> simpa using pos

end SquarePeg.GapContinuation
end
