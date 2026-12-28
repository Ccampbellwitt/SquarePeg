import SquarePeg.PairedDepthsEnvelope

/-! The reduced gradient, including existence and continuity of its shift.
F and G are arbitrary differentiable primitives. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Filter Topology
variable {F G f g : ℝ → ℝ} {a b : ℝ}

theorem continuous_shift
    (cf : Continuous f) (m : ℝ × ℝ → ℝ)
    (eq : ∀ z, armShift f z.1 z.2 (m z) = 0)
    (ord : ∀ t x, StrictMono (armShift f t x)) :
    Continuous m := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε ep
  have ct (d : ℝ) : Continuous (fun p : ℝ × ℝ => armShift f p.1 p.2 d) := by
    unfold armShift
    fun_prop
  have lower := ord z.1 z.2 (show m z - ε < m z by linarith)
  have upper := ord z.1 z.2 (show m z < m z + ε by linarith)
  rw [eq z] at lower upper
  have lo : ∀ᶠ p in 𝓝 z, armShift f p.1 p.2 (m z - ε) < 0 :=
    (ct _).continuousAt.eventually (gt_mem_nhds lower)
  have hi : ∀ᶠ p in 𝓝 z, 0 < armShift f p.1 p.2 (m z + ε) :=
    (ct _).continuousAt.eventually (lt_mem_nhds upper)
  filter_upwards [lo,hi] with p l h
  rw [← eq p] at l h
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(ord _ _).lt_iff_lt.mp l,(ord _ _).lt_iff_lt.mp h]

theorem minimizing_shift (dF : ∀ z, HasDerivAt F (f z) z) (G : ℝ → ℝ)
    (t x m : ℝ) (eq : armShift f t x m = 0) (ord : StrictMono (armShift f t x))
    (d : ℝ) : potential F G t x m ≤ potential F G t x d := by
  have ct : Continuous (potential F G t x) :=
    continuous_iff_continuousAt.mpr fun z => (potential_D dF G t x z).continuousAt
  have mv (u v : ℝ) (uv : u < v) :=
    exists_hasDerivAt_eq_slope (potential F G t x) (armShift f t x)
      uv ct.continuousOn (fun z _ => potential_D dF G t x z)
  rcases lt_trichotomy m d with l|e|r
  · obtain ⟨z,hz,ez⟩ := mv m d l
    have p := ord hz.1
    rw [eq,ez] at p
    rw [lt_div_iff₀ (sub_pos.mpr l)] at p
    linarith
  · exact le_of_eq (congrArg _ e)
  obtain ⟨z,hz,ez⟩ := mv d m r
  have p := ord hz.2
  rw [eq,ez] at p
  rw [div_lt_iff₀ (sub_pos.mpr r)] at p
  linarith

theorem reduced_gradient (cf : Continuous f) (cg : Continuous g)
    (dF : ∀ z, HasDerivAt F (f z) z) (dG : ∀ z, HasDerivAt G (g z) z)
    (sf : SlopeRange f a b) (ab : a+b < 1) :
    ∃ m : ℝ × ℝ → ℝ, Continuous m ∧
      (∀ z, armShift f z.1 z.2 (m z) = 0) ∧
      (∀ t x d, potential F G t x (m (t,x)) ≤ potential F G t x d) ∧
      ∀ t x,
        HasDerivAt (fun u => potential F G u x (m (u,x)))
          (axisGap f g t x (m (t,x))) t ∧
        HasDerivAt (fun u => potential F G t u (m (t,u)))
          (endGap f g t x (m (t,x))) x := by
  have ex (z : ℝ × ℝ) := (exists_unique_shift sf ab cf z.1 z.2).exists
  choose m hm using ex
  have ord := unique_shift sf ab
  have cm := continuous_shift cf m hm ord
  have opt (t x d : ℝ) := minimizing_shift dF G t x (m (t,x)) (hm (t,x)) (ord t x) d
  refine ⟨m,cm,hm,opt,?_⟩
  intro t x
  constructor
  · apply envelope_derivative (fun u d => potential F G u x d)
      (fun u d => axisGap f g u x d) (fun u => m (u,x)) t
    · exact fun z d => potential_t dF dG z x d
    · unfold axisGap
      fun_prop
    · fun_prop
    exact fun z d => opt z x d
  apply envelope_derivative (fun u d => potential F G t u d)
    (fun u d => endGap f g t u d) (fun u => m (t,u)) x
  · exact fun z d => potential_x dF dG t z d
  · unfold endGap
    fun_prop
  · fun_prop
  exact fun z d => opt t z d

end SquarePeg.ArcReturn.PairedDepths
