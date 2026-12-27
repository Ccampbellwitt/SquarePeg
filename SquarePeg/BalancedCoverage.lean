import SquarePeg.BalancedContinuum

/-!
# Directions and positions on a single protected family

A continuous real function on a compact connected space takes equal
values somewhere on a point and its translate by a self-map. This
prevents a circle-valued function which changes everywhere under the
translate from missing any direction. We apply it to the first vertex,
to the bearings of sides and diagonals, and to the pair of square tests.
-/

noncomputable section
namespace SquarePeg.BalancedCoverage
open Set Real Exchange AlignedIncidence ChartBundle PolygonChart
  InvariantFour BalancedContinuum Support

variable {S : Set Four} {γ : ℝ → ℂ}

theorem coincidence (cs : IsCompact S) (ks : IsConnected S)
    {r : Four → Four} (cr : Continuous r) (rs : MapsTo r S S)
    {g : Four → ℝ} (cg : ContinuousOn g S) :
    ∃ q ∈ S, g (r q) = g q := by
  obtain ⟨u,hu,hmin⟩ := cs.exists_isMinOn ks.nonempty cg
  obtain ⟨v,hv,hmax⟩ := cs.exists_isMaxOn ks.nonempty cg
  have cd := (cg.comp cr.continuousOn rs).sub cg
  obtain ⟨q,hq,h⟩ := ks.isPreconnected.intermediate_value hv hu cd
    (show (0:ℝ) ∈ Icc (g (r v) - g v) (g (r u) - g u) from
      ⟨sub_nonpos.mpr (hmax (rs hv)), sub_nonneg.mpr (hmin (rs hu))⟩)
  exact ⟨q,hq,sub_eq_zero.mp h⟩

theorem covers_circle (cs : IsCompact S) (ks : IsConnected S)
    {r : Four → Four} (cr : Continuous r) (rs : MapsTo r S S)
    {f : Four → Circle} (cf : ContinuousOn f S)
    (ne : ∀ q ∈ S, f (r q) ≠ f q) (z : Circle) :
    ∃ q ∈ S, f q = z := by
  by_contra bad
  have cutfree : ∀ q ∈ S, f q ≠ Circle.exp (Complex.arg (z : ℂ)) :=
    fun q hq eq => bad ⟨q,hq,eq.trans (Circle.exp_arg z)⟩
  have h := cut_cont (t := fun _ => Complex.arg (z : ℂ)) continuousOn_const cf cutfree
  obtain ⟨q,hq,e⟩ := coincidence cs ks cr rs h
  apply ne q hq
  simpa only [exp_cut] using congrArg Circle.exp e

theorem covers_bearings (cs : IsCompact S) (ks : IsConnected S)
    {r : Four → Four} (cr : Continuous r) (rs : MapsTo r S S)
    {f : Four → ℂ} (cf : Continuous f)
    (flip : ∀ q ∈ S, f (r q) = -f q) (nz : ∀ q ∈ S, f q ≠ 0)
    (z : Circle) : ∃ q ∈ S, bearing (f q) = z := by
  have c : ContinuousOn (fun q => bearing (f q)) S := by
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_bearing (cf.comp continuous_subtype_val) (fun q => nz _ q.2)
  exact covers_circle cs ks cr rs c
    (fun q hq => by rw [flip q hq]; exact bearing_neg_ne (nz q hq)) z

/-- Any chosen boundary point appears in each position. -/
theorem vertex_coverage (D : ChartData γ) (cs : IsCompact S) (ks : IsConnected S)
    (hs : S ⊆ balanced γ) (rs : ∀ q ∈ S, rot q ∈ S) {X : ℂ} (hx : X ∈ range γ) :
    (∃ q ∈ S, q.1.1 = X) ∧ (∃ q ∈ S, q.1.2 = X) ∧
    (∃ q ∈ S, q.2.1 = X) ∧ (∃ q ∈ S, q.2.2 = X) := by
  have mem (q : Four) (hq : q ∈ S) : q.1.1 ∈ range γ := (genuine D (hs hq)).1.1
  have cm : ContinuousOn (fun q : Four => D.α q.1.1) S :=
    (chartData_alpha_continuousOn_ext D).comp
      (continuous_fst.comp continuous_fst).continuousOn
      (fun q hq => D.ext_range (mem q hq))
  have ne (q : Four) (hq : q ∈ S) : D.α (rot q).1.1 ≠ D.α q.1.1 := by
    intro e
    exact (genuine D (hs hq)).2.1
      (D.alpha_injOn (mem q hq) (mem _ (rs q hq)) e.symm)
  obtain ⟨q,hq,eq⟩ := covers_circle cs ks continuous_rot (fun _ => rs _) cm ne (D.α X)
  have e := D.alpha_injOn (mem q hq) hx eq
  have h₁ := rs q hq
  have h₂ := rs _ h₁
  exact ⟨⟨q,hq,e⟩,⟨rot (rot (rot q)),rs _ h₂,e⟩,⟨rot (rot q),h₂,e⟩,rot q,h₁,e⟩

theorem directions (D : ChartData γ) (cs : IsCompact S) (ks : IsConnected S)
    (hs : S ⊆ balanced γ) (rs : ∀ q ∈ S, rot q ∈ S) (z : Circle) :
    (∃ q ∈ S, bearing (q.1.2 - q.1.1) = z) ∧
    (∃ q ∈ S, bearing (firstDiag q) = z) := by
  have cr := continuous_rot.comp continuous_rot
  have rs' : MapsTo (rot ∘ rot) S S := fun q hq => rs _ (rs q hq)
  constructor
  · refine covers_bearings cs ks cr rs' (f := fun q => q.1.2 - q.1.1)
      (by fun_prop) ?_ (fun q hq => sub_ne_zero.mpr (genuine D (hs hq)).2.1.symm) z
    intro q hq
    have h := (genuine D (hs hq)).1.2.2.2.2.1
    dsimp only [Function.comp_apply, rot]
    linear_combination h
  · refine covers_bearings cs ks cr rs' (f := firstDiag) (by unfold firstDiag; fun_prop)
      ?_ (fun q hq => sub_ne_zero.mpr (genuine D (hs hq)).2.2.1.symm) z
    intro q _
    exact (neg_sub _ _).symm

/-- A simultaneous zero of these two coordinates is a square. -/
def shape (q : Four) : ℂ := ⟨imbalance q,2 * dot q⟩

theorem continuous_shape : Continuous shape := by
  have c : Continuous (fun q => ((shape q).re : ℂ) + ((shape q).im : ℂ) * Complex.I) := by
    simp only [shape,imbalance,dot,firstDiag,secondDiag]
    fun_prop
  simpa only [Complex.re_add_im] using c

theorem shape_rot (q : Four) : shape (rot q) = -shape q := by
  apply Complex.ext <;> simp [shape,imbalance_rot,dot_rot]

theorem shape_directions {G : Set ℂ} (cs : IsCompact S) (ks : IsConnected S)
    (hs : ∀ q ∈ S, Genuine G q) (rs : ∀ q ∈ S, rot q ∈ S)
    (hn : ¬ HasCenteredSquare G) (z : Circle) :
    ∃ q ∈ S, bearing (shape q) = z := by
  refine covers_bearings cs ks continuous_rot (fun _ => rs _) continuous_shape
    (fun q _ => shape_rot q) ?_ z
  intro q hq e
  have hr : imbalance q = 0 := congrArg Complex.re e
  have hi : 2 * dot q = 0 := congrArg Complex.im e
  exact hn (square_of_joint_zero (hs q hq) (by linarith) hr)

end SquarePeg.BalancedCoverage
end
