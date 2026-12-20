import SquarePeg.RunMirror

/-!
# The global class containing earlier G

The sign of the separation and the vanishing interior reading are
locally constant on the full genuine zero set. Only the distinction
between earlier and later uses a short collar.
-/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Test Filter Topology

variable {γ : ℝ → ℂ} {a : Sectors γ} {p : Plane} {b : ℝ}

def group (a : Sectors γ) (z : Plane) : ℤ :=
  if Test.G.inside a z = 0 ∧ 0 < Test.G.span a z then 1 else 0

def complement (a : Sectors γ) := charge a - group a

def hits (a : Sectors γ) := {z ∈ band 1 | r a z = 0}

variable (h : Calibrated a)
include h

theorem target (s : p ∈ band 1) :
    Shot γ Test.G.sign (γ p.1) (γ p.2) (pred γ p) :=
  Test.G.shot (mem_range_self _) (mem_range_self _) (h.ne s.1 s.2)

theorem angle_data :
    ContinuousOn (Test.G.inside a) (hits a) ∧
    ContinuousOn (Test.G.span a) (hits a) ∧
    (∀ z ∈ hits a, ∃ j : ℤ, Test.G.inside a z = j) ∧
    ∀ z ∈ hits a, Test.G.span a z ≠ 0 := by
  have cu := h.cont.comp (@continuous_fst ℝ ℝ _ _)
  have cv := h.cont.comp (@continuous_snd ℝ ℝ _ _)
  have cz := pred_cont h.cont
  have uz : ContinuousOn (fun z : Plane => a.ψ (γ z.1) (pred γ z)) (hits a) :=
    a.cont.comp (cu.prodMk cz).continuousOn
      (fun z m => ⟨mem_range_self _,m.2.ge,(target h m.1).zx.symm⟩)
  have uv : ContinuousOn (fun z : Plane => a.k.χ (γ z.1) (γ z.2)) (hits a) :=
    a.k.cont.comp (cu.prodMk cv).continuousOn
      (fun z m => ⟨a.on_curve (mem_range_self _),mem_range_self _,(target h m.1).xy⟩)
  have vu : ContinuousOn (fun z : Plane => a.k.χ (γ z.2) (γ z.1)) (hits a) :=
    a.k.cont.comp (cv.prodMk cu).continuousOn
      (fun z m => ⟨a.on_curve (mem_range_self _),mem_range_self _,(target h m.1).xy.symm⟩)
  have zu : ContinuousOn (fun z : Plane => a.k.χ (pred γ z) (γ z.1)) (hits a) :=
    a.k.cont.comp (cz.prodMk cu).continuousOn
      (fun z m => ⟨a.outside _ m.2.le,mem_range_self _,(target h m.1).zx⟩)
  have ci : ContinuousOn (Test.G.inside a) (hits a) :=
    (continuousOn_const.mul (uz.sub uv)).add continuousOn_const
  have ce : ContinuousOn (Test.G.level a) (hits a) :=
    (continuousOn_const.mul (zu.sub vu)).add continuousOn_const
  have eq (z : Plane) (m : z ∈ hits a) :
      Test.G.level a z - Test.G.inside a z = Test.G.span a z :=
    a.diff (target h m.1) m.2
  exact ⟨ci,(ce.sub ci).congr (fun z m => (eq z m).symm),
    fun z m => a.integral (target h m.1) m.2.ge,
    fun z m e => a.apart (target h m.1) m.2 ((eq z m).trans e)⟩

theorem group_cont : ContinuousOn (group a) (hits a) := by
  obtain ⟨m,s,i,n⟩ := angle_data h
  have c := near_cont m (show (1:ℝ)/4 < 1/2 by norm_num) (by
    intro z hz
    obtain ⟨j,e⟩ := i z hz
    exact ⟨j,by rw [e]; norm_num⟩)
  intro z hz
  have fixed := (c z hz).eventually
    ((isOpen_discrete {near (Test.G.inside a z)}).mem_nhds (mem_singleton _))
  have side : ∀ᶠ y in 𝓝[hits a] z, 0 < Test.G.span a y ↔ 0 < Test.G.span a z := by
    rcases lt_or_gt_of_ne (n z hz) with l|l
    · filter_upwards [(s z hz).eventually (gt_mem_nhds l)] with y hy
      exact iff_of_false (not_lt.mpr hy.le) (not_lt.mpr l.le)
    filter_upwards [(s z hz).eventually (lt_mem_nhds l)] with y hy using iff_of_true hy l
  apply (continuousWithinAt_const (b := group a z)).congr_of_eventuallyEq _ rfl
  filter_upwards [fixed,side,self_mem_nhdsWithin] with y e r hy
  have w : near (Test.G.inside a y) = near (Test.G.inside a z) := e
  have a₀ : Test.G.inside a y = Test.G.inside a z := by
    rw [← near_int i y hy,w,near_int i z hz]
  simp only [group,a₀,r]

end SquarePeg.SidePasting.Diagonal
