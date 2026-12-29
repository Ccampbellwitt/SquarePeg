import SquarePeg.DefectTemplate

/-! # A positive margin against every possible vertex collision

The search uses all equal perpendicular diagonal pairs in a compact image,
without restrictions to a single spacing or ordering.
-/

noncomputable section
namespace SquarePeg.MidpointMargin
open Set ChartBundle InvariantFour BalancedContinuum BalancedCoverage
  MovingDefect Trapezoid Exchange

variable {G : Set ℂ} {q : Four} {b : ℝ}

def pairs (G : Set ℂ) : Set Four :=
  {q ∈ (G ×ˢ G) ×ˢ (G ×ˢ G) | shape q = 0}

def score (b : ℝ) (q : Four) : ℝ := ‖K q‖ - b * ‖defect q‖

theorem compact_pairs (cg : IsCompact G) : IsCompact (pairs G) :=
  ((cg.prod cg).prod (cg.prod cg)).inter_right (isClosed_eq continuous_shape continuous_const)

theorem continuous_score (b : ℝ) : Continuous (score b) := by
  have ck : Continuous K := by unfold K firstDiag secondDiag; fun_prop
  exact ck.norm.sub (continuous_const.mul continuous_defect.norm)

theorem same (h : q ∈ pairs G) : ‖K q‖ = ‖H q‖ := by
  have d : 2 * dot q = 0 := congrArg Complex.im h.2
  have sq : ‖K q‖ ^ 2 = ‖H q‖ ^ 2 := by linarith only [(geometry q).2,d]
  exact le_antisymm (le_of_sq_le_sq sq.le (norm_nonneg _))
    (le_of_sq_le_sq sq.ge (norm_nonneg _))

theorem lower {u v x : ℂ} (e : u = 2 * x + v) :
    ‖u‖ - ‖v‖ ≤ 2 * ‖x‖ := by
  rw [e]
  have h := norm_add_le (2*x) v
  rw [norm_mul] at h
  norm_num at h
  linarith only [h]

def Separated (q : Four) (s : ℝ) : Prop :=
  s ≤ 2 * ‖q.1.2 - q.1.1‖ ∧ s ≤ 2 * ‖q.2.1 - q.1.2‖ ∧
  s ≤ 2 * ‖q.2.1 - q.2.2‖ ∧ s ≤ 2 * ‖q.2.2 - q.1.1‖ ∧
  s ≤ 2 * ‖firstDiag q‖ ∧ s ≤ 2 * ‖secondDiag q‖

theorem separation (h : q ∈ pairs G) (hb : 1 ≤ b) : Separated q (score b q) := by
  have a : score b q ≤ ‖K q‖ - ‖defect q‖ := by
    unfold score
    linarith only [mul_le_mul_of_nonneg_right hb (norm_nonneg (defect q))]
  have z : score b q ≤ ‖H q‖ - ‖defect q‖ := by rwa [← same h]
  have v : score b q ≤ ‖K q‖ := a.trans (sub_le_self _ (norm_nonneg _))
  have d : ‖firstDiag q‖ ^ 2 = ‖secondDiag q‖ ^ 2 :=
    sub_eq_zero.mp (DefectSector.sector_ray h.2).1
  have eq := le_antisymm (le_of_sq_le_sq d.le (norm_nonneg _))
    (le_of_sq_le_sq d.ge (norm_nonneg _))
  have t : ‖K q‖ ≤ ‖firstDiag q‖ + ‖secondDiag q‖ := norm_add_le _ _
  refine ⟨z.trans ?_,a.trans ?_,z.trans ?_,a.trans ?_,by linarith only [t,v,eq],
    by linarith only [t,v,eq]⟩
  · rw [← norm_neg (defect q)]
    apply lower
    unfold H firstDiag secondDiag defect
    ring
  · apply lower
    unfold K firstDiag secondDiag defect
    ring
  · apply lower
    unfold H firstDiag secondDiag defect
    ring
  · rw [← norm_neg (defect q)]
    apply lower
    unfold K firstDiag secondDiag defect
    ring

theorem finish (h : q ∈ pairs G) (p : 0 < score b q) (hb : 1 ≤ b)
    (z : defect q = 0) : HasCenteredSquare G := by
  obtain ⟨_,m,_,n,_⟩ := separation h hb
  have i : q.1.2 ≠ q.2.1 := by
    intro e
    rw [e,sub_self,norm_zero,mul_zero] at m
    exact (not_le.mpr p) m
  have o : q.1.1 ≠ q.2.2 := by
    intro e
    rw [e,sub_self,norm_zero,mul_zero] at n
    exact (not_le.mpr p) n
  have d : 2 * dot q = 0 := congrArg Complex.im h.2
  exact square_of_joint_zero
    ⟨h.1.1.1,h.1.1.2,h.1.2.1,h.1.2.2,by unfold defect at z; linear_combination z,o,i⟩
    (by linarith only [d]) (DefectSector.sector_ray h.2).1

theorem seed {γ : ℝ → ℂ} (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ)) :
    ∃ q ∈ pairs (range γ), 0 < score 1 q := by
  obtain ⟨ε,hp,_,all⟩ := Trapezoid.crossing D hn (η := 1/8) (by norm_num) (by norm_num)
  obtain ⟨β,bp,be⟩ := exists_between hp
  obtain ⟨S,_,_,f,_,q,hq,t⟩ := all β ⟨bp,be⟩
  have w := f q hq
  have e : shape q = 0 := by
    apply Complex.ext
    · exact w.ray.1
    · change 2 * dot q = 0
      rw [t.1,mul_zero]
  have lt := (div_lt_one (norm_pos_iff.mpr w.nonzero)).mp w.tilt.2
  refine ⟨q,⟨?_,e⟩,by simpa [score] using sub_pos.mpr lt⟩
  obtain ⟨a,b,d,c,_,_,_,_,_,rfl⟩ := ordered w
  exact ⟨⟨mem_range_self _,mem_range_self _⟩,mem_range_self _,mem_range_self _⟩

end SquarePeg.MidpointMargin
end
