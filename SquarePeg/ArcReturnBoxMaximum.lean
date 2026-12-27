import SquarePeg.ArcReturnShortPairs

/-! Records on closed boxes. The endpoint can be a cusp, and the
maximum on the preferred arm is allowed to be zero. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real Filter
open scoped Topology
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {b j : Bool}

def side (b j : Bool) (w : Circle) := if j then -across b w else across b w

theorem side_c (b j : Bool) : Continuous (side b j) := by
  cases j
  · exact across_c b
  exact (across_c b).neg

theorem side_sign (s : SplitSlab γ) (b j : Bool) (w : Circle) :
    (0 ≤ side b j w → 0 ≤ height b j (γ w)) ∧
    (side b j w ≤ 0 → height b j (γ w) ≤ 0) := by
  cases b <;> cases j <;> simp [side,across,height] <;>
    constructor <;> first | exact s.lower w | exact s.upper w

theorem side_abs (b j : Bool) (p : ℂ) : |height b j p| = |p.im| := by
  cases b <;> cases j <;> simp [height]

theorem side_nonzero {w : Circle} (h : 0 < side b j w) : py w ≠ 0 := by
  intro e
  simp [side,across,e] at h

theorem points_near_cut (c : Continuous γ) (s : SplitSlab γ) (b j : Bool)
    {t : ℝ} (tp : 0 < t) : ∃ w, 0 < side b j w ∧ sizeAt b (γ w) ≤ t := by
  let f := fun r : ℝ => cutVertex b * Circle.exp r
  have cf : Continuous f := continuous_const.mul Circle.exp.continuous
  have a : sizeAt b (γ (f 0)) < t := by
    simpa [f,(cut_value s b).1] using tp
  obtain ⟨δ,dp,d⟩ := Metric.isOpen_iff.mp
    (isOpen_lt ((size_c b).comp (c.comp cf)) continuous_const) (0:ℝ) a
  let u := min δ π / 2
  have p : 0 < u := half_pos (lt_min dp pi_pos)
  have v : u < min δ π := half_lt_self (lt_min dp pi_pos)
  have h := Real.sin_pos_of_pos_of_lt_pi p (v.trans_le (min_le_right _ _))
  have l := v.trans_le (min_le_left _ _)
  let r := if j then -u else u
  have small : r ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    cases j <;> simp [r,abs_of_pos p,l]
  refine ⟨f r,?_,(show sizeAt b (γ (f r)) < t from d small).le⟩
  cases b <;> cases j <;>
    simp only [side,across,py,f,r,cutVertex,if_true,Bool.false_eq_true,if_false,
      Circle.coe_mul,Circle.coe_one,west_val,Circle.coe_exp,neg_mul,one_mul,
      Complex.neg_im,Complex.exp_ofReal_mul_I_im,Real.sin_neg,neg_neg] <;> linarith

theorem local_record (c : Continuous γ) (s : SplitSlab γ) (b j : Bool)
    {t : ℝ} (tp : 0 < t) :
    ∃ w, 0 < side b j w ∧ sizeAt b (γ w) ≤ t ∧ Record (range γ) b j t (γ w) := by
  let K := {w | sizeAt b (γ w) ≤ t}
  obtain ⟨a,ha,sa⟩ := points_near_cut c s b j tp
  have ck : IsCompact K := (isClosed_le ((size_c b).comp c) continuous_const).isCompact
  obtain ⟨w,hw,maxi⟩ := ck.exists_isMaxOn ⟨a,sa⟩ ((height_c b j).comp c).continuousOn
  have h : 0 ≤ height b j (γ a) := (side_sign s b j a).1 ha.le
  have m (v) (hv : sizeAt b (γ v) ≤ t) (nv : 0 ≤ height b j (γ v))
      (best : height b j (γ w) ≤ height b j (γ v)) : Record (range γ) b j t (γ v) := by
    refine ⟨(max_le_iff.mp hv).1,?_⟩
    rintro _ ⟨u,rfl⟩ x y
    rcases le_total (height b j (γ u)) 0 with l|l
    · exact l.trans nv
    have r : u ∈ K := by
      change max (run b (γ u)) |(γ u).im| ≤ t
      rw [← side_abs b j,abs_of_nonneg l]
      exact max_le x y
    exact (maxi r).trans best
  by_cases good : 0 < side b j w
  · exact ⟨w,good,hw,m w hw ((side_sign s b j w).1 good.le) le_rfl⟩
  exact ⟨a,ha,sa,m a sa h (((side_sign s b j w).2 (not_lt.mp good)).trans h)⟩

end SquarePeg.ArcReturn
