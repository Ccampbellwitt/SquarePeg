import SquarePeg.NodeBarrier
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt

/-!
# Finite travel time through a moving interval

An estimate on the longitudinal component of a vector field need hold
only during an actual crossing. No monotonicity of the coordinate
along a path is assumed. The positive constants are in area units.
-/
noncomputable section
namespace SquarePeg.PegScale.Node
open Set Real

variable {l r T v b c k : ℝ} {f : ℝ → ℝ}

theorem cross_time (lr : l ≤ r) (pv : 0 < v)
    (cf : ContinuousOn f (Icc l r))
    (h : ∀ x ∈ Ioo l r, ∃ d ≤ 2*(b-v*f x+k*c)/v, HasDerivAt f d x)
    (start : f l = 0) (stop : v*f r = b-c) :
    b+k*c ≤ exp (2*(r-l))*((1+k)*c) := by
  have w : ContinuousOn (fun x => b-v*f x+k*c) (Icc l r) :=
    (continuousOn_const.sub (continuousOn_const.mul cf)).add continuousOn_const
  have e := twice_decay lr w (by
    intro x hx
    obtain ⟨d,le,hd⟩ := h x hx
    have j := (le_div_iff₀ pv).mp le
    refine ⟨_, ?_, ((hd.const_mul v).const_sub b).add_const (k*c)⟩
    dsimp
    linarith)
  rw [start,stop] at e
  rw [mul_sub,exp_sub,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
  linarith

/-- Only the values strictly between the two faces need a speed bound. -/
theorem no_exit (hT : 0 ≤ T) (pv : 0 < v) (pc : 0 < c)
    (pk : 0 ≤ k) (bc : c < b)
    (room : exp (2*T)*((1+k)*c) < b+k*c)
    (cf : ContinuousOn f (Icc 0 T)) (start : f 0 ≤ 0)
    (h : ∀ x ∈ Ioo 0 T, 0 < f x → v*f x < b-c →
      ∃ d ≤ 2*(b-v*f x+k*c)/v, HasDerivAt f d x) :
    v*f T < b-c := by
  by_contra! n
  have cg : ContinuousOn (fun x => v*f x) (Icc 0 T) := continuousOn_const.mul cf
  have cr : IsCompact (Icc 0 T ∩ (fun x => v*f x) ⁻¹' Ici (b-c)) :=
    isCompact_Icc.of_isClosed_subset
      (cg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨r,⟨hr,er⟩,first⟩ := cr.exists_isLeast ⟨T,right_mem_Icc.mpr hT,n⟩
  change b-c ≤ v*f r at er
  have rr : v*f r = b-c := by
    have h0 : v*f 0 ≤ b-c := le_trans (mul_nonpos_of_nonneg_of_nonpos pv.le start)
      (sub_nonneg.mpr bc.le)
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc hr.1 (cg.mono (Icc_subset_Icc le_rfl hr.2))
      (show b-c ∈ Icc (v*f 0) (v*f r) from ⟨h0,er⟩)
    have a : r ≤ x := first ⟨⟨hx.1,hx.2.trans hr.2⟩,ge_of_eq e⟩
    rw [le_antisymm a hx.2]
    exact e
  have fr : 0 < f r := pos_of_mul_pos_right (rr.symm ▸ sub_pos.mpr bc) pv.le
  have cl : IsCompact (Icc 0 r ∩ f ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset
      ((cf.mono (Icc_subset_Icc le_rfl hr.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨l,⟨hl,el⟩,last⟩ := cl.exists_isGreatest ⟨0,left_mem_Icc.mpr hr.1,start⟩
  change f l ≤ 0 at el
  have ll : f l = 0 := by
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc hl.2 (cf.mono (Icc_subset_Icc hl.1 hr.2))
      (show 0 ∈ Icc (f l) (f r) from ⟨el,fr.le⟩)
    have a : x ≤ l := last ⟨⟨hl.1.trans hx.1,hx.2⟩,le_of_eq e⟩
    rw [← le_antisymm a hx.1]
    exact e
  have u := cross_time hl.2 pv (cf.mono (Icc_subset_Icc hl.1 hr.2)) (k := k) (by
    intro x hx
    have hx₀ := hl.1.trans_lt hx.1
    have hxT := hx.2.trans_le hr.2
    exact h x ⟨hx₀,hxT⟩
      (lt_of_not_ge (fun e => not_le.mpr hx.1 (last ⟨⟨hx₀.le,hx.2.le⟩,e⟩)))
      (lt_of_not_ge (fun e => not_le.mpr hx.2 (first ⟨⟨hx₀.le,hxT.le⟩,e⟩)))) ll rr
  exact not_le.mpr room (u.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by linarith [hr.2,hl.1])) (by positivity)))

end SquarePeg.PegScale.Node
