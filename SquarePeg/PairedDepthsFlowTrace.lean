import SquarePeg.PairedDepthsFlowRegular

/-! # Prescribing both the angular share and a lower action bound -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.FlowCut
open Set Lattice

variable {P : ℝ → ShiftChart} {L T ε b c : ℝ} {f g F G : ℝ → ℝ}
  {θ : ℝ × ℝ → ℝ} {R : DepthTriple → ℝ}

def errorBand (f g F G : ℝ → ℝ) (θ : ℝ × ℝ → ℝ) (R : DepthTriple → ℝ) (ε : ℝ) :=
  {p : DepthTriple | R p ≤ depthAction F G p ∧
    |leftChange f p.1 p.2.1 p.2.2 - θ (p.1,p.2.1)*outerGap f g p| ≤ ε*outerGap f g p}

theorem error_closed (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ct : Continuous θ) (cr : Continuous R) :
    IsClosed {p : ℝ × DepthTriple | p.2 ∈ errorBand f g F G θ R p.1} := by
  simp only [errorBand,mem_setOf_eq,setOf_and]
  unfold outerGap leftChange
  exact (isClosed_le (cr.comp continuous_snd) ((depthAction_cont e j).comp continuous_snd)).inter
    (isClosed_le (by fun_prop) (by fun_prop))

theorem in_band (hf : InCone f) (hg : InCone g) (v : Valid P T)
    (ap : Approximates P T θ ε) {x : Vec} (d : x ∈ domain)
    (tg : Tangent (gradient P f g T) x) (pos : 0 < gradient P f g T x 0)
    (hi : R (point P T x) ≤ action P F G T x) :
    point P T x ∈ errorBand f g F G θ R ε := by
  refine ⟨by rw [action_point]; exact hi,?_⟩
  let Q := slice P T x
  let s := Q.left T x
  let t := Q.right T x
  let h := terrainH T x
  have q := v.at_slice x
  obtain ⟨k,_,bound⟩ := (tangent hf hg v d tg pos).2.2.2
  have ub : max s t ≤ 2*T := bound.trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right v.pos.le (d 0).2) (by norm_num))
  obtain ⟨sm,tm⟩ := max_le_iff.mp ub
  have lp : 0 < min s t := k.pos.trans k.depth
  have lt : |t-s| < T := by
    rw [show t-s = terrainShift T x from ShiftChart.diff Q T x]
    exact ShiftChart.shift_lt hf hg q d tg pos
  obtain ⟨sp,tp⟩ := lt_min_iff.mp lp
  have approx := ap (T*x 0) s t ⟨sp.le,sm⟩ ⟨tp.le,tm⟩ lt.le (ShiftChart.top Q T x)
  rw [show t-s = terrainShift T x from ShiftChart.diff Q T x] at approx
  have a := (ShiftChart.inner (P := Q) v.pos tg)
  have p := sub_pos.mpr (ShiftChart.outer (P := Q) v.pos tg pos)
  change |leftChange f s t h - θ (s,t)*(f s+g t-h)| ≤ ε*(f s+g t-h)
  rw [(normal_split a.1 a.2).1,← sub_mul,abs_mul,abs_of_pos p]
  exact mul_le_mul_of_nonneg_right approx p.le

/-- Both the outer-mark test and the action test are evaluated on
the original physical data. -/
def straddles (T : ℝ) (p : DepthTriple) : Prop := min p.1 p.2.1 ≤ T ∧ T ≤ cutoff p

theorem approximate_trace (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (v : Valid P T) (tl : 12*T ≤ L) (ap : Approximates P T θ ε)
    (path : Passage (action P F G T) b c) (pc : 0 ≤ c)
    (cr : Continuous R) (low : ∀ p, c ≤ R p) (wall : ∀ p, straddles T p → R p = c) :
    ∃ C : Set DepthTriple, IsCompact C ∧ IsConnected C ∧
      (∀ p ∈ C, NonnegativeInner f g p ∧ cutoff p ≤ 2*T ∧ p ∈ errorBand f g F G θ R ε) ∧
      (∃ p ∈ C, depthAction F G p = R p) ∧ ∃ p ∈ C, straddles T p := by
  have tp := v.pos
  have reg := regular w hf hg cf cg e j v (by linarith only [tl,tp])
  have cp := point_cont v
  obtain ⟨m,sel⟩ := selected_of_outer w hf hg cf cg tp tl reg cp (tangent hf hg v)
  have at_top (x : Vec) (hx : x 0 = 1) : straddles T (point P T x) := by
    have h := ShiftChart.between (v.at_slice x) x
    rw [hx,mul_one] at h
    exact h
  obtain ⟨S,sub,co,cn,⟨x,hx,eq⟩,⟨y,hy,top⟩⟩ :=
    component_at_test reg sel path pc (cr.comp cp) (fun _ _ => low _)
      (fun z _ h => wall _ (at_top z h))
  refine ⟨point P T '' S,co.image cp,cn.image _ cp.continuousOn,?_,
    ⟨_,⟨x,hx,rfl⟩,(action_point _ _ _ _ _).trans eq⟩,⟨_,⟨y,hy,rfl⟩,at_top y top⟩⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨d,tg,nn,hi⟩ := sub hz
  have pos := (sel.inside z d nn).2.2.2
  obtain ⟨i,_,ub⟩ := (tangent hf hg v d tg pos).2.2.2
  exact ⟨i,by linarith only [ub,mul_le_of_le_one_right tp.le (d 0).2],
    in_band hf hg v ap d tg pos hi⟩

end SquarePeg.ArcReturn.PairedDepths.FlowCut
end
