import SquarePeg.PairedDepthsFlowBase

/-!
# Edge comparison by freezing a shift chart

A normal edge can be traversed on the initial shift chart by rescaling
its length. Match the two ends, use the mean value theorem in the
frozen chart, then recover the intermediate marks by continuity. No
differentiation of a family of solutions with respect to initial data
is needed.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.FlowCut
open Set Lattice

variable {P : ℝ → ShiftChart} {T : ℝ} {f g F G : ℝ → ℝ}

private theorem scale {R : ℝ → ℝ} (m : StrictMono R) (tp : 0 < T) (a s : ℝ) :
    ∃ k > (0:ℝ), R (a+s) = R a + T*(s*k) := by
  rcases lt_trichotomy s 0 with h|rfl|h
  · have lt : R (a+s) < R a := m (by linarith)
    exact ⟨(R (a+s)-R a)/(T*s),div_pos_of_neg_of_neg (sub_neg.mpr lt)
      (mul_neg_of_pos_of_neg tp h),by field_simp [h.ne]; ring⟩
  · exact ⟨1,zero_lt_one,by ring_nf⟩
  have gt : R a < R (a+s) := m (by linarith)
  exact ⟨(R (a+s)-R a)/(T*s),div_pos (sub_pos.mpr gt) (mul_pos tp h),
    by field_simp; ring⟩

private theorem intermediate {R : ℝ → ℝ} (c : Continuous R) (a s : ℝ)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ t ∈ Icc (0:ℝ) 1, R (a+t*s) = R a + r*(R (a+s)-R a) := by
  let Q := fun t => R (a+t*s)
  have cq : ContinuousOn Q (Icc 0 1) := (show Continuous Q by unfold Q; fun_prop).continuousOn
  rcases le_total (R a) (R (a+s)) with h|h
  · apply intermediate_value_Icc zero_le_one cq
    simp only [Q,zero_mul,one_mul,add_zero,mem_Icc]
    exact ⟨by linarith only [mul_nonneg hr.1 (sub_nonneg.mpr h)],
      by linarith only [mul_le_of_le_one_left (sub_nonneg.mpr h) hr.2]⟩
  apply intermediate_value_Icc' zero_le_one cq
  simp only [Q,zero_mul,one_mul,add_zero,mem_Icc]
  exact ⟨by linarith only [mul_le_of_le_one_left (sub_nonneg.mpr h) hr.2],
    by linarith only [mul_nonneg hr.1 (sub_nonneg.mpr h)]⟩

private theorem match_right (v : Valid P T) (a : Vec) (s : ℝ) :
    ∃ k > (0:ℝ),
      (slice P T (change a 0 (a 0+s))).right T (change a 0 (a 0+s)) =
        (slice P T a).right T (change a 0 (a 0+s*k)) ∧
      ∀ r ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
        (slice P T (change a 0 (a 0+t*s))).right T (change a 0 (a 0+t*s)) =
          (slice P T a).right T (change a 0 (a 0+r*(s*k))) := by
  let z := terrainShift T a
  let R := fun u => T*u+(P (T*u)).u z
  have cr : Continuous R := (continuous_const.mul continuous_id').add
    (v.offset.comp ((continuous_const.mul continuous_id').prodMk continuous_const))
  have mr : StrictMono R := (v.order z).comp (strictMono_id.const_mul v.pos)
  obtain ⟨k,hk,eq⟩ := scale mr v.pos (a 0) s
  refine ⟨k,hk,?_,?_⟩
  · simp only [R,z,terrainShift] at eq
    simp [ShiftChart.right,slice,terrainShift,change]
    linarith only [eq]
  intro r hr
  obtain ⟨t,ht,e⟩ := intermediate cr (a 0) s hr
  rw [eq] at e
  refine ⟨t,ht,?_⟩
  simp only [R,z,terrainShift] at e
  simp [ShiftChart.right,slice,terrainShift,change]
  linarith only [e]

private theorem match_data {Q R : ShiftChart} {a : Vec} {u z : ℝ}
    (eq : Q.right T (change a 0 u) = R.right T (change a 0 z)) :
    Q.action F G T (change a 0 u) = R.action F G T (change a 0 z) ∧
    Q.gradient f g T (change a 0 u) 0 = R.gradient f g T (change a 0 z) 0 := by
  simp only [ShiftChart.action,ShiftChart.gradient,ShiftChart.left,eq,if_true]
  simp [terrainH,terrainShift,change]

theorem edges (v : Valid P T)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z) :
    EdgeComparison (action P F G T) (gradient P f g T) := by
  intro a i s
  have d := ShiftChart.deriv (T := T) (P := slice P T a) e j (v.at_slice a).deriv
  by_cases dir : i = 0
  · subst i
    obtain ⟨k,hk,en,mid⟩ := match_right v a s
    obtain ⟨r,hr,me⟩ := edge_mvt d a 0 (s*k)
    obtain ⟨t,ht,mt⟩ := mid r hr
    refine ⟨t,ht,k,hk,?_⟩
    unfold action gradient
    rw [(match_data (f := f) (g := g) en).1,(match_data (F := F) (G := G) mt).2,
      me,mul_assoc]
  obtain ⟨t,ht,me⟩ := edge_mvt d a i s
  have same (u : ℝ) : slice P T (change a i u) = slice P T a := by
    simp [slice,change,Ne.symm dir]
  refine ⟨t,ht,1,zero_lt_one,?_⟩
  unfold action gradient
  rw [same,same,mul_one,me]

end SquarePeg.ArcReturn.PairedDepths.FlowCut
end
