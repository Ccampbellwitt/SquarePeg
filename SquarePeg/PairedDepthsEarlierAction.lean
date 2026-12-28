import SquarePeg.PairedDepthsExitBands

/-!
# A negative action and negative outer residual on the same shorter retreat

We hold the two inner marks fixed, and vary the distance outwards.
No angular or differentiability hypothesis on the heights is required.
-/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g F G : ℝ → ℝ} {r x H a b : ℝ}

theorem last_nonnegative_before {J : ℝ → ℝ} (c : Continuous J) (ab : a < b)
    (pa : 0 ≤ J a) (nb : J b < 0) :
    ∃ w ∈ Ico a b, J w = 0 ∧ ∀ z ∈ Ioc w b, J z < 0 := by
  have k : IsCompact (Icc a b ∩ {z | 0 ≤ J z}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const c)
  obtain ⟨w,⟨hw,pw⟩,mx⟩ := k.exists_isMaxOn
    ⟨a,left_mem_Icc.mpr ab.le,pa⟩ continuous_id.continuousOn
  change 0 ≤ J w at pw
  have wb := lt_of_le_of_ne hw.2 (by rintro rfl; exact (not_le.mpr nb) pw)
  have low : ∀ z ∈ Ioc w b, J z < 0 := by
    intro z hz
    by_contra! pos
    exact (not_le.mpr hz.1) (mx (show z ∈ Icc a b ∩ {z | 0 ≤ J z} from
      ⟨⟨hw.1.trans hz.1.le,hz.2⟩,pos⟩))
  refine ⟨w,⟨hw.1,wb⟩,?_,low⟩
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc' wb.le c.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨nb.le,pw⟩)
  rcases hy.1.eq_or_lt with eq|lt
  · exact eq.symm ▸ ey
  exact ((low y ⟨lt,hy.2⟩).ne ey).elim

theorem first_nonnegative_after {J : ℝ → ℝ} (c : Continuous J) (ab : a < b)
    (na : J a < 0) (pb : 0 ≤ J b) :
    ∃ w ∈ Ioc a b, J w = 0 ∧ ∀ z ∈ Ico a w, J z < 0 := by
  obtain ⟨w,hw,ew,low⟩ := last_nonnegative_before
    (J := fun y => J (-y)) (by fun_prop) (neg_lt_neg ab)
    (by simpa using pb) (by simpa using na)
  exact ⟨-w,⟨by linarith [hw.2],by linarith [hw.1]⟩,ew,fun z hz => by
    simpa using low (-z) ⟨by linarith [hz.2],by linarith [hz.1]⟩⟩

private theorem falling_negative {U j : ℝ → ℝ} (d : ∀ z, HasDerivAt U (j z) z)
    (c : Continuous j) (hp : 0 < H) (low : 0 ≤ U 0) (top : U H = 0) (rise : 0 < j H) :
    ∃ u ∈ Ioo 0 H, U u < 0 ∧ j u < 0 := by
  have cu : Continuous U := continuous_iff_continuousAt.mpr fun z => (d z).continuousAt
  obtain ⟨δ,dp,near⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := H)) _ rise
  let v := H - min δ H / 2
  have vp : 0 < v := by unfold v; linarith [min_le_right δ H]
  have vh : v < H := by unfold v; linarith [lt_min dp hp]
  obtain ⟨y,hy,eq⟩ := exists_hasDerivAt_eq_slope U j vh cu.continuousOn (fun z _ => d z)
  have close : dist y H < δ := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hy.2)]
    unfold v at hy
    linarith [hy.1,min_le_left δ H]
  have py := near close
  rw [Real.dist_eq,abs_lt] at py
  have nv : U v < 0 := by
    have i : 0 < j y := by linarith [py.1]
    rw [eq,lt_div_iff₀ (sub_pos.mpr vh)] at i
    linarith
  obtain ⟨w,hw,ew,neg⟩ := last_nonnegative_before cu vp low nv
  obtain ⟨u,hu,eu⟩ := exists_hasDerivAt_eq_slope U j hw.2 cu.continuousOn (fun z _ => d z)
  exact ⟨u,⟨hw.1.trans_lt hu.1,hu.2.trans vh⟩,neg u ⟨hu.1,hu.2.le⟩,by
    rw [eu,div_lt_iff₀ (sub_pos.mpr hw.2)]
    linarith⟩

/-- Action with inner marks r,x and common retreat u. -/
def outwardAction (F G : ℝ → ℝ) (r x u : ℝ) :=
  F (r+u)-F r + (G (x+u)-G x) + ((x-r)^2-u^2)/2

theorem outward_deriv (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (r x u : ℝ) : HasDerivAt (outwardAction F G r x) (f (r+u)+g (x+u)-u) u := by
  have i := hasDerivAt_id' u
  have a := ((e (r+u)).comp u (i.const_add r)).sub_const (F r)
  have b := ((j (x+u)).comp u (i.const_add x)).sub_const (G x)
  convert (a.add b).add (((i.pow 2).const_sub ((x-r)^2)).div_const 2) using 1
  norm_num
  ring

private theorem primitive_rise (hf : InCone f) (e : ∀ z, HasDerivAt F (f z) z)
    {u : ℝ} (up : 0 < u) (r : ℝ) : 0 ≤ F (r+u) - F r := by
  have c : Continuous F := continuous_iff_continuousAt.mpr fun z => (e z).continuousAt
  have lt : r < r+u := by linarith
  obtain ⟨z,_,ez⟩ := exists_hasDerivAt_eq_slope F f lt c.continuousOn (fun y _ => e y)
  have p := nonnegative_height hf z
  rw [ez,le_div_iff₀ (sub_pos.mpr lt)] at p
  simpa using p

theorem earlier_deficit (hf : InCone f) (hg : InCone g) (cf : Continuous f)
    (cg : Continuous g) (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (hp : 0 < H) (gap : H < f (r+H) + g (x+H)) (top : outwardAction F G r x H = 0) :
    ∃ u ∈ Ioo 0 H, |x-r| < u ∧ f (r+u) + g (x+u) < u ∧ outwardAction F G r x u < 0 := by
  obtain ⟨u,hu,neg,low⟩ := falling_negative
    (j := fun z => f (r+z) + g (x+z) - z) (outward_deriv e j r x)
    (by fun_prop) hp (by simp [outwardAction]; positivity) top (sub_pos.mpr gap)
  refine ⟨u,hu,?_,sub_neg.mp low,neg⟩
  by_contra! bad
  have bound := sq_le_sq' (by linarith [hu.1] : -|x-r| ≤ u) bad
  rw [sq_abs] at bound
  unfold outwardAction at neg
  linarith only [bound,neg,primitive_rise hf e hu.1 r,primitive_rise hg j hu.1 x]

end SquarePeg.ArcReturn.PairedDepths
