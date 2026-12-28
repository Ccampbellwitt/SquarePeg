import SquarePeg.PairedDepthsDeficit

/-! The two inequalities on the average also hold at one earlier point. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
variable {f g F G : ℝ → ℝ} {T x m u D S : ℝ}

theorem earlier_low_point (hf : InCone f) (hg : InCone g) (tp : 0 < T)
    (cf : Continuous f) (e : ∀ z, HasDerivAt F (f z) z)
    (j : ∀ z, HasDerivAt G (g z) z)
    (mn : 0 ≤ m) (upper : m ≤ g T / T + 1/250)
    (support : ∀ z ∈ Icc 0 T, g T - m*(T-z) ≤ g z)
    (d : armShift f T x D = 0) (out : 0 ≤ axisGap f g T x D)
    (q : endGap f g T x D = 0) (up : 0 < u) (uh : u ≤ T-x)
    (bad : potential F G T (T-u) D ≤ 0) :
    ∃ y ∈ Ico (T-D-u) (T-D), 0 < y ∧
      f y + 23/100*(T-x) < f (T-D) ∧ f y ≤ 251/500*f (T-D) := by
  have a := actual_mean_deficit hf hg tp e j mn upper support d out q up uh bad
  dsimp only at a
  have lt : T-D-u ≤ T-D := by linarith
  obtain ⟨y,hy,least⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr lt) cf.continuousOn
  have bound := affine_minorant e (f y) 0 lt
    (fun z hz => by simpa using least hz)
  have b : f y ≤ (F (T-D) - F (T-D-u))/u :=
    (le_div_iff₀ up).mpr (by linarith only [bound])
  have p := (south_is_real hf hg tp d q.le).2
  have low := lt_of_le_of_lt (add_le_add_right b (23/100*(T-x))) a.2.1
  have ne : y ≠ T-D := by
    intro eq
    rw [eq] at low
    linarith
  exact ⟨y,⟨hy.1,lt_of_le_of_ne hy.2 ne⟩,by linarith [hy.1],low,b.trans a.2.2⟩

/-- A local test allowing very steep slopes in either direction. -/
def HeightTest (f : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ y s : ℝ, 0 < y → y < s → s ≤ L →
    f s - f y ≤ 23/100*(s-y) ∨ 251/500*f s < f y

theorem local_height_cut (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g) (e : ∀ z, HasDerivAt F (f z) z)
    (j : ∀ z, HasDerivAt G (g z) z)
    {L : ℝ} (lp : 0 < L) (test : HeightTest f L)
    (tailConst : ∀ z, L ≤ z → f z = f L)
    (sp : 0 < S) :
    ∃ T ∈ Ioc 0 S, ∀ x D, armShift f T x D = 0 → 0 ≤ axisGap f g T x D →
      endGap f g T x D = 0 → ∀ u ∈ Ioc 0 (T-x), 0 < potential F G T (T-u) D := by
  obtain ⟨T,hT,m,mn,mv,support⟩ := support_with_slack (by norm_num : (0:ℝ) < 1/250)
    hg cg (lt_min sp (hf.2 _ lp).1)
  have tp := hT.1
  have top := le_min_iff.mp hT.2
  refine ⟨T,⟨tp,top.1⟩,?_⟩
  intro x D d out q u hu
  have rp := (south_is_real hf hg tp d q.le).2
  have lt : T-D ≤ L := by
    by_contra! n
    have p := tailConst (T-D) n.le
    unfold armShift at d
    linarith [(hf.2 _ rp).2,hu.1,hu.2,top.2]
  by_contra! bad
  obtain ⟨y,hy,yp,z,w⟩ := earlier_low_point hf hg tp cf e j mn mv support
    d out q hu.1 hu.2 bad
  rcases test y (T-D) yp hy.2 lt with slow|high
  · linarith only [slow,z,hy.1,hu.2]
  · exact (not_lt.mpr w) high

end SquarePeg.ArcReturn.PairedDepths
