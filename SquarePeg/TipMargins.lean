import SquarePeg.TipRecords

/-! # Uniform margins at a straddled parameter

Work in the closed half-size patch. Allow weak order and weak straddling
to get compactness. Every such tuple is either a strict rectangle or is
totally collapsed at the tip.
-/

noncomputable section
namespace SquarePeg.TipMargins
open Set ChartBundle Exchange TipPatch ShortRectangles InvariantFour

variable {γ : ℝ → ℂ} {t r : ℝ}

private abbrev Quad := (ℝ × ℝ) × (ℝ × ℝ)

private def length (γ : ℝ → ℂ) (p : Quad) := ‖γ p.1.2 - γ p.1.1‖

private def locus (γ : ℝ → ℂ) (t r : ℝ) : Set Quad :=
  {p | t-r/2 ≤ p.1.1 ∧ p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ p.2.1 ∧
    p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ t+r/2 ∧ p.1.1 ≤ t ∧ t ≤ p.2.2 ∧
    γ p.1.2 + γ p.2.2 = γ p.1.1 + γ p.2.1 ∧
    imbalance ((γ p.1.1,γ p.1.2),(γ p.2.1,γ p.2.2)) = 0 ∧
    dot ((γ p.1.1,γ p.1.2),(γ p.2.1,γ p.2.2)) ≤ 0}

private theorem compact_locus (D : ChartData γ) (t r : ℝ) :
    IsCompact (locus γ t r) := by
  have cg := D.cont
  have ci : Continuous imbalance := by unfold imbalance firstDiag secondDiag; fun_prop
  have cd : Continuous dot := by unfold dot firstDiag secondDiag; fun_prop
  have closed : IsClosed (locus γ t r) := by
    unfold locus
    simp only [setOf_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le | apply isClosed_eq
    all_goals fun_prop
  let J := Icc (t-r/2) (t+r/2)
  have cj : IsCompact J := isCompact_Icc
  apply ((cj.prod cj).prod (cj.prod cj)).of_isClosed_subset closed
  rintro ⟨⟨a,b⟩,d,c⟩ ⟨ha,hab,hbd,hdc,hc,_⟩
  exact ⟨⟨⟨ha,hab.trans (hbd.trans (hdc.trans hc))⟩,ha.trans hab,hbd.trans (hdc.trans hc)⟩,
    ⟨(ha.trans hab).trans hbd,hdc.trans hc⟩,((ha.trans hab).trans hbd).trans hdc,hc⟩

private theorem mem_locus (hr : 0 < r) (hstr : Straddles γ t r)
    {a b d c : ℝ} (ha : t-r/2 < a) (hc : c < t+r/2) (h : OnArc γ a b d c) :
    ((a,b),(d,c)) ∈ locus γ t r := by
  have ht := hstr a b d c (by linarith) (by linarith) h
  obtain ⟨hab,hbd,hdc,_,hm,hi,hd⟩ := h
  exact ⟨ha.le,hab.le,hbd.le,hdc.le,hc.le,ht.1.le,ht.2.le,hm,hi,hd.le⟩

private theorem classify (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (hr : 0 < r) (hr' : r < 1/4) (hstr : Straddles γ t r)
    {p : Quad} (hp : p ∈ locus γ t r) :
    (length γ p = 0 ∧ p.1.1 = t ∧ p.2.2 = t) ∨
    (0 < length γ p ∧ p.1.1 < t ∧ t < p.2.2) := by
  rcases p with ⟨⟨a,b⟩,d,c⟩
  simp only [locus,mem_setOf_eq] at hp
  obtain ⟨ha,hab,hbd,hdc,hc,hat,htc,hm,hi,hd⟩ := hp
  change (‖γ b - γ a‖ = 0 ∧ a = t ∧ c = t) ∨
    (0 < ‖γ b - γ a‖ ∧ a < t ∧ t < c)
  have hca : c < a+1 := by linarith
  have eqac (e : γ a = γ c) : a = t ∧ c = t := by
    have h := le_of_not_gt (fun h => D.inj a c h hca e)
    constructor <;> linarith
  rcases hab.eq_or_lt with e|e
  · subst b
    have hcd : γ c = γ d := add_left_cancel hm
    have hzero : ‖γ d - γ a‖ ^ 2 ≤ 0 := by
      simp only [dot,firstDiag,secondDiag,hcd] at hd
      rw [Complex.sq_norm,Complex.normSq_apply]
      exact hd
    have heq : γ d = γ a := sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))))
    exact Or.inl ⟨by simp,eqac (heq.symm.trans hcd.symm)⟩
  have hne := D.inj a b e (by linarith)
  have hbd' : b < d := hbd.lt_of_ne (by
    intro he
    have heq : γ a = γ c := by rw [he] at hm; linear_combination -hm
    have ht := eqac heq
    linarith [ht.1,ht.2])
  have hdc' : d < c := hdc.lt_of_ne (by
    intro he
    rw [he] at hm
    exact hne (add_right_cancel hm).symm)
  have hg : Genuine (range γ) ((γ a,γ b),(γ d,γ c)) :=
    ⟨mem_range_self _,mem_range_self _,mem_range_self _,mem_range_self _,
      by dsimp; linear_combination hm,
      D.inj a c (by linarith) hca,D.inj b d hbd' (by linarith)⟩
  have strict := hd.lt_of_ne (fun h => hn (square_of_joint_zero hg h hi))
  exact Or.inr ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm),
    hstr a b d c (by linarith) (by linarith) ⟨e,hbd',hdc',hca,hm,hi,strict⟩⟩

private theorem floor_on {K : Set Quad} (hk : IsCompact K) {f : Quad → ℝ}
    (hf : Continuous f) (hpos : ∀ p ∈ K, 0 < f p) :
    ∃ ε > (0:ℝ), ∀ p ∈ K, ε ≤ f p := by
  by_cases h : K.Nonempty
  · obtain ⟨p,hp,e⟩ := hk.exists_isMinOn h hf.continuousOn
    exact ⟨f p,hpos p hp, isMinOn_iff.mp e⟩
  · exact ⟨1,zero_lt_one,fun p hp => (h ⟨p,hp⟩).elim⟩

theorem big (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (hr : 0 < r) (hr' : r < 1/4) (hstr : Straddles γ t r)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ η > (0:ℝ), ∀ a b d c : ℝ, t-r/2 < a → c < t+r/2 →
      OnArc γ a b d c → δ ≤ ‖γ b - γ a‖ → a < t-η ∧ t+η < c := by
  have cg := D.cont
  have cl : Continuous (length γ) := by unfold length; fun_prop
  have ck := (compact_locus D t r).inter_right (isClosed_le (continuous_const (y := δ)) cl)
  let f := fun p : Quad => min (t-p.1.1) (p.2.2-t)
  have cf : Continuous f := by unfold f; fun_prop
  obtain ⟨ε,he,hfloor⟩ := floor_on ck cf (by
    intro p hp
    rcases classify D hn hr hr' hstr hp.1 with h|h
    · exact ((lt_of_lt_of_le hd hp.2).ne h.1.symm).elim
    · exact lt_min (sub_pos.mpr h.2.1) (sub_pos.mpr h.2.2))
  refine ⟨ε/2,half_pos he,?_⟩
  intro a b d c ha hc h hδ
  have hh : ε ≤ min (t-a) (c-t) :=
    hfloor ((a,b),(d,c)) ⟨mem_locus hr hstr ha hc h,hδ⟩
  constructor <;> linarith [(le_min_iff.mp hh).1,(le_min_iff.mp hh).2]

theorem small (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (hr : 0 < r) (hr' : r < 1/4) (hstr : Straddles γ t r)
    {η : ℝ} (he : 0 < η) :
    ∃ ε > (0:ℝ), ∀ a b d c : ℝ, t-r/2 < a → c < t+r/2 →
      OnArc γ a b d c → ‖γ b - γ a‖ < ε → t-η < a ∧ c < t+η := by
  have cg := D.cont
  have cl : Continuous (length γ) := by unfold length; fun_prop
  let f := fun p : Quad => max (t-p.1.1) (p.2.2-t)
  have cf : Continuous f := by unfold f; fun_prop
  have ck := (compact_locus D t r).inter_right (isClosed_le (continuous_const (y := η)) cf)
  obtain ⟨ε,hε,hfloor⟩ := floor_on ck cl (by
    intro p hp
    rcases classify D hn hr hr' hstr hp.1 with h|h
    · have hm : η ≤ max (t-p.1.1) (p.2.2-t) := hp.2
      rw [h.2.1,h.2.2,sub_self,max_self] at hm
      exact (not_le.mpr he hm).elim
    · exact h.1)
  refine ⟨ε,hε,?_⟩
  intro a b d c ha hc h hε'
  have hh : max (t-a) (c-t) < η := by
    apply lt_of_not_ge
    intro hη
    exact (not_le.mpr hε') (hfloor ((a,b),(d,c)) ⟨mem_locus hr hstr ha hc h,hη⟩)
  constructor <;> linarith [(max_lt_iff.mp hh).1,(max_lt_iff.mp hh).2]

end SquarePeg.TipMargins
end
