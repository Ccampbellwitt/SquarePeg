import SquarePeg.TurnLabels

/-! Moving the second vertex towards the first in forward parameter order. -/

noncomputable section
namespace SquarePeg.OrderedDeformation
open Set Real ChartBundle InvariantFour TurnLabels Topology
open scoped unitInterval

variable {γ : ℝ → ℂ}

open Classical in
private def param (γ : ℝ → ℂ) (z : ℂ) : ℝ :=
  if hz : z ∈ range γ then hz.choose else 0

private def shift (γ : ℝ → ℂ) (p : ℂ × ℝ) := γ (param γ p.1 + p.2)

private theorem shift_eval (D : ChartData γ) (a r : ℝ) :
    shift γ (γ a, r) = γ (a+r) := by
  have ha : γ (param γ (γ a)) = γ a := by
    unfold param
    rw [dif_pos (mem_range_self a : γ a ∈ range γ)]
    exact (mem_range_self a : γ a ∈ range γ).choose_spec
  apply D.alpha_injOn (mem_range_self _) (mem_range_self _)
  change D.α (γ (param γ (γ a) + r)) = D.α (γ (a+r))
  rw [D.param, D.param, mul_add, mul_add, Circle.exp_add, Circle.exp_add,
    ← D.param, ← D.param a, ha]

private theorem continuous_shift (D : ChartData γ) :
    ContinuousOn (shift γ) (range γ ×ˢ Icc 0 1) := by
  let S := range γ ×ˢ Icc (0 : ℝ) 1
  let f : I × I → S := fun p => ⟨(γ p.1, (p.2 : ℝ)), mem_range_self _, p.2.property⟩
  have hf : Continuous f := ((D.cont.comp
    (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hs : Function.Surjective f := by
    rintro ⟨⟨z,r⟩,⟨a,ha⟩,hr⟩
    change γ a = z at ha
    subst z
    refine ⟨(⟨Int.fract a, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨r,hr⟩),
      Subtype.ext (Prod.ext ?_ rfl)⟩
    change γ (Int.fract a) = γ a
    rw [Int.fract, show a - (⌊a⌋ : ℝ) = a + (-⌊a⌋ : ℤ) by push_cast; ring,
      D.periodic_int]
  rw [continuousOn_iff_continuous_restrict]
  apply (IsQuotientMap.of_surjective_continuous hs hf).continuous_iff.mpr
  change Continuous (fun p : I × I => shift γ (γ p.1, (p.2 : ℝ)))
  simp_rw [shift_eval D]
  exact D.cont.comp ((continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd))

private def gap (D : ChartData γ) (q : Four) :=
  D.χ q.1.1 q.1.2 - D.χ q.1.2 q.1.1 + 1/2

private theorem continuous_gap (D : ChartData γ) :
    ContinuousOn (gap D) {q | Ordered γ q} := by
  have h₁ : ContinuousOn (fun q : Four => D.χ q.1.1 q.1.2) {q | Ordered γ q} := by
    refine D.χcont.comp (f := fun q : Four => (q.1.1,q.1.2)) (by fun_prop) ?_
    rintro _ ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩
    exact ⟨D.ext_range (mem_range_self _),mem_range_self _,D.inj a b hab (by linarith)⟩
  have h₂ : ContinuousOn (fun q : Four => D.χ q.1.2 q.1.1) {q | Ordered γ q} := by
    refine D.χcont.comp (f := fun q : Four => (q.1.2,q.1.1)) (by fun_prop) ?_
    rintro _ ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩
    exact ⟨D.ext_range (mem_range_self _),mem_range_self _,(D.inj a b hab (by linarith)).symm⟩
  exact (h₁.sub h₂).add continuousOn_const

private def move (D : ChartData γ) (p : I × Four) : Four :=
  ((p.2.1.1, shift γ (p.2.1.1, (1-(p.1 : ℝ)) * gap D p.2)), p.2.2)

private theorem move_eval (D : ChartData γ) (t : I) {a b : ℝ} (d c : ℝ)
    (hab : a < b) (hba : b < a+1) :
    move D (t, ((γ a, γ b), (γ d, γ c))) =
      ((γ a, γ (a+(1-(t : ℝ))*(b-a))), (γ d, γ c)) := by
  simp only [move, gap, D.gap_eq hab hba, shift_eval D]

theorem contract_along (D : ChartData γ) :
    ∃ f : I × Four → Four,
      ContinuousOn f ((Set.univ : Set I) ×ˢ {q | TurnLabels.Ordered γ q}) ∧
      (∀ q, TurnLabels.Ordered γ q → f (0,q)=q) ∧
      (∀ q, TurnLabels.Ordered γ q → f (1,q)=((q.1.1,q.1.1),q.2)) ∧
      (∀ (t : I) {a b : ℝ} (d c : ℝ), a < b → b < a+1 →
        f (t, ((γ a, γ b), (γ d, γ c))) =
          ((γ a, γ (a+(1-(t : ℝ))*(b-a))), (γ d, γ c))) ∧
      ∀ t : I, t ≠ 1 → ∀ q, TurnLabels.Ordered γ q → TurnLabels.Ordered γ (f (t,q)) := by
  refine ⟨move D, ?_, ?_, ?_, fun t _ _ d c => move_eval D t d c, ?_⟩
  · let S := (Set.univ : Set I) ×ˢ {q | Ordered γ q}
    have hg : ContinuousOn (fun p : I × Four => gap D p.2) S :=
      (continuous_gap D).comp continuous_snd.continuousOn (fun _ hp => hp.2)
    have hs : ContinuousOn (fun p : I × Four =>
        shift γ (p.2.1.1, (1-(p.1 : ℝ)) * gap D p.2)) S := by
      refine (continuous_shift D).comp (f := fun p : I × Four =>
        (p.2.1.1, (1-(p.1 : ℝ)) * gap D p.2))
        (ContinuousOn.prodMk (by fun_prop) (ContinuousOn.mul (by fun_prop) hg)) ?_
      rintro ⟨t,_⟩ ⟨-,a,b,d,c,hab,hbd,hdc,hca,rfl⟩
      refine ⟨mem_range_self a, ?_⟩
      simp only [gap, D.gap_eq hab (show b < a+1 by linarith), mem_Icc]
      exact ⟨mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hab.le),
        mul_le_one₀ (by linarith [t.property.1]) (sub_nonneg.mpr hab.le) (by linarith)⟩
    exact (ContinuousOn.prodMk (show ContinuousOn (fun p : I × Four => p.2.1.1) S by
      fun_prop) hs).prodMk (by fun_prop)
  · rintro _ ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩
    rw [move_eval D 0 d c hab (by linarith)]
    simp
  · rintro _ ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩
    rw [move_eval D 1 d c hab (by linarith)]
    simp
  · rintro t ht _ ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩
    rw [move_eval D t d c hab (by linarith)]
    have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => ht (Subtype.ext h))
    exact ⟨a,_,d,c,lt_add_of_pos_right _ (mul_pos (sub_pos.mpr ht') (sub_pos.mpr hab)),
      by nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr hab.le)], hdc,hca,rfl⟩

theorem contract (D : ChartData γ) :
    ∃ f : I × Four → Four,
      ContinuousOn f ((Set.univ : Set I) ×ˢ {q | TurnLabels.Ordered γ q}) ∧
      (∀ q, TurnLabels.Ordered γ q → f (0,q)=q) ∧
      (∀ q, TurnLabels.Ordered γ q → f (1,q)=((q.1.1,q.1.1),q.2)) ∧
      ∀ t : I, t ≠ 1 → ∀ q, TurnLabels.Ordered γ q → TurnLabels.Ordered γ (f (t,q)) := by
  obtain ⟨f,c,h₀,h₁,_,h⟩ := contract_along D
  exact ⟨f,c,h₀,h₁,h⟩

end SquarePeg.OrderedDeformation
end
