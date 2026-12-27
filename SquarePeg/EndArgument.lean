import SquarePeg.OrderedDeformation

/-!
# Transporting an argument from a positive end of a homotopy

The complex values are defined and nonzero up to but excluding
time one. Only their real parts need a continuous extension there.
Compactness gives a single time before one with positive real part,
so we can pull the principal argument back from that time.
-/

noncomputable section
namespace SquarePeg.EndArgument
open Set Real InvariantFour Mirror AlignedIncidence TurnLabels ChartBundle
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X]

private theorem positive_time [CompactSpace X] {a : X × I → ℝ}
    (ca : Continuous a) (pos : ∀ x, 0 < a (x,1)) :
    ∃ t : I, t < 1 ∧ ∀ x, 0 < a (x,t) := by
  let K := {p | a p ≤ 0}
  have ck : IsCompact K := (isClosed_le ca continuous_const).isCompact
  by_cases h : K.Nonempty
  · obtain ⟨⟨x,u⟩,hu,hmax⟩ := ck.exists_isMaxOn h continuous_snd.continuousOn
    have ne : u ≠ 1 := by
      rintro rfl
      exact (not_le.mpr (pos x)) hu
    obtain ⟨t,ht,hl⟩ := exists_between (lt_of_le_of_ne (show u ≤ 1 from u.2.2) ne)
    refine ⟨t,hl,fun y => lt_of_not_ge ?_⟩
    intro hy
    exact (not_le.mpr ht) (hmax (show (y,t) ∈ K from hy))
  · exact ⟨0,zero_lt_one,fun x => lt_of_not_ge (fun hx => h ⟨(x,0),hx⟩)⟩

theorem argument [CompactSpace X] (a : X × I → ℝ) (ca : Continuous a)
    (pos : ∀ x, 0 < a (x,1)) {f : X × I → ℂ}
    (cf : ContinuousOn f {p | p.2 ≠ 1})
    (ne : ∀ p : X × I, p.2 ≠ 1 → f p ≠ 0)
    (re : ∀ p : X × I, p.2 ≠ 1 → (f p).re = a p) :
    ∃ l : X → ℝ, Continuous l ∧ ∀ x, Circle.exp (l x) = bearing (f (x,0)) := by
  obtain ⟨t,ht,hs⟩ := positive_time ca pos
  let j := fun p : X × I => (p.1,t*p.2)
  have cj : Continuous j := continuous_fst.prodMk
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hj (p : X × I) : (j p).2 ≠ 1 :=
    (show (t*p.2 : I) < 1 from lt_of_le_of_lt
      (show (t:ℝ) * p.2 ≤ (t:ℝ) from mul_le_of_le_one_right t.2.1 p.2.2.2) ht).ne
  let v := f ∘ j
  have cv : Continuous v := cf.comp_continuous cj hj
  have nv (p : X × I) : v p ≠ 0 := ne _ (hj p)
  have hp (x : X) : 0 < (v (x,1)).re := by
    rw [show v (x,1) = f (j (x,1)) from rfl,re _ (hj _)]
    simpa only [j,mul_one] using hs x
  have ce : Continuous (fun x => Complex.arg (v (x,1))) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (hp x)))).comp
      (f := fun y => v (y,1)) (cv.comp (continuous_id.prodMk continuous_const)).continuousAt
  refine ⟨fun x => Complex.arg (v (x,1)) - change (fun s => v (x,s)),
    ce.sub (change_cont cv nv),fun x => ?_⟩
  have hc : Clear (fun s : I => v (x,s)) :=
    ⟨cv.comp (continuous_const.prodMk continuous_id),fun s => nv _⟩
  rw [Circle.exp_sub,hc.exp]
  change bearing (v (x,1)) / (bearing (v (x,1)) / bearing (v (x,0))) = _
  rw [div_div_cancel]
  simp only [v,Function.comp_apply,j,mul_zero]

end SquarePeg.EndArgument
end
