import SquarePeg.NormalPhase

/-! A small embedded subarc centred at a given point of the curve. -/
namespace SquarePeg.Support
open Set Real
open scoped unitInterval

/-- Every open neighborhood of an anchor contains an embedded arc of the
curve with the anchor strictly between its endpoints. -/
theorem anchor_arc {γ : Circle → ℂ} (hγ : Continuous γ) (inj : Function.Injective γ)
    {Q : ℂ} (hq : Q ∈ Set.range γ) {U : Set ℂ} (op : IsOpen U) (mem : Q ∈ U) :
    ∃ Y : I → ℂ, Continuous Y ∧ Function.Injective Y ∧
      (∀ s, Y s ∈ Set.range γ ∩ U) ∧ ∃ t ∈ Set.Ioo (0:I) 1, Y t = Q := by
  obtain ⟨q,rfl⟩ := hq
  let f : ℝ → ℂ := fun x => γ (q * Circle.exp x)
  have cf : Continuous f := hγ.comp (continuous_const.mul Circle.exp.continuous)
  have f0 : f 0 = γ q := by simp [f]
  have h0 : (0 : ℝ) ∈ (f ⁻¹' U) ∩ Ioo (-π) π :=
    ⟨show f 0 ∈ U by rwa [f0], neg_lt_zero.mpr pi_pos, pi_pos⟩
  obtain ⟨ε,he,hball⟩ := Metric.isOpen_iff.mp
    ((op.preimage cf).inter isOpen_Ioo) 0 h0
  let a : I → ℝ := fun s => ((s : ℝ) - 1/2) * ε
  have ha (s : I) : a s ∈ (f ⁻¹' U) ∩ Ioo (-π) π := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    unfold a
    constructor <;> nlinarith [mul_nonneg s.property.1 he.le,
      mul_nonneg (sub_nonneg.mpr s.property.2) he.le]
  have arg (s : I) : Complex.arg (Circle.exp (a s) : ℂ) = a s :=
    Circle.arg_exp (ha s).2.1 (ha s).2.2.le
  refine ⟨f ∘ a, cf.comp (by unfold a; fun_prop), ?_, ?_, ?_⟩
  · intro s t e
    have eq : Circle.exp (a s) = Circle.exp (a t) :=
      mul_left_cancel (a := q) (inj e)
    have h : a s = a t := by rw [← arg s, eq, arg t]
    exact Subtype.ext (sub_left_inj.mp (mul_right_cancel₀ he.ne' h))
  · exact fun s => ⟨⟨q * Circle.exp (a s), rfl⟩, (ha s).1⟩
  · let t : I := ⟨1/2, by norm_num, by norm_num⟩
    refine ⟨t, ⟨show (0 : ℝ) < 1/2 by norm_num, show (1 : ℝ)/2 < 1 by norm_num⟩, ?_⟩
    simpa [Function.comp, a, t] using f0

end SquarePeg.Support
