import SquarePeg.NestedDistance

/-! Even a moving nonzero direction can be swept from the positive real ray. -/
noncomputable section
namespace SquarePeg.Nested
open Set Exchange
open scoped unitInterval

variable {X : Type*} [MetricSpace X] [ConnectedSpace X]
  {K : Set ℂ} {g : X → ℂ}

variable [CompactSpace X] {w : X → ℂ}

def blend (w : X → ℂ) (v : X × I) : ℂ :=
  1 - ↑(v.2 : ℝ) + ↑(v.2 : ℝ) * w v.1

omit [ConnectedSpace X] [CompactSpace X] in
theorem blend_cont (t : Continuous w) : Continuous (blend w) := by
  have c := Complex.continuous_ofReal.comp (continuous_subtype_val.comp
    (continuous_snd (X := X) (Y := I)))
  exact (continuous_const.sub c).add (c.mul (t.comp continuous_fst))

omit [ConnectedSpace X] [CompactSpace X] [MetricSpace X] in
theorem blend_pos (r : ∀ x, 0 ≤ (w x).re) (v : X × I) :
    0 ≤ (blend w v).re := by
  simp only [blend,Complex.add_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact add_nonneg (sub_nonneg.mpr v.2.property.2) (mul_nonneg v.2.property.1 (r v.1))

omit [ConnectedSpace X] [CompactSpace X] [MetricSpace X] in
theorem blend_ne (r : ∀ x, 0 ≤ (w x).re) (m : ∀ x, w x ≠ 0) (v : X × I) :
    blend w v ≠ 0 := by
  rcases v.2.property.2.eq_or_lt with h|h
  · simpa [blend,h] using m v.1
  intro b
  have z := congrArg Complex.re b
  simp only [blend,Complex.add_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.zero_re] at z
  linarith [mul_nonneg v.2.property.1 (r v.1)]

theorem far (k : IsCompact K) (c : IsConnected K) (h : Continuous g)
    (t : Continuous w) (r : ∀ x, 0 ≤ (w x).re) (m : ∀ x, w x ≠ 0) :
    ∃ N : ℝ, ∀ b : ℝ, N < b → 0 < b →
      ∀ v : X × I, g v.1 + b * blend w v ∉ K := by
  obtain ⟨z,_,q⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set (X × I)).Nonempty) (blend_cont t).norm.continuousOn
  let f := fun p : X × ℂ => ‖p.2 - g p.1‖
  obtain ⟨p,_,u⟩ := (isCompact_univ.prod k).exists_isMaxOn
    (univ_nonempty.prod c.nonempty) (show Continuous f from
      (continuous_snd.sub (h.comp continuous_fst)).norm).continuousOn
  refine ⟨f p / ‖blend w z‖,?_⟩
  intro b e l v j
  have a := (div_lt_iff₀ (norm_pos_iff.mpr (blend_ne r m z))).mp e
  have d := u (mk_mem_prod (mem_univ v.1) j)
  change ‖g v.1 + b * blend w v - g v.1‖ ≤ f p at d
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos l] at d
  exact not_le.mpr (a.trans_le (mul_le_mul_of_nonneg_left (q (mem_univ v)) l.le)) d

end SquarePeg.Nested
