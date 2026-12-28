import SquarePeg.PairedDepthsRectangle
import SquarePeg.MirrorVector

/-!
# Signed south crossings of a continuous argument

Rotate by a quarter turn clockwise to put south at the principal
argument cut. On sufficiently short edges, a jump on the left is
the only correction. This includes endpoints lying on the cut.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Real Grid Metric AlignedIncidence
open scoped unitInterval

variable {z w : ℂ}

theorem right_half_delta (hz : 0 < z.re) (hw : 0 < w.re) :
    delta z w = Complex.arg w - Complex.arg z := by
  have a := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have b := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  exact delta_from_arg ⟨by linarith only [a.2,b.1],by linarith only [a.1,b.2]⟩

theorem left_correction (h : z.re < 0) :
    Complex.arg (-z) + π = Complex.arg z + jump z.im := by
  rcases lt_or_ge z.im 0 with neg|pos
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg neg,jump,if_pos neg]
    ring
  have e : Complex.arg (-z) = Complex.arg z - π :=
    Complex.arg_neg_eq_arg_sub_pi_iff.mpr (pos.eq_or_lt.elim
      (fun e => Or.inr ⟨e.symm,h⟩) Or.inl)
  rw [e,jump,if_neg (not_lt.mpr pos)]
  ring

def southCount (v : I → ℂ) (φ : I → ℝ) (s : I) := φ s - Complex.arg (v s)

theorem short_edge_orders {v : I → ℂ} (cv : Continuous v) (nz : ∀ t, v t ≠ 0) :
    ∃ d > (0:ℝ), ∀ a b : I, dist a b < d →
      ((v a).re < 0 ∧ (v b).re < 0) ∨ (0 < (v a).re ∧ 0 < (v b).re) ∨
      ((v a).im < 0 ∧ (v b).im < 0) ∨ (0 < (v a).im ∧ 0 < (v b).im) := by
  let good := fun U : Set I => (∀ t ∈ U, (v t).re < 0) ∨ (∀ t ∈ U, 0 < (v t).re) ∨
    (∀ t ∈ U, (v t).im < 0) ∨ (∀ t ∈ U, 0 < (v t).im)
  let C := {U | IsOpen U ∧ good U}
  have cover : (univ : Set I) ⊆ ⋃₀ C := by
    intro x _
    rcases lt_trichotomy (v x).re 0 with h|e|h
    · exact mem_sUnion.mpr ⟨_,⟨isOpen_lt (Complex.continuous_re.comp cv) (continuous_const (y := (0:ℝ))),Or.inl (fun _ ht => ht)⟩,h⟩
    · rcases lt_or_gt_of_ne (show (v x).im ≠ 0 from fun he =>
        nz _ (Complex.ext e he)) with l|r
      · exact mem_sUnion.mpr ⟨_,⟨isOpen_lt (Complex.continuous_im.comp cv) (continuous_const (y := (0:ℝ))),
          .inr (.inr (.inl (fun _ ht => ht)))⟩,l⟩
      exact mem_sUnion.mpr ⟨_,⟨isOpen_lt (continuous_const (y := (0:ℝ))) (Complex.continuous_im.comp cv),
        .inr (.inr (.inr (fun _ ht => ht)))⟩,r⟩
    exact mem_sUnion.mpr ⟨_,⟨isOpen_lt (continuous_const (y := (0:ℝ))) (Complex.continuous_re.comp cv),
      .inr (.inl (fun _ ht => ht))⟩,h⟩
  obtain ⟨d,dp,sub⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ
    (fun _ hU => hU.1) cover
  refine ⟨d,dp,?_⟩
  intro a b dab
  obtain ⟨U,hU,inU⟩ := sub b (mem_univ _)
  have ha := inU (mem_ball.mpr dab)
  have hb := inU (mem_ball_self dp)
  rcases hU.2 with e|e|e|e
  · exact .inl ⟨e _ ha,e _ hb⟩
  · exact .inr (.inl ⟨e _ ha,e _ hb⟩)
  · exact .inr (.inr (.inl ⟨e _ ha,e _ hb⟩))
  exact .inr (.inr (.inr ⟨e _ ha,e _ hb⟩))

theorem south_increment {v : I → ℂ} {φ : I → ℝ}
    (cv : Continuous v) (nz : ∀ t, v t ≠ 0)
    (cφ : Continuous φ) (lift : ∀ t, Circle.exp (φ t) = bearing (v t)) :
    ∃ d > (0:ℝ), ∀ a b : I, dist a b < d →
      (if (v a).re < 0 then (1:ℝ) else 0) * (jump (v a).im - jump (v b).im) =
      southCount v φ a - southCount v φ b := by
  obtain ⟨e,ep,edge⟩ := short_edge_orders cv nz
  obtain ⟨f,fp,orig⟩ := delta_lift cφ lift
  have opposite (t) : Circle.exp (Complex.arg (-1) + φ t) = bearing (-v t) := by
    rw [Circle.exp_add,lift]
    change bearing (-1) * bearing (v t) = _
    rw [← Mirror.bearing_mul (by simp) (nz t),neg_one_mul]
  obtain ⟨g,gp,opp⟩ := delta_lift (continuous_const.add cφ) opposite
  refine ⟨min e (min f g),lt_min ep (lt_min fp gp),?_⟩
  intro a b hab
  obtain ⟨le,lf,lg⟩ := (show dist a b < e ∧ dist a b < f ∧ dist a b < g by
    simpa only [lt_min_iff] using hab)
  have eq := orig a b lf
  unfold southCount
  rcases edge a b le with h|h|h|h
  · have q := opp a b lg
    rw [right_half_delta (by simpa using h.1) (by simpa using h.2)] at q
    rw [if_pos h.1,one_mul]
    linarith only [left_correction h.1,left_correction h.2,q]
  · rw [right_half_delta h.1 h.2] at eq
    rw [if_neg (not_lt.mpr h.1.le),zero_mul]
    linarith only [eq]
  · rw [same_half_delta (Or.inl h)] at eq
    rw [jump,if_pos h.1,jump,if_pos h.2,sub_self,mul_zero]
    linarith only [eq]
  rw [same_half_delta (Or.inr h)] at eq
  rw [jump,if_neg (not_lt.mpr h.1.le),jump,if_neg (not_lt.mpr h.2.le),sub_self,mul_zero]
  linarith only [eq]

theorem south_count_at {v : I → ℂ} {φ : I → ℝ} {a : I} {k : ℤ}
    (lift : Circle.exp (φ a) = bearing (v a))
    (h : φ a - (k:ℝ)*(2*π) ∈ Ioc (-π) π) :
    southCount v φ a = (k:ℝ)*(2*π) := by
  have e : Circle.exp (φ a - (k:ℝ)*(2*π)) = bearing (v a) := by
    rw [Circle.exp_sub,lift,Circle.exp_eq_one.mpr ⟨k,rfl⟩,div_one]
  have p : Complex.arg ((bearing (v a) : Circle) : ℂ) = Complex.arg (v a) :=
    Circle.arg_exp (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
  rw [← e,Circle.arg_exp h.1 h.2] at p
  unfold southCount
  linarith only [p]

end SquarePeg.ArcReturn.PairedDepths
end
