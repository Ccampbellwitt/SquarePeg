import SquarePeg.ExteriorFrame

/-! The complementary branches of a support gap, with either parameter orientation. -/

namespace SquarePeg.Support
open Set Real
open scoped unitInterval

private theorem exp_apart {x y : ℝ} (h : x < y) (h' : y < x + 2 * π) :
    Circle.exp x ≠ Circle.exp y := by
  intro eq
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp eq.symm
  have hp : (0 : ℝ) < m := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ 2 * π by positivity)]
  have pos : (0 : ℤ) < m := by exact_mod_cast hp
  have one : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  linarith [mul_le_mul_of_nonneg_right one (show 0 ≤ 2 * π by positivity)]

private theorem ordered_branches {γ : Circle → ℂ} (hγ : Continuous γ)
    (inj : Function.Injective γ) (q : Circle) {x y : ℝ} (hx : 0 < x)
    (hxy : x < y) (hy : y < 2 * π) :
    ∃ A B : I → ℂ, Continuous A ∧ Continuous B ∧ A 0 = γ q ∧ B 0 = γ q ∧
      A 1 = γ (q * Circle.exp x) ∧ B 1 = γ (q * Circle.exp y) ∧
      (∀ s, A s ∈ range γ ∧ B s ∈ range γ) ∧
      (∀ z ∈ Ioo x y, ∀ s, γ (q * Circle.exp z) ≠ A s ∧ γ (q * Circle.exp z) ≠ B s) ∧
      (∀ s t, A s = B t → s = 0 ∧ t = 0) := by
  let a := fun t : I => (t : ℝ) * x
  let b := fun t : I => 2 * π - (t : ℝ) * (2 * π - y)
  have ha (s : I) : 0 ≤ a s ∧ a s ≤ x :=
    ⟨mul_nonneg s.property.1 hx.le, mul_le_of_le_one_left hx.le s.property.2⟩
  have hb (s : I) : y ≤ b s ∧ b s ≤ 2 * π := by
    unfold b
    constructor
    · linarith [mul_le_of_le_one_left (sub_nonneg.mpr hy.le) s.property.2]
    · exact sub_le_self _ (mul_nonneg s.property.1 (sub_nonneg.mpr hy.le))
  refine ⟨fun t => γ (q * Circle.exp (a t)), fun t => γ (q * Circle.exp (b t)),
    hγ.comp (continuous_const.mul (Circle.exp.continuous.comp (show Continuous a by
      unfold a; fun_prop))),
    hγ.comp (continuous_const.mul (Circle.exp.continuous.comp (show Continuous b by
      unfold b; fun_prop))), ?_, ?_, ?_, ?_, fun s => ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩, ?_, ?_⟩
  · simp [a]
  · simp [b, Circle.exp_two_pi]
  · simp [a]
  · simp [b]
  · intro z hz s
    obtain ⟨hz, hz'⟩ := hz
    constructor
    · intro eq
      exact exp_apart ((ha s).2.trans_lt hz) (by linarith [(ha s).1])
        (mul_left_cancel (inj eq.symm))
    · intro eq
      exact exp_apart (hz'.trans_le (hb s).1) (by linarith [(hb s).2])
        (mul_left_cancel (inj eq))
  · intro s t eq
    have same : Circle.exp (a s) = Circle.exp (b t) := mul_left_cancel (inj eq)
    have lim := not_lt.mp (fun lt =>
      exp_apart (((ha s).2.trans_lt hxy).trans_le (hb t).1) lt same)
    have za : a s = 0 := by linarith [(ha s).1, (hb t).2]
    have zb : b t = 2 * π := by linarith [(ha s).1, (hb t).2]
    exact ⟨Subtype.ext ((mul_eq_zero.mp za).resolve_right hx.ne'),
      Subtype.ext ((mul_eq_zero.mp (show (t : ℝ) * (2 * π - y) = 0 from
        sub_eq_self.mp zb)).resolve_right (sub_pos.mpr hy).ne')⟩

theorem Frame.branches {γ : Circle → ℂ} {ρ : ℂ → ℝ} {rev : Bool} {n : Circle}
    {Q : ℂ} {C : I → ℂ} {W : ℝ} (f : Frame γ ρ rev n Q C W)
    (hγ : Continuous γ) (inj : Function.Injective γ) :
    ∃ A B : I → ℂ, Continuous A ∧ Continuous B ∧ A 0 = Q ∧ B 0 = Q ∧
      A 1 = C 0 ∧ B 1 = C 1 ∧ (∀ s, A s ∈ range γ ∧ B s ∈ range γ) ∧
      (∀ t ∈ Ioo (0 : I) 1, ∀ s, C t ≠ A s ∧ C t ≠ B s) ∧
      (∀ s t, A s = B t → s = 0 ∧ t = 0) := by
  obtain ⟨q,hq⟩ := f.anchor
  choose c hc using f.mark
  have cc : Continuous c := by
    apply (hγ.isClosedEmbedding inj).isEmbedding.continuous_iff.mpr
    exact f.cont.congr fun t => (hc t).symm
  have diff (t : I) : q ≠ c t := by
    intro eq
    have lt := f.width t
    rw [← hc t, ← eq, hq, depth_sub, sub_self] at lt
    exact lt_irrefl _ lt
  obtain ⟨d, cd, hd⟩ := chord_gap (q := fun _ => q) continuous_const cc diff
  have val (t : I) : γ (q * Circle.exp (d t)) = C t := by rw [(hd t).2, hc]
  have id : Function.Injective d := by
    intro s t eq
    apply f.inj
    rw [← val s, ← val t, eq]
  rcases cd.strictMono_of_inj_boundedOrder' id with mono | anti
  · obtain ⟨A,B,ca,cb,a,b,a',b',mem,disj,meet⟩ :=
      ordered_branches hγ inj q (hd 0).1.1 (mono zero_lt_one) (hd 1).1.2
    refine ⟨A,B,ca,cb,a.trans hq,b.trans hq,a'.trans (val 0),b'.trans (val 1),mem,?_,meet⟩
    intro t ht s
    rw [← val t]
    exact disj _ ⟨mono ht.1, mono ht.2⟩ s
  · obtain ⟨A,B,ca,cb,a,b,a',b',mem,disj,meet⟩ :=
      ordered_branches hγ inj q (hd 1).1.1 (anti zero_lt_one) (hd 0).1.2
    refine ⟨B,A,cb,ca,b.trans hq,a.trans hq,b'.trans (val 0),a'.trans (val 1),
      fun s => (mem s).symm,?_,fun s t e => (meet t s e.symm).symm⟩
    intro t ht s
    rw [← val t]
    exact (disj _ ⟨anti ht.2, anti ht.1⟩ s).symm

end SquarePeg.Support
