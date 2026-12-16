import SquarePeg.HullPeriod
import SquarePeg.HullArc

/-! Support access away from a pair of exceptional tips. -/
namespace SquarePeg.Hull
open Set

def Supports (γ : ℝ → ℂ) (z : ℝ) : Prop :=
  ∃ n : ℂ, n ≠ 0 ∧ ∀ t, proj n (γ t) ≤ proj n (γ z)

theorem Supports.outside {γ : ℝ → ℂ} {z : ℝ} {s : Set ℝ}
    (h : Supports γ z) (b : Behind γ s (γ z)) : False := by
  obtain ⟨n,hn,bound⟩ := h
  obtain ⟨x,_,lt⟩ := b n hn
  exact not_lt_of_ge (bound x) lt

private theorem oriented_normal (X Y p : ℂ) :
    ∃ n : ℂ, n ≠ 0 ∧ proj n X = proj n Y ∧ proj n X ≤ proj n p := by
  obtain ⟨n,hn,eq⟩ : ∃ n : ℂ, n ≠ 0 ∧ proj n X = proj n Y := by
    rcases eq_or_ne X Y with e | e
    · exact ⟨1,one_ne_zero,by rw [e]⟩
    refine ⟨⟨X.im-Y.im,Y.re-X.re⟩,?_,?_⟩
    · intro h
      have a : X.im - Y.im = 0 := congrArg Complex.re h
      have b : Y.re - X.re = 0 := congrArg Complex.im h
      exact e (Complex.ext (sub_eq_zero.mp b).symm (sub_eq_zero.mp a))
    · simp only [proj]
      ring
  rcases le_total (proj n X) (proj n p) with h | h
  · exact ⟨n,hn,eq,h⟩
  have neg (z : ℂ) : proj (-n) z = -proj n z := by simp [proj,add_comm]
  exact ⟨-n,neg_ne_zero.mpr hn,by rw [neg,neg,eq],by rw [neg,neg]; exact neg_le_neg h⟩

theorem supporting {γ : ℝ → ℂ} {p : ℂ} (cg : Continuous γ) (per : Function.Periodic γ 1)
    (hp : Behind γ Set.univ p) (A H : ℝ) :
    ∃ z ∈ Set.Ioo (A-1) A, Supports γ z ∧ γ z ≠ γ H := by
  obtain ⟨n,hn,level,le⟩ := oriented_normal (γ A) (γ H) p
  obtain ⟨w,_,hw⟩ := hp n hn
  obtain ⟨z,hz,mx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show A-1 ≤ A by linarith)) (proj_cont n cg).continuousOn
  have bound (t : ℝ) : proj n (γ t) ≤ proj n (γ z) := by
    have ht : t + (⌊A-t⌋ : ℝ)*1 ∈ Icc (A-1) A := by
      constructor <;> linarith [Int.floor_le (A-t),Int.lt_floor_add_one (A-t)]
    have h : proj n (γ (t + (⌊A-t⌋ : ℝ)*1)) ≤ proj n (γ z) := mx ht
    rwa [per.int_mul ⌊A-t⌋ t] at h
  have lt := le.trans_lt (hw.trans_le (bound w))
  have ne : γ z ≠ γ A := fun e => lt.ne (congrArg (proj n) e.symm)
  refine ⟨z,⟨hz.1.lt_of_ne ?_,hz.2.lt_of_ne ?_⟩,⟨n,hn,bound⟩,?_⟩
  · intro e
    exact ne (by rw [← e,per.sub_eq])
  · exact fun e => ne (congrArg γ e)
  · intro e
    rw [e,← level] at lt
    exact lt_irrefl _ lt

end SquarePeg.Hull
