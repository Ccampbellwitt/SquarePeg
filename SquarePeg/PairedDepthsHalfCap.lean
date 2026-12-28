import SquarePeg.PairedDepthsRays

/-! # Covering a parameter cap by two projections of opposite sign -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Localization
open Set
open scoped ComplexConjugate

def nearCoord (e z : Circle) : ℝ := (conj (e : ℂ) * (z : ℂ)).re

theorem nearCoord_cont (e : Circle) : Continuous (nearCoord e) := by
  unfold nearCoord
  fun_prop

theorem nearCoord_le (e z : Circle) : nearCoord e z ≤ 1 := by
  unfold nearCoord
  apply (Complex.re_le_norm _).trans
  simp [norm_mul]

private def side (e z : Circle) : ℝ := (conj (e : ℂ) * (z : ℂ)).im

private theorem unit (e z : Circle) : nearCoord e z ^ 2 + side e z ^ 2 = 1 := by
  unfold nearCoord side
  rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  simp [norm_mul]

private theorem coord_ext {e z w : Circle} (h : nearCoord e z = nearCoord e w)
    (k : side e z = side e w) : z = w := by
  apply Subtype.ext
  exact mul_left_cancel₀ (show conj (e : ℂ) ≠ 0 by simp) (Complex.ext h k)

theorem nearCoord_one (e z : Circle) : nearCoord e z = 1 ↔ z = e := by
  have he : nearCoord e e = 1 := by
    unfold nearCoord
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp
  refine ⟨fun h => coord_ext (h.trans he.symm) ?_, fun h => h ▸ he⟩
  have a := unit e z
  have b := unit e e
  rw [h] at a
  rw [he] at b
  have az : side e z = 0 := by nlinarith
  have bz : side e e = 0 := by nlinarith
  exact az.trans bz.symm

/-- Each projection attains the requested real coordinate. Opposite signs
make the two witnesses distinct, exhausting the fiber of size at most two. -/
theorem covers_level {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {u v : X → Circle} (cu : Continuous u) (cv : Continuous v)
    (disj : ∀ x y, u x ≠ v y) (e z : Circle)
    (far : ∃ x, nearCoord e (u x) ≤ nearCoord e z ∧ nearCoord e (v x) ≤ nearCoord e z)
    (near : ∃ x, nearCoord e z ≤ nearCoord e (u x) ∧ nearCoord e z ≤ nearCoord e (v x)) :
    z ∈ range u ∨ z ∈ range v := by
  obtain ⟨a, ha, ka⟩ := far
  obtain ⟨b, hb, kb⟩ := near
  obtain ⟨x, hx⟩ := intermediate_value_univ a b ((nearCoord_cont e).comp cu)
    (show nearCoord e z ∈ Icc _ _ from ⟨ha,hb⟩)
  obtain ⟨y, hy⟩ := intermediate_value_univ a b ((nearCoord_cont e).comp cv)
    (show nearCoord e z ∈ Icc _ _ from ⟨ka,kb⟩)
  change nearCoord e (u x) = nearCoord e z at hx
  change nearCoord e (v y) = nearCoord e z at hy
  have alt (w : Circle) (hw : nearCoord e w = nearCoord e z) :
      w = z ∨ side e w = -side e z := by
    have h := unit e w
    rw [hw] at h
    have k : side e w ^ 2 = side e z ^ 2 := by linarith [unit e z]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp k).imp_left (coord_ext hw)
  rcases alt _ hx with h | h
  · exact Or.inl ⟨x,h⟩
  rcases alt _ hy with k | k
  · exact Or.inr ⟨y,k⟩
  exact (disj x y (coord_ext (hx.trans hy.symm) (h.trans k.symm))).elim

theorem covers_cap {H : Circle → ℝ} (_ch : Continuous H) {e : Circle} {c b : ℝ}
    (_cp : 0 < c) (_cb : c ≤ b) (_bo : b < 1)
    (_nz : ∀ z, c < nearCoord e z → H z = 0 → z = e)
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] {u v : X → Circle}
    (cu : Continuous u) (cv : Continuous v)
    (signs : ∀ x, 0 < H (u x) ∧ H (v x) < 0)
    (_inside : ∀ x, c < nearCoord e (u x) ∧ c < nearCoord e (v x))
    (far : ∃ x, nearCoord e (u x) ≤ b ∧ nearCoord e (v x) ≤ b)
    (z : Circle) (zb : b < nearCoord e z)
    (near : ∃ x, nearCoord e z ≤ nearCoord e (u x) ∧ nearCoord e z ≤ nearCoord e (v x)) :
    z ∈ range u ∨ z ∈ range v := by
  obtain ⟨a, ha, ka⟩ := far
  refine covers_level cu cv ?_ e z ⟨a, ha.trans zb.le, ka.trans zb.le⟩ near
  intro x y h
  exact ((signs x).1.trans_le (congrArg H h).le).not_le (signs y).2.le

end SquarePeg.ArcReturn.PairedDepths.Localization
end
