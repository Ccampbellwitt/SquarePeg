import SquarePeg.NestedEarlier

/-! Extend wall comparisons to one whole connected set of simultaneous matches. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Exchange
open scoped Classical
variable {j o : Test} {K L : Set Plane} {p q : Plane} {b r c s l u : ℝ}

abbrev Choices (K L : Set Plane) := Four K L

theorem persist {S : Set (Choices K L)} (h : Calibrated a)
    (i : Protected j a K) (v : Protected o a L) (pr : Projects S)
    (g : Opposing j o) (n : ¬ Mid j o a K L) (b : Before j o a K L d)
    (u : ∃ x ∈ K, base j x = d)
    (z : Choices K L → L) (c : Continuous z)
    (m : ∀ x ∈ S, base j x.1.val = base o (z x).val) :
    ∀ x ∈ S, Earlier j o a x.1.val (z x).val := by
  let f := fun x : Choices K L => reading j a x.1.val - leg o (z x).val
  have cf : Continuous f :=
    ((continuous_read j h).comp_continuous (continuous_subtype_val.comp continuous_fst)
      (fun x => i.actual x.1.property)).sub ((leg_cont o).comp (continuous_subtype_val.comp c))
  have e (x) (t : x ∈ S) : f x ≠ 0 := fun l =>
    n ⟨_,x.1.property,_,(z x).property,m x t,sub_eq_zero.mp l,
      middle h g (i.actual x.1.property) (v.actual (z x).property) (m x t) (sub_eq_zero.mp l)⟩
  obtain ⟨p,hp,k⟩ := u
  obtain ⟨y,hy⟩ := pr.onto ⟨p,hp⟩
  let q : Choices K L := (⟨p,hp⟩,y)
  have w := b p hp k _ (z q).property ((m q hy).symm.trans k)
  have a := fixed_sign pr.connected cf.continuousOn e
  intro x t
  unfold Earlier at w ⊢
  split at w <;> rename_i d
  · rw [if_pos d]
    exact sub_pos.mp ((a.resolve_left fun l => not_lt.mpr
      (sub_pos.mpr w).le (l q hy)) x t)
  rw [if_neg d]
  exact sub_neg.mp ((a.resolve_right fun l => not_lt.mpr
    (sub_neg.mpr w).le (l q hy)) x t)

end SquarePeg.Nested
