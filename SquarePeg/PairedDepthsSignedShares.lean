import SquarePeg.PairedDepthsShareSeparation

/-! # Comparing a nonvanishing sign with all continuous share tests -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
  {f a : X → ℝ} {u : X → Y}

/-- Either an endpoint share has the opposite sign to the expected
one, or two points at the same projected pair have opposite signs
with the negative class carrying a weakly larger share. -/
theorem signed_share_pair (cf : Continuous f) (ca : Continuous a) (cu : Continuous u)
    (rng : ∀ x, f x ∈ Icc 0 1) (nz : ∀ x, a x ≠ 0)
    (hit : ∀ θ : Y → ℝ, Continuous θ → (∀ y, θ y ∈ Icc 0 1) → ∃ x, f x = θ (u x)) :
    (∃ x, (f x = 0 ∧ 0 < a x) ∨ (f x = 1 ∧ a x < 0)) ∨
      ∃ x y, u x = u y ∧ a x < 0 ∧ 0 < a y ∧ f y ≤ f x := by
  by_cases ends : ∃ x, (f x = 0 ∧ 0 < a x) ∨ (f x = 1 ∧ a x < 0)
  · exact .inl ends
  right
  let A := {x | a x ≤ 0}
  let B := {x | 0 ≤ a x}
  have ka : IsCompact A := (isClosed_le ca continuous_const).isCompact
  have kb : IsCompact B := (isClosed_le continuous_const ca).isCompact
  have na (x) (h : x ∈ A) : a x < 0 := lt_of_le_of_ne h (nz x)
  have pb (x) (h : x ∈ B) : 0 < a x := lt_of_le_of_ne h (nz x).symm
  obtain ⟨l,hl⟩ := hit (fun _ => 0) continuous_const (fun _ => ⟨le_rfl,zero_le_one⟩)
  obtain ⟨r,hr⟩ := hit (fun _ => 1) continuous_const (fun _ => ⟨zero_le_one,le_rfl⟩)
  have ha : A.Nonempty := ⟨l,le_of_not_gt (fun h => ends ⟨l,.inl ⟨hl,h⟩⟩)⟩
  have hb : B.Nonempty := ⟨r,le_of_not_gt (fun h => ends ⟨r,.inr ⟨hr,h⟩⟩)⟩
  have low (x) (h : x ∈ A) := (rng x).2.lt_of_ne (fun k => ends ⟨x,.inr ⟨k,na x h⟩⟩)
  have high (x) (h : x ∈ B) := (rng x).1.lt_of_ne (fun k => ends ⟨x,.inl ⟨k.symm,pb x h⟩⟩)
  by_contra! no
  have gap (x) (hx : x ∈ A) (y) (hy : y ∈ B) (eq : u x = u y) :=
    no x y eq (na x hx) (pb y hy)
  obtain ⟨θ,ct,rt,lo,hi⟩ := fiber_separator ka kb ha hb cf cu low high gap
  obtain ⟨x,eq⟩ := hit θ ct rt
  rcases le_total (a x) 0 with h|h
  · exact (lo x h).ne eq
  exact (hi x h).ne eq.symm

end SquarePeg.ArcReturn.PairedDepths
end
