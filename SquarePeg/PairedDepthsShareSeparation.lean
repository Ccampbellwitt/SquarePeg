import SquarePeg.ArcSeparation
import Mathlib.Topology.Order.Compact

/-!
# Continuous tests on the fibers of a compact set

Think of u as a pair of outer marks and f as an angular share. If
every continuous function of u agrees somewhere with f, separating
the two endpoint fibers by clopen sets forces two points with the
same u and an ordered pair of values of f.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → ℝ} {u : X → Y}
  {A B : Set X}

private theorem fiber_margin (ca : IsCompact A) (cb : IsCompact B)
    (ha : A.Nonempty) (hb : B.Nonempty) (cf : Continuous f) (cu : Continuous u)
    (gap : ∀ x ∈ A, ∀ y ∈ B, u x = u y → f x < f y) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ x ∈ A, ∀ y ∈ B,
      δ ≤ dist (u x) (u y) ∨ δ ≤ f y - f x := by
  let g (p : X × X) := max (dist (u p.1) (u p.2)) (f p.2-f p.1)
  have c : Continuous g := by unfold g; fun_prop
  obtain ⟨⟨x,y⟩,h,lo⟩ := (ca.prod cb).exists_isMinOn (ha.prod hb) c.continuousOn
  have pos : 0 < g (x,y) := by
    by_cases same : u x = u y
    · exact lt_max_of_lt_right (sub_pos.mpr (gap x h.1 y h.2 same))
    exact lt_max_of_lt_left (dist_pos.mpr same)
  refine ⟨min (g (x,y)) 1,⟨lt_min pos zero_lt_one,min_le_right _ _⟩,?_⟩
  intro a aA b bB
  exact le_max_iff.mp ((min_le_left _ _).trans (lo (show (a,b) ∈ A ×ˢ B from ⟨aA,bB⟩)))

theorem fiber_separator (ca : IsCompact A) (cb : IsCompact B)
    (ha : A.Nonempty) (hb : B.Nonempty) (cf : Continuous f) (cu : Continuous u)
    (low : ∀ x ∈ A, f x < 1) (high : ∀ y ∈ B, 0 < f y)
    (gap : ∀ x ∈ A, ∀ y ∈ B, u x = u y → f x < f y) :
    ∃ θ : Y → ℝ, Continuous θ ∧ (∀ z, θ z ∈ Icc 0 1) ∧
      (∀ x ∈ A, f x < θ (u x)) ∧ ∀ y ∈ B, θ (u y) < f y := by
  obtain ⟨δ,⟨dp,ds⟩,far⟩ := fiber_margin ca cb ha hb cf cu gap
  let g := fun (y : Y) (x : X) => f x + δ/2 - (2/δ)*dist (u x) y
  let r := fun y => sSup (g y '' A)
  have c : Continuous r := ca.continuous_sSup (f := g) (by unfold g; fun_prop)
  have maxAt (z : Y) : ∃ x ∈ A, r z = g z x ∧ ∀ y ∈ A, g z y ≤ g z x :=
    ca.exists_sSup_image_eq_and_ge ha (show Continuous (g z) by unfold g; fun_prop).continuousOn
  refine ⟨fun z => min 1 (max 0 (r z)),continuous_const.min (continuous_const.max c),
    fun _ => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩,?_,?_⟩
  · intro x hx
    obtain ⟨a,_,eq,ge⟩ := maxAt (u x)
    apply lt_min (low x hx)
    apply lt_max_of_lt_right
    rw [eq]
    apply lt_of_lt_of_le _ (ge x hx)
    simp [g,dp]
  intro y hy
  obtain ⟨x,hx,eq,_⟩ := maxAt (u y)
  apply min_lt_of_right_lt
  apply max_lt (high y hy)
  rw [eq]
  unfold g
  rcases far x hx y hy with d|d
  · have h := mul_le_mul_of_nonneg_left d (show 0 ≤ 2/δ by positivity)
    rw [div_mul_cancel₀ _ dp.ne'] at h
    linarith only [h,low x hx,high y hy,ds]
  linarith only [d,dp,mul_nonneg (show 0 ≤ 2/δ by positivity)
    (dist_nonneg (x := u x) (y := u y))]

/-- A crossing of f = 0 to f = 1 or two different points in the
same fiber. In the second case, every clopen separator must contain
the first point and exclude the second for some such pair. -/
theorem share_alternative [CompactSpace X] (cf : Continuous f) (cu : Continuous u)
    (rng : ∀ x, f x ∈ Icc 0 1)
    (hit : ∀ θ : Y → ℝ, Continuous θ → (∀ y, θ y ∈ Icc 0 1) → ∃ x, f x = θ (u x)) :
    (∃ K : Set X, IsCompact K ∧ IsConnected K ∧
      (∃ x ∈ K, f x = 0) ∧ ∃ y ∈ K, f y = 1) ∨
    (∃ V : Set X, IsClopen V ∧ {x | f x = 0} ⊆ V ∧ Disjoint V {x | f x = 1} ∧
      ∃ x ∈ V, ∃ y ∈ Vᶜ, u x = u y ∧ f y ≤ f x) := by
  by_cases cont : ∃ K : Set X, IsCompact K ∧ IsConnected K ∧
      (∃ x ∈ K, f x = 0) ∧ ∃ y ∈ K, f y = 1
  · exact Or.inl cont
  have ca : IsClosed {x | f x = 0} := isClosed_eq cf continuous_const
  have cb : IsClosed {x | f x = 1} := isClosed_eq cf continuous_const
  obtain ⟨V,hV,z,o⟩ := (OuterArc.clopen_separation_iff ca cb).mpr (by
    intro x hx
    apply disjoint_left.mpr
    intro y hy fy
    exact cont ⟨connectedComponent x,isClosed_connectedComponent.isCompact,
      isConnected_connectedComponent,⟨x,mem_connectedComponent,hx⟩,y,hy,fy⟩)
  refine Or.inr ⟨V,hV,z,o,?_⟩
  obtain ⟨a,ha⟩ := hit (fun _ => 0) continuous_const (fun _ => ⟨le_rfl,zero_le_one⟩)
  obtain ⟨b,hb⟩ := hit (fun _ => 1) continuous_const (fun _ => ⟨zero_le_one,le_rfl⟩)
  have l (x) (hx : x ∈ V) := (rng x).2.lt_of_ne (fun w => disjoint_left.mp o hx w)
  have h (x) (hx : x ∈ Vᶜ) := (rng x).1.lt_of_ne (fun w => hx (z w.symm))
  by_contra! bad
  obtain ⟨θ,ct,rt,lo,hi⟩ := fiber_separator hV.isClosed.isCompact hV.compl.isClosed.isCompact
    ⟨a,z ha⟩ ⟨b,fun w => disjoint_left.mp o w hb⟩ cf cu l h (by
      intro x hx y hy eq
      exact bad x hx y hy eq)
  obtain ⟨x,eq⟩ := hit θ ct rt
  by_cases mem : x ∈ V
  · exact (lo x mem).ne eq
  exact (hi x mem).ne eq.symm

end SquarePeg.ArcReturn.PairedDepths
end
