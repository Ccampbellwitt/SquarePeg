import SquarePeg.ClipLocal

/-!
# Weak signs on a path force equal endpoint readings

Uniformity in a clopen neighborhood of the supported component
allows using the path before choosing the final localized jump.
-/
noncomputable section
namespace SquarePeg.Run.Window
open Set Filter Topology LocalDegree SidePasting
open scoped unitInterval

variable {r : Plane → ℝ} {j : Plane → ℤ} {p q : Plane} (w : Window r j p q)

theorem weak_path {ξ : w.Z} {x y : w.D} (m : x.val ∉ w.part ξ) (n : y.val ∉ w.part ξ)
    {α : I → Plane} (c : Continuous α) (a : α 0 = x.val) (b : α 1 = y.val)
    (sub : ∀ t, α t ∈ w.D) (sgn : I → Bool)
    (sg : ∀ t, α t ∈ w.part ξ → ∀ᶠ u in 𝓝 t,
      (if sgn t then 0 ≤ r (α u) else r (α u) ≤ 0) ∧
        (α u ∈ w.part ξ → sgn u = sgn t)) :
    Potential.EqualNear (f := w.residual) ξ x y := by
  let f : I → w.D := fun t => ⟨α t,sub t⟩
  have cf : Continuous f := c.subtype_mk _
  let J : Zeros (r ∘ α) → w.Z := fun t => ⟨f t,t.property⟩
  have cj : Continuous J := (cf.comp continuous_subtype_val).subtype_mk _
  have e : α ⁻¹' w.part ξ = Subtype.val '' (J ⁻¹' connectedComponent ξ) := by
    ext t
    constructor
    · rintro ⟨z,hz,g⟩
      have h₀ : (r ∘ α) t = 0 := (congrArg r g.symm).trans z.property
      have eq : J ⟨t,h₀⟩ = z := Subtype.ext (Subtype.ext g.symm)
      exact ⟨⟨t,h₀⟩,show J ⟨t,h₀⟩ ∈ connectedComponent ξ from eq.symm ▸ hz,rfl⟩
    rintro ⟨t,e,rfl⟩
    exact ⟨J t,e,rfl⟩
  obtain ⟨V,v,l,kill⟩ := weak_isolation (w.cont.comp c) cj
    isClosed_connectedComponent.isCompact (fun _ h => (connectedComponent_eq h).symm.subset)
      e sgn sg
  obtain ⟨U,o,t,h⟩ := w.limit_jumps (ξ := ξ)
    (Set.Finite.isClosed (by simp) : IsClosed ({x.val,y.val} : Set Plane))
    (disjoint_left.mpr (by
      intro z hz k
      rcases mem_insert_iff.mp k with h|h
      · exact m (h ▸ hz)
      exact n (mem_singleton_iff.mp h ▸ hz)))
  refine ⟨V ∩ U,v.inter o,⟨l mem_connectedComponent,t⟩,?_⟩
  intro P k
  have a₀ : f 0 = x := Subtype.ext a
  have a₁ : f 1 = y := Subtype.ext b
  rw [← a₀,← a₁]
  let T := P.pull f cf
  suffices g : T.index 0 1 = 0 from sub_eq_zero.mp g
  apply Classical.byContradiction
  intro nz
  have out : ∀ z : Zeros (r ∘ α), z.val ∈ ({0,1} : Set I) → T.jump z = 0 := by
    intro z hz
    apply h P (k.mono inter_subset_right) (J z)
    change α z.val ∈ ({x.val,y.val} : Set Plane)
    rcases mem_insert_iff.mp hz with h|h
    · exact Or.inl (h ▸ a)
    exact Or.inr (mem_singleton_iff.mpr (mem_singleton_iff.mp h ▸ b))
  obtain ⟨W,cw,w₀,w₁,jump,g⟩ := T.witness (w.cont.comp c) nz out
  refine kill W cw w₀ w₁ (fun t ht => ⟨_,jump ⟨t,ht⟩⟩) ?_ g
  intro z m
  have q : T.jump z = 0 := k (J z) (fun a => m a.1)
  rw [jump,q,Int.cast_zero]

end SquarePeg.Run.Window
