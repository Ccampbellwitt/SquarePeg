import SquarePeg.ContactPasting

/-! # An invariant continuum for a fourth-order symmetry

If no component is invariant, clopen separation and alternation
around each orbit give a nonvanishing test changing sign with each
step. This allows components invariant under the *second* step.
-/

namespace SquarePeg.Quarter
open Set

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private theorem choose_sign (r : X → X) (hr : Continuous r)
    (four : ∀ x, r (r (r (r x))) = x)
    (sep : ∀ x, r x ∉ connectedComponent x) :
    ∃ f : X → ℤ, Continuous f ∧ (∀ x, f (r x) = -f x) ∧ ∀ x, f x ≠ 0 := by
  classical
  let P := fun S : Set X => ∃ f : X → ℤ, Continuous f ∧ (∀ x, f (r x) = -f x) ∧
    ∀ x ∈ S, f x ≠ 0
  have h : P univ := by
    apply isCompact_univ.induction_on (p := P)
    · exact ⟨fun _ => 0,continuous_const,fun _ => neg_zero.symm,fun _ h => h.elim⟩
    · rintro S T hst ⟨f,hf,neg,nz⟩
      exact ⟨f,hf,neg,fun x hx => nz x (hst hx)⟩
    · rintro S T ⟨f,hf,nf,zf⟩ ⟨g,hg,ng,zg⟩
      let U := {x | f x = 0}
      have hu : IsClopen U := (isClopen_discrete {0}).preimage hf
      have eq (x : X) : r x ∈ U ↔ x ∈ U := by simp [U,nf]
      refine ⟨U.piecewise g f,Continuous.piecewise (by simp [hu.frontier_eq]) hg hf,?_,?_⟩
      · intro x
        by_cases hx : x ∈ U <;> simp [Set.piecewise,eq,hx,ng,nf]
      · intro x hx
        by_cases hy : x ∈ U
        · rw [Set.piecewise_eq_of_mem _ _ _ hy]
          exact zg x (hx.resolve_left fun z => zf x z hy)
        · rw [Set.piecewise_eq_of_notMem _ _ _ hy]
          exact hy
    · intro x _
      have sep' : r (r (r x)) ∉ connectedComponent x := by
        intro h
        have k := hr.mapsTo_connectedComponent x h
        rw [four] at k
        exact sep x ((connectedComponent_eq k).symm ▸ (show r x ∈ connectedComponent (r x) from mem_connectedComponent))
      have one (y : X) (hy : y ∉ connectedComponent x) :
          ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ y ∉ V := by
        obtain ⟨V,hv,hx,hs⟩ := RelativePhase.clopen_neighborhood (x := x)
          (isClosed_singleton (x := y)).isOpen_compl
          (fun z hz he => hy ((show z = y from he) ▸ hz))
        exact ⟨V,hv,hx,fun h => hs h rfl⟩
      obtain ⟨V,hv,hx,hy⟩ := one _ (sep x)
      obtain ⟨W,hw,hz,ht⟩ := one _ sep'
      let g := (V ∩ W).piecewise (fun _ => (1:ℤ)) (fun _ => 0)
      have hg : Continuous g :=
        Continuous.piecewise (by simp [(hv.inter hw).frontier_eq]) continuous_const continuous_const
      let f := fun z => g z - g (r z) + g (r (r z)) - g (r (r (r z)))
      have hf : Continuous f := ((hg.sub (hg.comp hr)).add (hg.comp (hr.comp hr))).sub
        (hg.comp (hr.comp (hr.comp hr)))
      have nz : f x ≠ 0 := by
        unfold f g
        rw [Set.piecewise_eq_of_mem _ _ _ (show x ∈ V ∩ W from ⟨hx,hz⟩),
          Set.piecewise_eq_of_notMem _ _ _ (show r x ∉ V ∩ W from fun h => hy h.1),
          Set.piecewise_eq_of_notMem _ _ _ (show r (r (r x)) ∉ V ∩ W from fun h => ht h.2)]
        simp only [Set.piecewise]
        split_ifs <;> decide
      refine ⟨{z | f z ≠ 0},mem_nhdsWithin_of_mem_nhds
        ((isClosed_eq hf continuous_const).isOpen_compl.mem_nhds nz),
        f,hf,?_,fun _ h => h⟩
      intro z
      unfold f
      rw [four]
      omega
  obtain ⟨f,hf,neg,nz⟩ := h
  exact ⟨f,hf,neg,fun x => nz x (mem_univ _)⟩

/-- For a closed invariant set, a zero against every alternating
scalar test forces a compact connected invariant subset. -/
theorem invariant_continuum (r : X → X) (hr : Continuous r)
    (four : ∀ x, r (r (r (r x))) = x)
    {A : Set X} (ca : IsClosed A) (stable : ∀ x ∈ A, r x ∈ A)
    (zero : ∀ f : X → ℝ, Continuous f → (∀ x, f (r x) = -f x) → ∃ x ∈ A, f x = 0) :
    ∃ S : Set X, IsCompact S ∧ IsConnected S ∧ S ⊆ A ∧ ∀ x ∈ S, r x ∈ S := by
  letI : CompactSpace A := isCompact_iff_compactSpace.mp ca.isCompact
  let s : A → A := fun x => ⟨r x,stable x x.property⟩
  have hs : Continuous s := (hr.comp continuous_subtype_val).subtype_mk _
  by_cases h : ∃ x, s x ∈ connectedComponent x
  · obtain ⟨x,hx⟩ := h
    refine ⟨Subtype.val '' connectedComponent x,
      isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
      image_subset_range _ _ |>.trans (by rw [Subtype.range_val]),?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨s y, (connectedComponent_eq hx).symm ▸ hs.mapsTo_connectedComponent x hy,rfl⟩
  push_neg at h
  obtain ⟨g,hg,neg,nz⟩ := choose_sign s hs (fun x => Subtype.ext (four x)) h
  let G : C(↥A,ℝ) := ⟨fun x => g x,(continuous_of_discreteTopology (f := fun n : ℤ => (n:ℝ))).comp hg⟩
  obtain ⟨u,hu⟩ := ContinuousMap.exists_restrict_eq ca G
  have eq (x : A) : u x = (g x : ℝ) := DFunLike.congr_fun hu x
  let f := fun z => u z - u (r z) + u (r (r z)) - u (r (r (r z)))
  have hf : Continuous f := ((u.continuous.sub (u.continuous.comp hr)).add
    (u.continuous.comp (hr.comp hr))).sub (u.continuous.comp (hr.comp (hr.comp hr)))
  have alt (z) : f (r z) = -f z := by
    unfold f
    rw [four]
    ring
  obtain ⟨x,hx,e⟩ := zero f hf alt
  let y : A := ⟨x,hx⟩
  change u y - u (s y) + u (s (s y)) - u (s (s (s y))) = 0 at e
  simp only [eq,neg,Int.cast_neg] at e
  exact (nz y (Int.cast_eq_zero.mp (show (g y : ℝ) = 0 by linarith))).elim

end SquarePeg.Quarter
