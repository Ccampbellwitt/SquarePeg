import SquarePeg.ContactPasting

/-!
# Preserving a connected cover when the perturbation is removed

Use a single limit component for all fibers. Approximate solutions can
have arbitrary branching, and the approximating sets need not be nested.
-/

namespace SquarePeg.Exchange
open Set Filter Topology RelativePhase

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace Y] [T1Space Y]

/-- A compact component of the exact zero set covers the whole base if
arbitrarily accurate approximate solutions admit connected covers. -/
theorem projection_limit (f : X → Y) (hf : Continuous f)
    (g : X → ℝ) (hg : Continuous g) (nn : ∀ x, 0 ≤ g x)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ S : Set X, IsConnected S ∧
      f '' S = univ ∧ ∀ x ∈ S, g x ≤ ε) :
    ∃ T : Set X, IsCompact T ∧ IsConnected T ∧ f '' T = univ ∧ ∀ x ∈ T, g x = 0 := by
  let e := fun n : ℕ => 1 / ((n : ℝ) + 1)
  choose S con full small using fun n => approx (e n) (by unfold e; positivity)
  choose x hx using fun n => (con n).nonempty
  obtain ⟨a,_,φ,hφ,lim⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (x n))
  have lim0 : Tendsto (e ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have ha : g a = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' (hg.continuousAt.tendsto.comp lim) lim0
      (fun n => small _ _ (hx (φ n)))) (nn a)
  let Z := {x | g x = 0}
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp
    (isClosed_eq hg continuous_const).isCompact
  let p : Z := ⟨a,ha⟩
  refine ⟨Subtype.val '' connectedComponent p,
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    eq_univ_of_forall ?_, ?_⟩
  · intro y
    by_contra miss
    have closed : IsClosed (f ⁻¹' {y}) := isClosed_singleton.preimage hf
    obtain ⟨A,hA,hp,hsub⟩ := clopen_neighborhood (x := p)
      (closed.preimage (continuous_subtype_val (p := fun x => x ∈ Z))).isOpen_compl
      (fun q hq eq => miss ⟨q.val,⟨q,hq,rfl⟩,eq⟩)
    obtain ⟨U,V,ho,hv,hU,hV,disj⟩ := normal_separation
      (hA.isClosed.isCompact.image continuous_subtype_val).isClosed
      (((hA.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed).union closed)
      (by
        apply disjoint_left.mpr
        rintro _ ⟨z,hz,rfl⟩ (⟨w,hw,he⟩|eq)
        · exact hw ((Subtype.ext he : w = z).symm ▸ hz)
        · exact hsub hz eq)
    have cover : ∀ᶠ n in atTop, S (φ n) ⊆ U ∪ V := by
      by_cases h : (U ∪ V)ᶜ.Nonempty
      · obtain ⟨b,hb,minb⟩ := (ho.union hv).isClosed_compl.isCompact.exists_isMinOn h
          hg.continuousOn
        have pos : 0 < g b := by
          refine (nn b).lt_of_ne (fun eq => ?_)
          let z : Z := ⟨b,eq.symm⟩
          by_cases hz : z ∈ A
          · exact hb (.inl (hU ⟨z,hz,rfl⟩))
          · exact hb (.inr (hV (.inl ⟨z,hz,rfl⟩)))
        filter_upwards [lim0.eventually (gt_mem_nhds pos)] with n hn
        intro z hz
        by_contra out
        exact not_lt_of_ge (minb out) ((small _ z hz).trans_lt hn)
      · exact Eventually.of_forall fun _ z _ => by_contra fun hz => h ⟨z,hz⟩
    obtain ⟨n,hn,hn'⟩ := (cover.and
      (lim.eventually (ho.mem_nhds (hU ⟨p,hp,rfl⟩)))).exists
    rcases (con _).isPreconnected.subset_or_subset ho hv disj hn with hu|hw
    · obtain ⟨z,hz,eq⟩ := (show y ∈ f '' S (φ n) by rw [full]; trivial)
      exact disjoint_left.mp disj (hu hz) (hV (.inr eq))
    · exact disjoint_left.mp disj hn' (hw (hx _))
  · rintro _ ⟨z,_,rfl⟩
    exact z.property

end SquarePeg.Exchange
