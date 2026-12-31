import Mathlib.Topology.GDelta.MetrizableSpace
import SquarePeg.AcuteSweep

/-! A continuum at the limiting pin. Continuous scalar cuts suffice,
so a family of level curves need not be parametrized coherently.
The application uses a degree argument on polygonal domains to
supply the crossings. -/
noncomputable section
namespace SquarePeg.PinLimit
open Set Filter Topology

variable {X : Type*} [MetricSpace X] {K F : Set X} {z : X}

/-- If every cut keeping the distinguished point away from a closed
outer set meets the compact locus, a single connected part reaches the
outer set. The locus need not be locally connected. -/
theorem continuum (k : IsCompact K) (f : IsClosed F) (p : z ∈ K)
    (cut : ∀ g : X → ℝ, Continuous g → g z = 0 → EqOn g 1 F →
      ∃ x ∈ K, g x ∈ Icc (1/3:ℝ) (2/3)) :
    ∃ S ⊆ K, IsCompact S ∧ IsConnected S ∧ z ∈ S ∧ (S ∩ F).Nonempty := by
  haveI := isCompact_iff_compactSpace.mp k
  let u : K := ⟨z,p⟩
  let j : K → X := Subtype.val
  have cj : Continuous j := continuous_subtype_val
  let S := j '' connectedComponent u
  have ck : IsCompact S := isClosed_connectedComponent.isCompact.image cj
  have su : S ⊆ K := by rintro _ ⟨x,_,rfl⟩; exact x.property
  refine ⟨S,su,ck,isConnected_connectedComponent.image _ cj.continuousOn,
    ⟨u,mem_connectedComponent,rfl⟩,?_⟩
  by_contra h
  have avoid : connectedComponent u ⊆ j ⁻¹' Fᶜ :=
    fun v hv m => h ⟨j v,⟨v,hv,rfl⟩,m⟩
  obtain ⟨V,cv,uz,off⟩ :=
    RelativePhase.clopen_neighborhood (f.isOpen_compl.preimage cj) avoid
  have a : IsClosed (j '' V) := (cv.isClosed.isCompact.image cj).isClosed
  have b : IsClosed (F ∪ j '' Vᶜ) :=
    f.union (cv.compl.isClosed.isCompact.image cj).isClosed
  have d : Disjoint (j '' V) (F ∪ j '' Vᶜ) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ (m|⟨y,hy,e⟩)
    · exact off hx m
    exact hy ((Subtype.ext e : y = x).symm ▸ hx)
  obtain ⟨g,zero,one,_⟩ := exists_continuous_zero_one_of_isClosed a b d
  obtain ⟨x,mx,e,v⟩ := cut g g.continuous (zero ⟨u,uz,rfl⟩)
    (fun _ m => one (Or.inl m))
  let w : K := ⟨x,mx⟩
  by_cases hw : w ∈ V
  · have y : g x = 0 := zero ⟨w,hw,rfl⟩
    linarith
  have y : g x = 1 := one (Or.inr ⟨w,hw,rfl⟩)
  linarith

/-- To get the continuum one can take a limit separately for
each cut. No continuous choice in the size or shape of the test
domain, or uniform convergence of its boundary, is necessary. -/
theorem approximating_cuts {M : Set X} {L : ℕ → Set X}
    (k : IsCompact K) (f : IsClosed F) (p : z ∈ K) (m : IsCompact M)
    (strip : ∀ g : X → ℝ, Continuous g → g z = 0 → EqOn g 1 F →
      ∀ᶠ n in atTop, ∃ x ∈ M, x ∈ L n ∧ g x ∈ Icc (1/3:ℝ) (2/3))
    (lim : ∀ u : ℕ → X, ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ x ∈ M, Tendsto (u ∘ φ) atTop (𝓝 x) →
        (∀ᶠ n in atTop, u n ∈ L n) → x ∈ K) :
    ∃ S ⊆ K, IsCompact S ∧ IsConnected S ∧ z ∈ S ∧ (S ∩ F).Nonempty := by
  classical
  apply continuum k f p
  intro g cg l h
  let T n := {x | x ∈ M ∧ x ∈ L n ∧ g x ∈ Icc (1/3:ℝ) (2/3)}
  have often : ∀ᶠ n in atTop, (T n).Nonempty := strip g cg l h
  obtain ⟨n₀,u₀,mu₀,_⟩ := often.exists
  let u n := if e : (T n).Nonempty then e.choose else u₀
  have sel : ∀ᶠ n in atTop, u n ∈ T n := by
    filter_upwards [often] with n e
    simpa only [u,dif_pos e] using e.choose_spec
  have mu (n) : u n ∈ M := by
    by_cases e : (T n).Nonempty
    · simpa only [u,dif_pos e] using e.choose_spec.1
    simpa only [u,dif_neg e] using mu₀
  obtain ⟨x,mx,φ,hφ,c⟩ := m.tendsto_subseq mu
  refine ⟨x,lim _ _ hφ x mx c (sel.mono fun _ h' => h'.2.1),?_⟩
  apply isClosed_Icc.mem_of_tendsto ((cg.tendsto x).comp c)
  exact hφ.tendsto_atTop.eventually (sel.mono fun _ h' => h'.2.2)

end SquarePeg.PinLimit
end
