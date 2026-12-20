import SquarePeg.RunDisk

/-! Rerouting a connected level crossing with finitely many horizontal slices. -/
namespace SquarePeg.Run
open Set Filter Metric
open scoped Topology unitInterval

abbrev Plane := ℝ × ℝ

/-- Away from the specified contacts we allow a closed safe set. Every
remaining point belongs to the level and to one of finitely many rows. -/
def Route (D K : Set Plane) (Q : Plane → ℝ) (d : ℝ) (p q : Plane) : Prop :=
  ∃ S : Set Plane, ∃ F : Set ℝ, IsClosed S ∧ Disjoint S K ∧ F.Finite ∧
    JoinedIn {z ∈ D | z ∈ S ∨ (Q z = d ∧ z.2 ∈ F)} p q

variable {D K L : Set Plane} {Q : Plane → ℝ} {d : ℝ} {p q r : Plane}

theorem Route.symm (h : Route D K Q d p q) : Route D K Q d q p := by
  obtain ⟨S,F,hs,hk,hf,h⟩ := h
  exact ⟨S,F,hs,hk,hf,h.symm⟩

theorem Route.trans (h : Route D K Q d p q) (g : Route D K Q d q r) :
    Route D K Q d p r := by
  obtain ⟨S,F,hs,hk,hf,h⟩ := h
  obtain ⟨T,G,ht,hl,hg,g⟩ := g
  refine ⟨S ∪ T,F ∪ G,hs.union ht,disjoint_union_left.mpr ⟨hk,hl⟩,hf.union hg,
    (JoinedIn.mono h ?_).trans (JoinedIn.mono g ?_)⟩
  · rintro z ⟨hz,hz'⟩
    exact ⟨hz,hz'.imp Or.inl (fun e => ⟨e.1,Or.inl e.2⟩)⟩
  · rintro z ⟨hz,hz'⟩
    exact ⟨hz,hz'.imp Or.inr (fun e => ⟨e.1,Or.inr e.2⟩)⟩

/-- A neighborhood on which the level points can all be joined. -/
def Ready (D K : Set Plane) (Q : Plane → ℝ) (d : ℝ) : Set Plane :=
  {z | ∃ U : Set Plane, IsOpen U ∧ z ∈ U ∧
    ∀ p ∈ U, Q p = d → ∀ q ∈ U, Q q = d → Route D K Q d p q}

theorem open_ready : IsOpen (Ready D K Q d) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨U,ho,hp,h⟩
  exact mem_of_superset (ho.mem_nhds hp) (fun q hq => ⟨U,ho,hq,h⟩)

theorem off_ready (ho : IsOpen D) (hk : IsClosed K)
    (hp : p ∈ D) (hn : p ∉ K) : p ∈ Ready D K Q d := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((ho.inter hk.isOpen_compl).mem_nhds (show p ∈ D ∩ Kᶜ from ⟨hp,hn⟩))
  refine ⟨ball p r,isOpen_ball,mem_ball_self hr,?_⟩
  intro x hx _ y hy _
  refine ⟨closedBall p r, ∅, isClosed_closedBall,
    Set.disjoint_left.mpr (fun z hz => (hsub hz).2),finite_empty,?_⟩
  exact (((convex_ball p r).isPathConnected ⟨x,hx⟩).joinedIn x hx y hy).mono
    fun z hz => ⟨(hsub (ball_subset_closedBall hz)).1,Or.inl (ball_subset_closedBall hz)⟩

private theorem horizontal {U : Set Plane} (hc : Convex ℝ U)
    (hu : U ⊆ D) (hv : ∀ p ∈ U, ∀ q ∈ U, p.2 = q.2 → Q p = Q q)
    (hp : p ∈ U) (hq : q ∈ U) (he : p.2 = q.2) (hd : Q p = d) :
    Route D K Q d p q := by
  let R := {z : Plane | z.2 = p.2}
  have hR : Convex ℝ R := by
    intro x hx y hy a b _ _ ha
    change x.2 = p.2 at hx
    change y.2 = p.2 at hy
    change a*x.2 + b*y.2 = p.2
    rw [hx,hy,← add_mul,ha,one_mul]
  have hx : p ∈ U ∩ R := ⟨hp,rfl⟩
  have hy : q ∈ U ∩ R := ⟨hq,he.symm⟩
  refine ⟨∅,{p.2},isClosed_empty,empty_disjoint _,finite_singleton _,
    (((hc.inter hR).isPathConnected ⟨p,hx⟩).joinedIn p hx q hy).mono ?_⟩
  exact fun z hz => ⟨hu hz.1,Or.inr ⟨(hv z hz.1 p hp hz.2).trans hd,hz.2⟩⟩

/-- Slide to a neighboring ready point at the same height. -/
private theorem slide {U : Set Plane} (ho : IsOpen U) (hc : Convex ℝ U)
    (hu : U ⊆ D) (hv : ∀ p ∈ U, ∀ q ∈ U, p.2 = q.2 → Q p = Q q)
    (hp : p ∈ U) (hq : q ∈ U) (he : p.2 = q.2) (hr : q ∈ Ready D K Q d) :
    p ∈ Ready D K Q d := by
  obtain ⟨V,hv',hq',hj⟩ := hr
  let f : Plane → Plane := fun z => (q.1,z.2)
  have hf : Continuous f := continuous_const.prodMk continuous_snd
  have hfp : f p = q := Prod.ext rfl he
  refine ⟨U ∩ f ⁻¹' (U ∩ V), ho.inter ((ho.inter hv').preimage hf),
    ⟨hp,show f p ∈ U ∩ V by rw [hfp]; exact ⟨hq,hq'⟩⟩,?_⟩
  rintro x ⟨hx,hx',hx''⟩ dx y ⟨hy,hy',hy''⟩ dy
  have h₁ : Q (f x) = d := (hv _ hx' x hx rfl).trans dx
  have h₂ : Q (f y) = d := (hv _ hy' y hy rfl).trans dy
  exact (horizontal hc hu hv hx hx' rfl dx).trans
    ((hj _ hx'' h₁ _ hy'' h₂).trans (horizontal hc hu hv hy' hy rfl h₂))

/-- Slide while an auxiliary length remains above a prescribed
bound. The length only has to be locally nondecreasing from points
of K to neighboring points of K at the same height. -/
theorem ready_above (ho : IsOpen D) (hk : IsClosed K) (cq : Continuous Q)
    {R : Plane → ℝ} {l : ℝ} (cl : Continuous R)
    (hp : p.1 < p.2) (hd : Q p = d) (hl : l ≤ R p)
    (hn : Q (p.2,p.2) = d → l ≤ R (p.2,p.2) → False)
    (dom : ∀ x ∈ Icc p.1 p.2, Q (x,p.2) = d → l ≤ R (x,p.2) → (x,p.2) ∈ D)
    (loc : ∀ q ∈ K, q ∈ D → Q q = d → ∃ f : ℝ → ℝ, ∀ᶠ z in 𝓝 q,
      Q z = f z.2 ∧ (z ∈ K → z.2 = q.2 → R q ≤ R z)) :
    p ∈ Ready D K Q d := by
  let row : ℝ → Plane := fun x => (x,p.2)
  have cr : Continuous row := continuous_id.prodMk continuous_const
  let S := ((Icc p.1 p.2 ∩ {x | Q (row x) = d}) ∩ {x | l ≤ R (row x)}) ∩
    row ⁻¹' (Ready D K Q d)ᶜ
  have hs : IsCompact S := ((isCompact_Icc.inter_right
    (isClosed_eq (cq.comp cr) continuous_const)).inter_right
    (isClosed_le continuous_const (cl.comp cr))).inter_right
      (open_ready.isClosed_compl.preimage cr)
  by_contra h
  have hne : S.Nonempty := ⟨p.1,⟨⟨⟨le_rfl,hp.le⟩,hd⟩,hl⟩,h⟩
  obtain ⟨x,⟨⟨⟨hx,hxd⟩,hxl⟩,hxn⟩,hm⟩ := hs.exists_isMaxOn hne continuous_id.continuousOn
  have hxd' : row x ∈ D := dom x hx hxd hxl
  have hxk : row x ∈ K := by
    by_contra he
    exact hxn (off_ready ho hk hxd' he)
  have hxt : x < p.2 := lt_of_le_of_ne hx.2 (by intro e; subst x; exact hn hxd hxl)
  obtain ⟨f,hf⟩ := loc _ hxk hxd' hxd
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hxd') hf)
  obtain ⟨y,hxy,hy⟩ := exists_between (lt_min hxt (show x < x+r by linarith))
  have hy' : row y ∈ ball (row x) r := by
    change dist (y,p.2) (x,p.2) < r
    rw [Prod.dist_eq]
    simp only [dist_self,Real.dist_eq, max_lt_iff]
    exact ⟨by rw [abs_of_pos (sub_pos.mpr hxy)]; linarith [(lt_min_iff.mp hy).2],hr⟩
  have hx' : row x ∈ ball (row x) r := mem_ball_self hr
  have eq : ∀ a ∈ ball (row x) r, ∀ b ∈ ball (row x) r, a.2 = b.2 → Q a = Q b := by
    intro a ha b hb he
    exact (hsub ha).2.1.trans ((congrArg f he).trans (hsub hb).2.1.symm)
  have hdy := (eq _ hy' _ hx' rfl).trans hxd
  have hready : row y ∈ Ready D K Q d := by
    by_contra bad
    have hyk : row y ∈ K := by
      by_contra hyk
      exact bad (off_ready ho hk (hsub hy').1 hyk)
    have hyl := le_trans (show l ≤ R (row x) from hxl) ((hsub hy').2.2 hyk rfl)
    exact not_le_of_gt hxy (hm (show y ∈ S from
      ⟨⟨⟨⟨hx.1.trans hxy.le,(lt_min_iff.mp hy).1.le⟩,hdy⟩,hyl⟩,bad⟩))
  exact hxn (slide isOpen_ball (convex_ball _ _) (fun _ hz => (hsub hz).1) eq hx' hy' rfl hready)

/-- Maximize the first coordinate of a bad point at the original height.
The horizontal neighborhood at the maximizer makes this impossible. -/
theorem ready_on_row (ho : IsOpen D) (hk : IsClosed K) (cq : Continuous Q)
    (hp : p.1 < p.2) (hd : Q p = d) (hn : Q (p.2,p.2) ≠ d)
    (dom : ∀ x ∈ Icc p.1 p.2, Q (x,p.2) = d → (x,p.2) ∈ D)
    (loc : ∀ q ∈ K, q ∈ D → Q q = d → ∃ f : ℝ → ℝ, ∀ᶠ z in 𝓝 q, Q z = f z.2) :
    p ∈ Ready D K Q d := by
  refine ready_above ho hk cq (R := fun _ => 0) continuous_const hp hd le_rfl
    (fun e _ => hn e) (fun x m e _ => dom x m e) ?_
  intro x m e d
  obtain ⟨f,k⟩ := loc x m e d
  exact ⟨f,k.mono fun _ h => ⟨h,fun _ _ => le_rfl⟩⟩

theorem route_of_ready (hl : IsPreconnected L) (hp : p ∈ L) (hq : q ∈ L)
    (hlev : ∀ z ∈ L, Q z = d) (ready : L ⊆ Ready D K Q d) :
    Route D K Q d p q := by
  classical
  let f (x : Plane) : ℕ := if Route D K Q d p x then 1 else 0
  have cf : ContinuousOn f L := by
    intro z hz
    obtain ⟨U,hu,hm,h⟩ := ready hz
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hm),self_mem_nhdsWithin] with y hy hy'
    have rt := h z hm (hlev z hz) y hy (hlev y hy')
    have iff : Route D K Q d p y ↔ Route D K Q d p z :=
      ⟨fun e => e.trans rt.symm,fun e => e.trans rt⟩
    simp only [f,iff]
  obtain ⟨_,_,h,h'⟩ := ready hp
  have r : Route D K Q d p p := h' p h (hlev p hp) p h (hlev p hp)
  have e := hl.constant cf hq hp
  simpa [f,r] using e

/-- A connected level crossing can be replaced by a path with compact
safe portions and finitely many horizontal portions through the contact set.
Only the rightward slides from the original crossing need to remain in D. -/
theorem reroute (ho : IsOpen D) (hk : IsClosed K) (cq : Continuous Q)
    (hl : IsPreconnected L) (hp : p ∈ L) (hq : q ∈ L)
    (hlev : ∀ z ∈ L, z.1 < z.2 ∧ Q z = d ∧ Q (z.2,z.2) ≠ d)
    (dom : ∀ z ∈ L, ∀ x ∈ Icc z.1 z.2, Q (x,z.2) = d → (x,z.2) ∈ D)
    (loc : ∀ z ∈ K, z ∈ D → Q z = d → ∃ f : ℝ → ℝ, ∀ᶠ w in 𝓝 z, Q w = f w.2) :
    Route D K Q d p q := by
  classical
  have ready (z) (hz : z ∈ L) : z ∈ Ready D K Q d :=
    ready_on_row ho hk cq (hlev z hz).1 (hlev z hz).2.1 (hlev z hz).2.2 (dom z hz) loc
  exact route_of_ready hl hp hq (fun z hz => (hlev z hz).2.1) (fun _ => ready _)

/-- At each encounter with K the path is locally in one fixed horizontal
row on the exact level. The path may contain whole intervals of contacts. -/
theorem Route.path (h : Route D K Q d p q) :
    ∃ α : I → Plane, Continuous α ∧ α 0 = p ∧ α 1 = q ∧ (∀ t, α t ∈ D) ∧
    ∀ t, α t ∈ K → ∀ᶠ u in 𝓝 t, (α u).2 = (α t).2 ∧ Q (α u) = d := by
  obtain ⟨S,F,hs,hk,hf,α,hα⟩ := h
  refine ⟨α,α.continuous,α.source,α.target,fun t => (hα t).1,?_⟩
  intro t ht
  have h₁ : α t ∈ Sᶜ := fun he => Set.disjoint_left.mp hk he ht
  have h₂ : (α t).2 ∈ (F \ {(α t).2})ᶜ := fun he => he.2 rfl
  filter_upwards [α.continuous.continuousAt.eventually (hs.isOpen_compl.mem_nhds h₁),
    α.continuous.snd.continuousAt.eventually
      (hf.diff.isClosed.isOpen_compl.mem_nhds h₂)] with u hu hv
  have e := (hα u).2.resolve_left hu
  exact ⟨by by_contra hne; exact hv ⟨e.2,hne⟩,e.1⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The assignment on a rerouted path is coherent even across plateaux
and nonisolated zeros. The hypotheses concern only the specified contacts
at the chosen level. -/
theorem Route.signed_path (h : Route D K Q d p q)
    {γ : ℝ → E} {ρ : E → ℝ} {F : Plane → E}
    (hc : Continuous γ) (hρ : Continuous ρ) (hf : Continuous F)
    {k : ℝ} (hk : 0 < k)
    (hr : ∀ z ∈ D, dist (F z) (γ z.2) = k * dist (γ z.1) (γ z.2))
    (hm : ∀ z ∈ K, z ∈ D → Q z = d →
      ∃ S, IsCompact S ∧ InjOn γ S ∧ F z ≠ γ z.2 ∧ (∀ᶠ y in 𝓝 (F z), ρ y = 0 → y ∈ γ '' S) ∧
      IsLocalMax (fun x => dist (γ x) (γ z.2)) z.1 ∧
      ∃ g ∈ S, F z = γ g ∧ IsLocalMin (fun x => dist (γ x) (γ z.2)) g) :
    ∃ (α : I → Plane) (sgn : I → Bool), Continuous α ∧ α 0 = p ∧ α 1 = q ∧ (∀ t, α t ∈ D) ∧
      ∀ t, α t ∈ K → ∀ᶠ u in 𝓝 t,
        (if sgn t then 0 ≤ ρ (F (α u)) else ρ (F (α u)) ≤ 0) ∧
        (α u ∈ K → sgn u = sgn t) := by
  classical
  obtain ⟨α,ca,h₀,h₁,hd,horiz⟩ := h.path
  let sgn (u : I) := decide (Inward ρ (γ (α u).2) (F (α u)))
  refine ⟨α,sgn,ca,h₀,h₁,hd,?_⟩
  intro t ht
  obtain ⟨S,hs,hi,hne,hz,ha,g,hg,he,hg'⟩ := hm _ ht (hd t) (horiz t ht).self_of_nhds.2
  have hclear : ∀ᶠ y in 𝓝 (F (α t)),
      dist y (γ (α t).2) < dist (F (α t)) (γ (α t).2) → ρ y ≠ 0 := by
    rw [he] at hz ⊢
    exact inward_clear hc hs hi hg hz hg'
  have hle : ∀ᶠ u in 𝓝 t,
      dist (F (α u)) (γ (α t).2) ≤ dist (F (α t)) (γ (α t).2) := by
    change ∀ᶠ x in 𝓝 (α t).1, dist (γ x) (γ (α t).2) ≤ dist (γ (α t).1) (γ (α t).2) at ha
    filter_upwards [horiz t ht, ca.fst.continuousAt.eventually ha] with u hu hu'
    have e := hr _ (hd u)
    rw [hu.1] at e
    rw [e,hr _ (hd t)]
    exact mul_le_mul_of_nonneg_left hu' hk.le
  have ct := (hf.comp ca).continuousAt (x := t)
  have hv := ct.eventually (inward_stable hρ hne hclear)
  have hw : ∀ᶠ u in 𝓝 t, sgn u = sgn t := by
    filter_upwards [horiz t ht, hv, hle] with u hu hu' hl
    have hi' := hu' hl
    simp only [Function.comp_apply] at hi'
    simp only [sgn,hu.1,hi']
  by_cases hh : Inward ρ (γ (α t).2) (F (α t))
  · filter_upwards [hw, hle, ct.eventually hh] with u hu hl hu'
    exact ⟨by simpa [sgn,hh] using hu' hl,fun _ => hu⟩
  · have hn := (disk_sign hρ hne hclear).resolve_left hh
    filter_upwards [hw, hle, ct.eventually hn] with u hu hl hu'
    exact ⟨by simpa [sgn,hh] using hu' hl,fun _ => hu⟩

end SquarePeg.Run
