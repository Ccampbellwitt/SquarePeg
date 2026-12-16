import SquarePeg.ExchangeChord
import SquarePeg.RootProjection
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Prescribing one exact exchange carrier

Keep the zero locus equal to the chosen carrier, even if the length
level has many other components. Chords in the two end components
are assigned strict opposite signs. These signs detect every limit
common to the two components and give simultaneous K partners.
-/

noncomputable section
namespace SquarePeg.Exchange
open Set Metric
open scoped unitInterval

/-- Use a local argument after rotation, with a projection onto the
closed height interval. This includes the two end circles. -/
theorem band_locally_connected : LocallyConnectedSpace Band := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro p U hU
  let f : ℝ × ℝ → Band := fun x =>
    (projIcc 0 1 zero_le_one x.1,Circle.exp x.2 * p.2)
  let g : Band → ℝ × ℝ := fun x => (x.1.val, (↑(x.2 / p.2) : ℂ).arg)
  have fg (x) : f (g x) = x := by
    dsimp only [f,g]
    rw [projIcc_val,Circle.exp_arg,div_mul_cancel]
  have hf : Continuous f := (continuous_projIcc.comp continuous_fst).prodMk
    ((Circle.exp.continuous.comp continuous_snd).mul continuous_const)
  have hg : ContinuousAt g p := by
    have co : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    have hv : Continuous (fun x : Band => (↑(x.2 / p.2) : ℂ)) :=
      co.comp (continuous_snd.div' continuous_const)
    have hp : (↑(p.2 / p.2) : ℂ) ∈ Complex.slitPlane := by
      rw [div_self',Circle.coe_one]
      exact Complex.one_mem_slitPlane
    exact (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk_nhds
      (ContinuousAt.comp' (f := fun x : Band => (↑(x.2 / p.2) : ℂ)) (x := p)
        (Complex.continuousAt_arg hp) hv.continuousAt)
  obtain ⟨V,hv,cv,sub⟩ :=
    locallyConnectedSpace_iff_connected_subsets.mp
      (inferInstance : LocallyConnectedSpace (ℝ × ℝ)) (g p) (f ⁻¹' U)
        (hf.continuousAt.preimage_mem_nhds (by rwa [fg]))
  refine ⟨f '' V,Filter.mem_of_superset (hg.preimage_mem_nhds hv) ?_,
    cv.image f hf.continuousOn,image_subset_iff.mpr sub⟩
  exact fun x hx => ⟨g x,hx,fg x⟩

/-- The component containing a distinguished point of an end circle. -/
def chamber (K : Set Band) (t : I) := connectedComponentIn Kᶜ (t,1)

theorem chamber_mem {K : Set Band} {t : I} (h : ∀ z, (t,z) ∉ K)
    (z : Circle) : (t,z) ∈ chamber K t := by
  haveI : ConnectedSpace Circle :=
    Function.Surjective.connectedSpace (f := Circle.exp)
      (fun w => ⟨_,Circle.exp_arg w⟩) Circle.exp.continuous
  have hc : IsConnected (range fun w : Circle => ((t,w) : Band)) :=
    isConnected_range (continuous_const.prodMk continuous_id)
  exact hc.isPreconnected.subset_connectedComponentIn (mem_range_self 1)
    (show _ ⊆ Kᶜ by rintro _ ⟨w,rfl⟩; exact h w) (mem_range_self z)

theorem separates_chambers {K : Set Band} (hk : Carrier K)
    (ho : ∀ z, (0,z) ∉ K) (ht : ∀ z, (1,z) ∉ K) :
    Disjoint (chamber K 0) (chamber K 1) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hc : IsConnected (chamber K 0) := ⟨⟨p,hp⟩,isPreconnected_connectedComponentIn⟩
  have te : (1,1) ∈ chamber K 0 := by
    unfold chamber at *
    rw [connectedComponentIn_eq hp,← connectedComponentIn_eq hq]
    exact mem_connectedComponentIn (ht 1)
  obtain ⟨q,hq',hk'⟩ := sweep_meets_carrier hk ho hc (chamber_mem ho 1) te
  exact connectedComponentIn_subset _ _ hq' hk'

/-- Signed distance vanishes precisely at K and separates the ends.
The sign on any extra component is chosen positive. -/
theorem carrier_cut {K : Set Band} (hk : Carrier K)
    (ho : ∀ z, (0,z) ∉ K) (ht : ∀ z, (1,z) ∉ K) :
    ∃ f : Band → ℝ, Continuous f ∧ (∀ p, f p = 0 ↔ p ∈ K) ∧
      (∀ p ∈ chamber K 0, f p < 0) ∧ (∀ p ∈ chamber K 1, 0 < f p) := by
  classical
  letI : LocallyConnectedSpace Band := band_locally_connected
  let U := chamber K 0
  have op : IsOpen U := hk.1.isClosed.isOpen_compl.connectedComponentIn
  have fr : frontier U ⊆ K := by
    rw [op.frontier_eq]
    rintro p ⟨hp,hp'⟩
    by_contra hn
    have h : p ∈ Kᶜ := hn
    obtain ⟨q,hq,hq'⟩ := mem_closure_iff_nhds.mp hp _
      (hk.1.isClosed.isOpen_compl.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn h))
    apply hp'
    unfold U chamber at *
    rw [connectedComponentIn_eq hq',← connectedComponentIn_eq hq]
    exact mem_connectedComponentIn h
  have pos (p) (hp : p ∉ K) : 0 < infDist p K :=
    (infDist_pos_iff_notMem_closure hk.2.1.nonempty).mp (by rwa [hk.1.isClosed.closure_eq])
  let f := fun p => if p ∈ U then -infDist p K else infDist p K
  refine ⟨f,Continuous.if ?_ (continuous_infDist_pt K).neg (continuous_infDist_pt K),?_,?_,?_⟩
  · intro p hp
    simp [infDist_zero_of_mem (fr hp)]
  · intro p
    by_cases h : p ∈ K
    · simp [f,h,infDist_zero_of_mem h]
    · by_cases hh : p ∈ U <;> simp [f,hh,h,(pos p h).ne']
  · intro p hp
    rw [show f p = -infDist p K from if_pos hp]
    exact neg_neg_of_pos (pos p (connectedComponentIn_subset _ _ hp))
  · intro p hp
    have hn : p ∉ U := fun h => disjoint_left.mp (separates_chambers hk ho ht) h hp
    rw [show f p = infDist p K from if_neg hn]
    exact pos p (connectedComponentIn_subset _ _ hp)

/-- A continuous family of arcs across the end components has a
connected choice of carrier hits over every base point. Each hit is
strictly internal. This does not assert a continuous section. -/
theorem carrier_partners {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    {K : Set Band} (hk : Carrier K) (ho : ∀ z, (0,z) ∉ K) (ht : ∀ z, (1,z) ∉ K)
    {g : X × I → Band} (hg : Continuous g)
    (h0 : ∀ x, g (x,0) ∈ chamber K 0) (h1 : ∀ x, g (x,1) ∈ chamber K 1) :
    ∃ S : Set (X × I), IsCompact S ∧ IsConnected S ∧
      (∀ p ∈ S, 0 < p.2 ∧ p.2 < 1 ∧ g p ∈ K) ∧
      ∀ x, ∃ t, (x,t) ∈ S := by
  obtain ⟨f,hf,zero,lo,hi⟩ := carrier_cut hk ho ht
  obtain ⟨S,hS,cS,hg',sur⟩ := continuum_projection (f ∘ g) (hf.comp hg) 0 1
    (fun x => lo _ (h0 x)) (fun x => hi _ (h1 x))
  refine ⟨S,hS,cS,?_,sur⟩
  rintro ⟨x,t⟩ hp
  have mem := (zero _).mp (hg' (x,t) hp)
  have hn : t ≠ 0 := by
    intro h
    subst t
    exact connectedComponentIn_subset _ _ (h0 x) mem
  have hn' : t ≠ 1 := by
    intro h
    subst t
    exact connectedComponentIn_subset _ _ (h1 x) mem
  exact ⟨lt_of_le_of_ne bot_le hn.symm,lt_of_le_of_ne le_top hn',mem⟩

/-- If a chord is approachable from *both* end components of the
strict sublevel, it lies in every exact carrier at that level.
The converse is not assumed. -/
theorem common_limit {D : Band → ℝ} {e : ℝ} (pos : 0 < e)
    (bottom : ∀ z, D (0,z) = 0) (top : ∀ z, D (1,z) = 0)
    {p : Band} (hp : p ∈ closure (connectedComponentIn {q | D q < e} (0,1)))
    (hq : p ∈ closure (connectedComponentIn {q | D q < e} (1,1)))
    {K : Set Band} (hk : Carrier K) (lev : ∀ q ∈ K, D q = e) : p ∈ K := by
  have sub : {q | D q < e} ⊆ Kᶜ := by
    intro q h k
    exact (show D q < e from h).ne (lev q k)
  have incl (t : I) (ht : D (t,1) = 0) :
      connectedComponentIn {q | D q < e} (t,1) ⊆ chamber K t :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show (t,(1 : Circle)) ∈ {q : Band | D q < e} from
        ht.trans_lt pos)) ((connectedComponentIn_subset _ _).trans sub)
  obtain ⟨f,hf,zero,lo,hi⟩ := carrier_cut hk
    (fun z => sub (show (0,z) ∈ {q | D q < e} from (bottom z).trans_lt pos))
    (fun z => sub (show (1,z) ∈ {q | D q < e} from (top z).trans_lt pos))
  refine (zero _).mp (le_antisymm ?_ ?_)
  · exact closure_minimal (s := connectedComponentIn {q | D q < e} (0,1))
      (fun q h => (lo q (incl 0 (bottom 1) h)).le) (isClosed_le hf continuous_const) hp
  · exact closure_minimal (s := connectedComponentIn {q | D q < e} (1,1))
      (fun q h => (hi q (incl 1 (top 1) h)).le) (isClosed_le continuous_const hf) hq

end SquarePeg.Exchange
