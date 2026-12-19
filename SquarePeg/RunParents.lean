import SquarePeg.RunAnchors

/-!
# Diagonal ends of genuine exterior parents

Only the first-coordinate bound on a positive-gap slice is used for
compactness. An actual companion on the same pair and square exclusion
protect every limit there from hitting the sector boundary.
-/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Filter Topology Test Exchange

variable {γ : ℝ → ℂ} {a : Sectors γ} {s : ℝ}

/-- Conditions on an arbitrary projected set of parents in the real strip. -/
structure Projected (a : Sectors γ) (S : Set Plane) : Prop where
  conn : IsPreconnected S
  strip : S ⊆ band 1
  neg : ∀ z ∈ S, r a z < 0
  hit : ∀ z ∈ S, atPair γ Test.G.W z ∈ range γ
  bounded : ∀ t : ℝ, 0 < t → ∃ l u : ℝ, ∀ z ∈ S, z.2 - z.1 = t → z.1 ∈ Icc l u

variable {S : Set Plane} (P : Projected a S) (h : Calibrated a)
  (miss : ¬ HasCenteredSquare (range γ))
include P h miss

theorem Projected.compact_cut {t : ℝ} (ht : 0 < t) (ts : t < s) (s1 : s ≤ 1) :
    ∃ K, IsCompact K ∧ K ⊆ band s ∩ {z | r a z < 0} ∧
      ∀ z ∈ S, z.2 - z.1 = t → z ∈ K := by
  obtain ⟨l,u,bound⟩ := P.bounded t ht
  let f := fun x : ℝ => (x,x+t)
  let W := atPair γ Test.G.W
  let K := (f '' Icc l u ∩ {z | r a z ≤ 0}) ∩ W ⁻¹' range γ
  have c : Continuous f := continuous_id.prodMk (continuous_id.add continuous_const)
  have cr : Continuous (r a) := a.cr.comp (pred_cont h.cont)
  have cw : Continuous W := (Test.G.continuous h.cont).2.2.2
  refine ⟨K,((isCompact_Icc.image c).inter_right (isClosed_le cr continuous_const)).inter_right
    (h.compact.isClosed.preimage cw),?_,?_⟩
  · rintro _ ⟨⟨⟨x,_,rfl⟩,le⟩,hw⟩
    have m : f x ∈ band s := by simpa [band,f] using And.intro ht ts
    have ne := h.ne m.1 (m.2.trans_le s1)
    change r a (f x) ≤ 0 at le
    refine ⟨m,lt_of_le_of_ne le ?_⟩
    intro e
    exact miss (Test.G.square (mem_range_self _) (mem_range_self _) ne
      ((a.boundary _).mp e) hw)
  intro z hz e
  exact ⟨⟨⟨z.1,bound z hz e,Prod.ext rfl (show z.1+t=z.2 by linarith)⟩,
    (P.neg z hz).le⟩,P.hit z hz⟩

theorem Projected.end_on (hs : 0 < s) (s1 : s ≤ 1)
    {z : ℕ → Plane} {x : ℝ} (m : ∀ n, z n ∈ S) (lim : Tendsto z atTop (𝓝 (x,x)))
    {F : Plane → Prop} (f : ∀ᶠ n in atTop, F (z n)) :
    ∃ p ∈ S, F p ∧ Run.Outside (r a) (band s) p x := by
  let G : Plane → ℝ := fun z => z.2 - z.1
  have cg : Continuous G := continuous_snd.sub continuous_fst
  let t := min s (G (z 0)) / 2
  have pos : 0 < G (z 0) := (P.strip (m 0)).1
  have k := lt_min hs pos
  have ht : 0 < t := half_pos k
  have ts : t < s := (half_lt_self k).trans_le (min_le_left ..)
  have tz : t < G (z 0) := (half_lt_self k).trans_le (min_le_right ..)
  obtain ⟨K,ck,ku,cover⟩ := P.compact_cut h miss ht ts s1
  let U := band s ∩ {z | r a z < 0}
  have o : IsOpen U := (band_open _).inter (isOpen_lt (a.cr.comp (pred_cont h.cont)) continuous_const)
  have sub (p) (hp : p ∈ S) (le : G p ≤ t) : p ∈ U :=
    ⟨⟨(P.strip hp).1,le.trans_lt ts⟩,P.neg p hp⟩
  have l : Tendsto (G ∘ z) atTop (𝓝 0) := by
    simpa [G] using (cg.tendsto _).comp lim
  have hit : ∀ᶠ n in atTop, (K ∩ connectedComponentIn U (z n)).Nonempty := by
    filter_upwards [l.eventually (gt_mem_nhds ht)] with n hn
    obtain ⟨p,hp,e,hc⟩ := cut_component o cg P.conn sub (m n) hn (m 0) tz
    exact ⟨p,cover p hp e,hc⟩
  obtain ⟨V,sv,cv,hx,φ,i,v⟩ := anchor o ck ku lim hit
  obtain ⟨n,nv,fn⟩ := (v.and (i.tendsto_atTop.eventually f)).exists
  exact ⟨z (φ n),m _,fn,V,sv.trans inter_subset_left,cv,nv,hx,fun _ e => (sv e).2⟩

theorem Projected.exact {S' : Set Plane} (P' : Projected a S')
    (b : Short a s) {z v : ℕ → Plane} {x y : ℝ}
    (m : ∀ n, z n ∈ S) (l : Tendsto z atTop (𝓝 (x,x)))
    (m' : ∀ n, v n ∈ S') (l' : Tendsto v atTop (𝓝 (y,y)))
    (u : ∀ᶠ n in atTop, 1/2 < Test.G.level a (z n))
    (d : ∀ᶠ n in atTop, Test.G.level a (v n) < 1/2) :
    Family a s := by
  have s1 : s ≤ 1 := b.small.trans (by norm_num)
  obtain ⟨p,_,hp,f⟩ := P.end_on h miss b.size s1 m l
    (F := fun p => 1/2 < Test.G.level a p) u
  obtain ⟨q,_,hq,g⟩ := P'.end_on h miss b.size s1 m' l'
    (F := fun q => Test.G.level a q < 1/2) d
  exact b.family h miss f g hp hq

end SquarePeg.SidePasting.Diagonal
