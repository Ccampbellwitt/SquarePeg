import SquarePeg.PairedDepthsStationaryInterval
import SquarePeg.PairedDepthsFixedShift

/-!
# Continuing both gap equations near an exact action exit

The larger of the two outer-gap roots at the original inner marks
gives a lower bound on both outer marks of the continued family.
The outer lift forces a single strict sign of the left change there.
A separate criterion gives a square if one can continue between two
opposite height bounds over a connected family of windows.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g F G : ℝ → ℝ} {L T r x u : ℝ} {C : Set DepthTriple}

theorem StationaryInterval.sign (z : StationaryInterval f g r x u C)
    (w : CornerLift (outerVector f g) L) (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (small : 3 * max r x ≤ L) :
    (∀ p ∈ C, leftChange f p.1 p.2.1 p.2.2 < 0) ∨
      ∀ p ∈ C, 0 < leftChange f p.1 p.2.1 p.2.2 := by
  let A := fun p : DepthTriple => leftChange f p.1 p.2.1 p.2.2
  have c : Continuous A := by unfold A leftChange; fun_prop
  by_contra! bad
  obtain ⟨⟨b,hb,pb⟩,a,ha,na⟩ := bad
  obtain ⟨p,hp,zero⟩ := z.connected.isPreconnected.intermediate_value ha hb c.continuousOn
    (show 0 ∈ Icc (A a) (A b) from ⟨na,pb⟩)
  have d := z.stationary p hp
  have size := (z.bounded hf hg p hp).le.trans small
  obtain ⟨l,h⟩ := max_le_iff.mp size
  obtain ⟨i,n⟩ := lt_min_iff.mp d.depth
  have ss := d.pos.trans i
  have uu := d.pos.trans n
  apply outer_no_zero w (s := p.1) (t := p.2.1) ⟨⟨ss.le,l⟩,⟨uu.le,h⟩,add_pos ss uu⟩
  · rw [d.outer]
    exact zero
  rw [d.outer]
  unfold A at zero
  linarith only [zero,d.opposite]

/-- A stationary continuum over a nontrivial interval around the exact
exit's signed shift. The exit belongs to the action trace. The stationary
placements belong to a separate family with strictly earlier inner marks. -/
theorem forced_stationary_interval (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ v, HasDerivAt F (f v) v) (j : ∀ v, HasDerivAt G (g v) v)
    (tp : 0 < T) (tl : 12*T ≤ L) :
    ∃ a ∈ Ioo 0 T, ∃ C, ActionTrace f g F G a T (fun _ => 0) C ∧
      ∃ s t h, (s,t,h) ∈ C ∧ depthAction F G (s,t,h) = 0 ∧
        ExitAt f g F G (max s t) s t h h ∧
        ∃ l b u v y, EarlierSegments f g F G (s-h) (t-h) h l b u v y ∧
          ∃ Z, StationaryInterval f g (s-h) (t-h) b Z ∧
            ((∀ p ∈ Z, leftChange f p.1 p.2.1 p.2.2 < 0) ∨
              ∀ p ∈ Z, 0 < leftChange f p.1 p.2.1 p.2.2) := by
  obtain ⟨a,ha,C,z⟩ := zero_action_trace w hf hg cf cg e j tp tl
  obtain ⟨s,t,h,hx,hit,ext,l,b,u,v,y,d⟩ := z.segments hf hg cf cg e j
  obtain ⟨Z,hZ⟩ := d.interval hf hg cf cg
  have top : max s t ≤ T := (z.band hx).1.2
  have hp : 0 < h := (z.band hx).2.pos
  have lo := max_le_max (sub_le_self s hp.le) (sub_le_self t hp.le)
  exact ⟨a,ha,C,z,s,t,h,hx,hit,ext,l,b,u,v,y,d,Z,hZ,
    hZ.sign w hf hg cf (by linarith only [lo,top,tp,tl])⟩

/-- A sufficient global continuation test. At one parameter the shift
dominates every earlier g-height. At another the opposite shift dominates
every earlier f-height. These comparisons are additional hypotheses. -/
theorem square_of_stationary_windows {Γ : Set ℂ} {o d : ℂ} (nd : d ≠ 0)
    (upper : ∀ y ∈ Ioc 0 L, o+d*coords y (g y) ∈ Γ)
    (lower : ∀ y ∈ Ioc 0 L, o+d*coords y (-f y) ∈ Γ)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    {K : Type*} [MetricSpace K] [CompactSpace K] [ConnectedSpace K]
    {R X U : K → ℝ} (cr : Continuous R) (cx : Continuous X) (cu : Continuous U)
    (all : ∀ z, StationaryWindow f g (R z) (X z) (U z))
    (size : ∀ z, 3 * max (R z) (X z) ≤ L)
    (lo : ∃ z, ∀ y ∈ Ioo 0 (X z), g y ≤ X z - R z)
    (hi : ∃ z, ∀ y ∈ Ioo 0 (R z), f y ≤ R z - X z) :
    Exchange.HasCenteredSquare Γ := by
  obtain ⟨Z,_,cn,good,surj⟩ := StationaryWindow.projection hf hg cf cg cr cx cu all
  apply square_of_stationary_family nd upper lower cf
    (cn.image Prod.snd continuous_snd.continuousOn).isPreconnected
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨b,h⟩ := good p hp
    refine ⟨(b.bounded h hf hg).le.trans (size p.1),?_⟩
    rw [h.shift]
    exact h
  · obtain ⟨z,hz⟩ := lo
    obtain ⟨p,hp⟩ := surj z
    obtain ⟨b,h⟩ := good (z,p) hp
    refine ⟨p,⟨(z,p),hp,rfl⟩,?_⟩
    have l : g (p.2.1-p.2.2) ≤ X z - R z := hz _ b.2.1
    have k := h.opposite
    have eq := h.shift
    dsimp only at k eq
    unfold rightChange at k
    linarith only [k,l,eq,nonnegative_height hg p.2.1]
  obtain ⟨z,hz⟩ := hi
  obtain ⟨p,hp⟩ := surj z
  obtain ⟨b,h⟩ := good (z,p) hp
  refine ⟨p,⟨(z,p),hp,rfl⟩,?_⟩
  have l : f (p.1-p.2.2) ≤ R z - X z := hz _ b.1
  have eq := h.shift
  dsimp only at eq
  unfold leftChange
  linarith only [l,eq,nonnegative_height hf p.1]

end SquarePeg.ArcReturn.PairedDepths
end
