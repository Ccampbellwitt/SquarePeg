import SquarePeg.SectorTip
import SquarePeg.SectorBounds

/-!
# Radial height estimates without choosing the inner arms

The two sets of bounds use full parameter neighborhoods of the tip.
This allows either inner vertex to be on either arm. At a shifted match
we only need an upper estimate for the ordinate at B and a lower estimate
at D. A bound on the opposite arm has the correct sign automatically.
-/

noncomputable section
namespace SquarePeg.SectorLimit
open Set Real Exchange ChartBundle InvariantFour LocalizedSweep ProjectedAngles
  SectorTip SectorBounds SectorAlgebra

variable {γ : ℝ → ℂ} {D : ChartData γ} {t r a b c d l U V : ℝ} {w : ℂ} {q : Four}

def Upper (γ : ℝ → ℂ) (t : ℝ) (w : ℂ) : Set ℝ :=
  {U ∈ Icc (0:ℝ) 1 | ∃ r > (0:ℝ), ∀ s ∈ Ioo (t-r) t, Y γ t w s ≤ U * X γ t w s}

def Lower (γ : ℝ → ℂ) (t : ℝ) (w : ℂ) : Set ℝ :=
  {V ∈ Icc (0:ℝ) 1 | ∃ r > (0:ℝ), ∀ s ∈ Ioo t (t+r), -Y γ t w s ≤ V * X γ t w s}

def Above (γ : ℝ → ℂ) (t r : ℝ) (w : ℂ) (l : ℝ) : Prop :=
  ∀ s ∈ Ico (t-r) t, l * X γ t w s ≤ Y γ t w s

def Below (γ : ℝ → ℂ) (t r : ℝ) (w : ℂ) (l : ℝ) : Prop :=
  ∀ s ∈ Ioc t (t+r), l * X γ t w s ≤ -Y γ t w s

theorem nonempty (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Site D t) (g : Graphs γ t r w) (hr : r < 1/4) :
    (Upper γ t w).Nonempty ∧ (Lower γ t w).Nonempty := by
  obtain ⟨δ,hδ,_,left,right⟩ := prescriptions D hn st g hr
  refine ⟨⟨1,⟨zero_le_one,le_rfl⟩,δ,hδ,?_⟩,⟨1,⟨zero_le_one,le_rfl⟩,δ,hδ,?_⟩⟩
  · intro a ha
    obtain ⟨c,h⟩ := left a ha
    rw [one_mul]
    exact (h.cone g).1.le
  · intro c hc
    obtain ⟨a,h⟩ := right c hc
    rw [one_mul]
    exact (h.cone g).2.le

theorem restrict (g : Graphs γ t r w) (hU : U ∈ Upper γ t w) (hV : V ∈ Lower γ t w) :
    ∃ R > (0:ℝ), R ≤ r ∧
      ∀ x ∈ Icc (t-R) (t+R), Y γ t w x ≤ U * X γ t w x ∧ -Y γ t w x ≤ V * X γ t w x := by
  obtain ⟨hu,u,hu',left⟩ := hU
  obtain ⟨hv,v,hv',right⟩ := hV
  obtain ⟨R,hR,e⟩ := exists_between (lt_min g.pos (lt_min hu' hv'))
  obtain ⟨sr,h'⟩ := lt_min_iff.mp e
  obtain ⟨su,sv⟩ := lt_min_iff.mp h'
  refine ⟨R,hR,sr.le,?_⟩
  intro x hx
  rcases lt_trichotomy x t with h|h|h
  · have hx' : x ∈ Ico (t-r) t := ⟨by linarith [hx.1],h⟩
    exact ⟨left x ⟨by linarith [hx.1],h⟩,(neg_neg_of_pos (g.above x hx')).le.trans
      (mul_nonneg hv.1 (g.x_left hx').le)⟩
  · simp [X,Y,h]
  · have hx' : x ∈ Ioc t (t+r) := ⟨h,by linarith [hx.2]⟩
    exact ⟨(g.below x hx').le.trans (mul_nonneg hu.1 (g.x_right hx').le),
      right x ⟨h,by linarith [hx.2]⟩⟩

private theorem too_small {S : Set ℝ} (hS : S.Nonempty) (hs : S ⊆ Icc (0:ℝ) 1)
    {z : ℝ} (hz : z < sInf S) : z < 1 ∧ z ∉ S := by
  have hb : BddBelow S := ⟨0,fun _ h => (hs h).1⟩
  obtain ⟨u,hu⟩ := hS
  exact ⟨hz.trans_le ((csInf_le hb hu).trans (hs hu).2),fun h => hz.not_le (csInf_le hb h)⟩

theorem high_left (g : Graphs γ t r w) (h : (Upper γ t w).Nonempty)
    {z δ : ℝ} (hz : z < sInf (Upper γ t w)) (hd : 0 < δ) (dr : δ ≤ r) :
    ∃ a ∈ Ioo (t-δ) t, z * X γ t w a < Y γ t w a := by
  have h' := too_small h (fun _ h => h.1) hz
  rcases le_or_gt 0 z with hz'|hz'
  · by_contra! bad
    exact h'.2 ⟨⟨hz',h'.1.le⟩,δ,hd,bad⟩
  obtain ⟨a,ha⟩ := exists_between (sub_lt_self t hd)
  have hx : a ∈ Ico (t-r) t := ⟨by linarith [ha.1],ha.2⟩
  exact ⟨a,ha,(mul_neg_of_neg_of_pos hz' (g.x_left hx)).trans (g.above a hx)⟩

theorem high_right (g : Graphs γ t r w) (h : (Lower γ t w).Nonempty)
    {z δ : ℝ} (hz : z < sInf (Lower γ t w)) (hd : 0 < δ) (dr : δ ≤ r) :
    ∃ c ∈ Ioo t (t+δ), z * X γ t w c < -Y γ t w c := by
  have h' := too_small h (fun _ h => h.1) hz
  rcases le_or_gt 0 z with hz'|hz'
  · by_contra! bad
    exact h'.2 ⟨⟨hz',h'.1.le⟩,δ,hd,bad⟩
  obtain ⟨c,hc⟩ := exists_between (lt_add_of_pos_right t hd)
  have hx : c ∈ Ioc t (t+r) := ⟨hc.1,by linarith [hc.2]⟩
  exact ⟨c,hc,(mul_neg_of_neg_of_pos hz' (g.x_right hx)).trans (neg_pos.mpr (g.below c hx))⟩

theorem control_left (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Site D t) (g : Graphs γ t r w) (hr : r < 1/4) (h : Below γ t r w l) :
    Controls (Upper γ t w) (Lower γ t w) l := by
  intro U hu V hv z hz
  obtain ⟨R,hR,sr,bounds⟩ := restrict g hu hv
  obtain ⟨δ,hδ,dr,left,_⟩ := prescriptions D hn st (g.shrink hR sr) (sr.trans_lt hr)
  obtain ⟨a,ha,high⟩ := high_left g (nonempty D hn st g hr).1 hz hδ (dr.trans sr)
  obtain ⟨c,b,d,q,p,eq,hp⟩ := left a ha
  have hb : b ∈ Icc (t-R) (t+R) :=
    ⟨p.first.1.trans p.ab.le,(p.bd.trans p.dc).le.trans p.last.2⟩
  have hd : d ∈ Icc (t-R) (t+R) :=
    ⟨hb.1.trans p.bd.le,p.dc.le.trans p.last.2⟩
  have lc := h c ⟨p.last.1,p.last.2.trans (add_le_add_left sr _)⟩
  refine ⟨Y γ t w a,X γ t w a,X γ t w b,fall w q,
    (g.shrink hR sr).x_left p.first,high,?_,?_,?_⟩
  · linarith only [p.fall₁,(bounds b hb).1]
  · rw [show X γ t w a + fall w q = X γ t w c by linarith only [eq,p.shift₁]]
    linarith only [p.drop₁,p.west₁,hp,lc]
  · rw [show X γ t w a + fall w q = X γ t w c by linarith only [eq,p.shift₁],
      show X γ t w b + fall w q = X γ t w d by linarith only [eq,p.shift₂]]
    linarith only [p.fall₂,lc,(bounds d hd).2]

theorem control_right (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Site D t) (g : Graphs γ t r w) (hr : r < 1/4) (h : Above γ t r w l) :
    Controls (Lower γ t w) (Upper γ t w) l := by
  intro V hv U hu z hz
  obtain ⟨R,hR,sr,bounds⟩ := restrict g hu hv
  obtain ⟨δ,hδ,dr,_,right⟩ := prescriptions D hn st (g.shrink hR sr) (sr.trans_lt hr)
  obtain ⟨c,hc,high⟩ := high_right g (nonempty D hn st g hr).2 hz hδ (dr.trans sr)
  obtain ⟨a,b,d,q,p,eq,hp⟩ := right c hc
  have hb : b ∈ Icc (t-R) (t+R) :=
    ⟨p.first.1.trans p.ab.le,(p.bd.trans p.dc).le.trans p.last.2⟩
  have hd : d ∈ Icc (t-R) (t+R) :=
    ⟨hb.1.trans p.bd.le,p.dc.le.trans p.last.2⟩
  have la := h a ⟨(sub_le_sub_left sr _).trans p.first.1,p.first.2⟩
  refine ⟨-Y γ t w c,X γ t w c,X γ t w d,-fall w q,
    (g.shrink hR sr).x_right p.last,high,?_,?_,?_⟩
  · linarith only [p.fall₂,(bounds d hd).2]
  · rw [show X γ t w c + -fall w q = X γ t w a by linarith only [eq,p.shift₁]]
    linarith only [p.drop₁,p.west₂,hp,la]
  · rw [show X γ t w c + -fall w q = X γ t w a by linarith only [eq,p.shift₁],
      show X γ t w d + -fall w q = X γ t w b by linarith only [eq,p.shift₂]]
    linarith only [p.fall₁,la,(bounds b hb).1]

private theorem inf_mem {S : Set ℝ} (hS : S.Nonempty) (hs : S ⊆ Icc (0:ℝ) 1) :
    sInf S ∈ Icc (0:ℝ) 1 :=
  closure_minimal hs isClosed_Icc (csInf_mem_closure hS ⟨0,fun _ h => (hs h).1⟩)

/-- The two height estimates hold simultaneously, with a separate
slope floor allowed on each arm. -/
theorem bounds (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Site D t) (g : Graphs γ t r w) (hr : r < 1/4)
    {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) (hl : l ∈ Icc (0:ℝ) 1)
    (a : Above γ t r w k) (b : Below γ t r w l) :
    ∃ U ∈ Icc (0:ℝ) 1, ∃ V ∈ Icc (0:ℝ) 1, Bound U V l ∧ Bound V U k := by
  obtain ⟨ha,hb⟩ := nonempty D hn st g hr
  have ua : Upper γ t w ⊆ Icc (0:ℝ) 1 := fun _ h => h.1
  have ub : Lower γ t w ⊆ Icc (0:ℝ) 1 := fun _ h => h.1
  exact ⟨_,inf_mem ha ua,_,inf_mem hb ub,
    bound ha hb ua ub hl (control_left D hn st g hr b),
    bound hb ha ub ua hk (control_right D hn st g hr a)⟩

/-- No one arm can stay uniformly above the radial ratio 2/11
near a site. There is no upper slope or secant hypothesis. -/
theorem threshold (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Site D t) (g : Graphs γ t r w) (hr : r < 1/4)
    (hl : l ∈ Icc (0:ℝ) 1) (e : Above γ t r w l ∨ Below γ t r w l) :
    l ≤ 2/11 := by
  have ha : Above γ t r w 0 := fun x hx => by rw [zero_mul]; exact (g.above _ hx).le
  have hb : Below γ t r w 0 := fun x hx => by rw [zero_mul]; exact (neg_pos.mpr (g.below _ hx)).le
  rcases e with a|b
  · obtain ⟨U,hu,V,hv,f,j⟩ := bounds D hn st g hr hl ⟨le_rfl,zero_le_one⟩ a hb
    exact SectorAlgebra.threshold hv hu j f
  · obtain ⟨U,hu,V,hv,f,j⟩ := bounds D hn st g hr ⟨le_rfl,zero_le_one⟩ hl ha b
    exact SectorAlgebra.threshold hu hv f j

end SquarePeg.SectorLimit
end
