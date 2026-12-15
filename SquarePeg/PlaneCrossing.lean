import SquarePeg.RootProjection

/-! # Crossing compact connected sets in a parameter chart

The two crossing sets need not be parametrized by paths. Four extrema
in the two coordinate directions suffice.
-/

namespace SquarePeg.Exchange

open Set

/-- One connected family crosses the other if both coordinate ranges
are strictly bracketed in the transverse direction. -/
theorem plane_crossing {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]
    (P : X → ℝ × ℝ) (Q : Y → ℝ × ℝ) (hp : Continuous P) (hq : Continuous Q)
    (a b : X) (c d : Y)
    (left : ∀ y, (P a).1 < (Q y).1) (right : ∀ y, (Q y).1 < (P b).1)
    (low : ∀ x, (Q c).2 < (P x).2) (high : ∀ x, (P x).2 < (Q d).2) :
    ∃ x y, P x = Q y := by
  let f := fun p : X × Y => (Q p.2).2 - (P p.1).2
  have hf : Continuous f := (hq.snd.comp continuous_snd).sub (hp.snd.comp continuous_fst)
  obtain ⟨S,_,hs,zero,full⟩ := continuum_projection f hf c d
    (fun x => sub_neg.mpr (low x)) (fun x => sub_pos.mpr (high x))
  obtain ⟨u,hu⟩ := full a
  obtain ⟨v,hv⟩ := full b
  let g := fun p : X × Y => (P p.1).1 - (Q p.2).1
  have hg : Continuous g := (hp.fst.comp continuous_fst).sub (hq.fst.comp continuous_snd)
  obtain ⟨p,hp',e⟩ := hs.isPreconnected.intermediate_value hu hv hg.continuousOn
    (show (0:ℝ) ∈ Icc (g (a,u)) (g (b,v)) from
      ⟨sub_nonpos.mpr (left u).le,sub_nonneg.mpr (right v).le⟩)
  exact ⟨p.1,p.2,Prod.ext (sub_eq_zero.mp e) (sub_eq_zero.mp (zero p hp')).symm⟩

end SquarePeg.Exchange
