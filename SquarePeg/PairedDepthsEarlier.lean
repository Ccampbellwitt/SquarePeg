import SquarePeg.PairedDepthsEarlierFamily
import SquarePeg.PairedDepthsEarlierAngles

/-!
# Three stationary points under a paired-sheet hypothesis

The first stationary placement is earlier than both contacts.
The other two are strictly between them and have opposite left changes.
An additional connectedness premise on stationary placements would
suffice for a square. No such connectedness is assumed in the count.
-/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g F G : ℝ → ℝ} {L s t h H : ℝ}

/-- All three placements use the original signed shift. The exact
action hypothesis is required only at the longer retreat. -/
theorem three_stationary (w : CornerLift (innerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (hs : s ≤ L) (ht : t ≤ L)
    (small : NonnegativeInner f g (s,t,h)) (large : NonnegativeInner f g (s,t,H))
    (order : h < H) (gap : H < f s + g t)
    (exact0 : jointMass F G s t H + ((t-s)^2-H^2)/2 = 0)
    (split : (w.angle (s-h,t-h) < southwest ∧ southwest < w.angle (s-H,t-H)) ∨
      (w.angle (s-H,t-H) < southwest ∧ southwest < w.angle (s-h,t-h))) :
    (∃ S T k, FixedShiftStationary f g (t-s) S T k ∧
      S-k < s-H ∧ T-k < t-H ∧ max S T < 3 * max s t) ∧
    (∃ S T k, FixedShiftStationary f g (t-s) S T k ∧
      S-k ∈ Ioo (s-H) (s-h) ∧ T-k ∈ Ioo (t-H) (t-h) ∧ leftChange f S T k < 0) ∧
    (∃ S T k, FixedShiftStationary f g (t-s) S T k ∧
      S-k ∈ Ioo (s-H) (s-h) ∧ T-k ∈ Ioo (t-H) (t-h) ∧ 0 < leftChange f S T k) := by
  obtain ⟨⟨u,hu,pu,nu⟩,v,hv,pv,nv⟩ :=
    stationary_between_sheets w hf hg hs ht small large order gap split
  have bounds (y : ℝ) (hy : y ∈ Ioo h H) (r k : ℝ) :
      r-y+k-k ∈ Ioo (r-H) (r-h) := by
    rw [add_sub_cancel_right]
    exact ⟨by linarith [hy.2],by linarith [hy.1]⟩
  exact ⟨earlier_stationary hf hg cf cg e j large gap exact0,
    ⟨_,_,_,pu,bounds u hu s _,bounds u hu t _,nu⟩,
    ⟨_,_,_,pv,bounds v hv s _,bounds v hv t _,nv⟩⟩

/-- Conditional final step. The carrier may vary the signed shift but
must preserve both gap equations. -/
theorem square_of_stationary_family {Γ : Set ℂ} {o d : ℂ} (nd : d ≠ 0)
    (upper : ∀ y ∈ Ioc 0 L, o+d*coords y (g y) ∈ Γ)
    (lower : ∀ y ∈ Ioc 0 L, o+d*coords y (-f y) ∈ Γ)
    (cf : Continuous f) {C : Set DepthTriple} (nc : IsPreconnected C)
    (all : ∀ p ∈ C, max p.1 p.2.1 ≤ L ∧
      FixedShiftStationary f g (p.2.1-p.1) p.1 p.2.1 p.2.2)
    (lo : ∃ p ∈ C, leftChange f p.1 p.2.1 p.2.2 ≤ 0)
    (hi : ∃ p ∈ C, 0 ≤ leftChange f p.1 p.2.1 p.2.2) :
    Exchange.HasCenteredSquare Γ := by
  obtain ⟨p,hp,a⟩ := lo
  obtain ⟨q,hq,b⟩ := hi
  let A := fun p : DepthTriple => leftChange f p.1 p.2.1 p.2.2
  have c : Continuous A := by unfold A leftChange; fun_prop
  obtain ⟨z,hz,ez⟩ := nc.intermediate_value hp hq c.continuousOn
    (show 0 ∈ Icc (A p) (A q) from ⟨a,b⟩)
  obtain ⟨size,h⟩ := all z hz
  obtain ⟨l,r⟩ := max_le_iff.mp size
  exact graph_square nd upper lower l r h.pos h.depth h.outer h.inner ez

end SquarePeg.ArcReturn.PairedDepths
