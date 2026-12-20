import SquarePeg.RootProjection
import SquarePeg.StripCrossing

/-! A compact connected set of matched readings projects over an entire subcontinuum. -/
noncomputable section
namespace SquarePeg.Transport
open Set

open Exchange
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
  [ConnectedSpace X] [ConnectedSpace Y]

theorem match_interval {u : X → ℝ} {v : Y → ℝ}
    (cu : Continuous u) (cv : Continuous v)
    {l r : ℝ} (p : l < r) (hu : Icc l r ⊆ range u)
    {b c : Y} (lo : v b < l) (hi : r < v c) :
    ∃ K : Set (X × Y), IsCompact K ∧ IsConnected K ∧ (∀ z ∈ K, u z.1 = v z.2) ∧
      (fun z => u z.1) '' K = Icc l r := by
  obtain ⟨x,a⟩ := hu (left_mem_Icc.mpr p.le)
  obtain ⟨y,w⟩ := hu (right_mem_Icc.mpr p.le)
  obtain ⟨S,d,i,e,f,m⟩ := strip_crossing cu p x y a.le w.ge
  letI : CompactSpace S := isCompact_iff_compactSpace.mp d
  letI : ConnectedSpace S := isConnected_iff_connectedSpace.mp i
  let G := fun z : S × Y => v z.2 - u z.1.val
  have h : Continuous G :=
    (cv.comp continuous_snd).sub (cu.comp (continuous_subtype_val.comp continuous_fst))
  obtain ⟨T,k,j,z,t⟩ := continuum_projection G h b c
    (fun a => sub_neg.mpr (lo.trans_le (m _ a.property).1))
    (fun a => sub_pos.mpr (lt_of_le_of_lt (m _ a.property).2 hi))
  let H := fun z : S × Y => (z.1.val,z.2)
  have ch : Continuous H :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  refine ⟨H '' T,k.image ch,j.image H ch.continuousOn,?_,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact (sub_eq_zero.mp (z q hq)).symm
  · rintro _ ⟨_,⟨q,_,rfl⟩,rfl⟩
    exact m _ q.1.property
  obtain ⟨a,ha,ea⟩ := e
  obtain ⟨b,hb,eb⟩ := f
  have h' := i.isPreconnected.intermediate_value ha hb cu.continuousOn
  rw [ea,eb] at h'
  intro w hw
  obtain ⟨g,hg,q⟩ := h' hw
  obtain ⟨x,hx⟩ := t ⟨g,hg⟩
  exact ⟨_,⟨_,hx,rfl⟩,q⟩

end SquarePeg.Transport
