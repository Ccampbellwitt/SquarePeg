import SquarePeg.TransportCover
import SquarePeg.TransportDiagonal
import SquarePeg.TransportOverlap

/-! Select genuine pairs, with their signs inherited from their respective families. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ}

open Exchange

abbrev Pairs := Plane × Plane

variable {p q v w : Plane} {K L : Set Plane} {l r : ℝ}

def Matched (a : Sectors γ) (K L : Set Plane) (l r : ℝ) (S : Set Pairs) :=
  IsCompact S ∧ IsConnected S ∧ S ⊆ K ×ˢ L ∧
  (∀ x ∈ S, reading Test.F a x.1 = reading Test.E a x.2) ∧
  (fun x => reading Test.F a x.1) '' S = Icc l r

theorem select (h : Calibrated a) (g : Covers Test.F a p q l r K)
    (f : Covers Test.E a v w l r L) (j : l < r) :
    ∃ S, Matched a K L l r S := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp g.1.compact
  letI : CompactSpace L := isCompact_iff_compactSpace.mp f.1.compact
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp g.1.connected
  letI : ConnectedSpace L := isConnected_iff_connectedSpace.mp f.1.connected
  let u := fun x : K => reading Test.F a x
  let t := fun x : L => reading Test.E a x
  have cu : Continuous u := (continuous_read _ h).comp_continuous
    continuous_subtype_val fun x => g.1.actual x.property
  have ct : Continuous t := (continuous_read _ h).comp_continuous
    continuous_subtype_val fun x => f.1.actual x.property
  have z : Icc l r ⊆ range u := by
    intro b m
    obtain ⟨a,c,w⟩ := g.2.2.2 m
    exact ⟨⟨a,c⟩,w⟩
  obtain ⟨_,_,b,hb⟩ := f.2.1
  obtain ⟨_,_,c,hc⟩ := f.2.2.1
  obtain ⟨N,n,k,o,e⟩ :=
    match_interval cu ct j z (b := ⟨_,b⟩) (c := ⟨_,c⟩) hb hc
  let V := fun x : K × L => (x.1.val,x.2.val)
  have cv : Continuous V := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  refine ⟨V '' N,n.image cv,k.image _ cv.continuousOn,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨x.1.property,x.2.property⟩
  · rintro _ ⟨x,m,rfl⟩
    exact o x m
  rw [image_image]
  exact e

end SquarePeg.Transport
