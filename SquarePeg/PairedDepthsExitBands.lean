import SquarePeg.PairedDepthsSeparation
import SquarePeg.PairedDepthsCut

/-!
# The nonnegative inner locus cannot connect separated cutoffs

This is for the full locus, before adding the failed shortening
inequality or the contact switch. It only needs the inner lift.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

def cutoff (p : DepthTriple) := max p.1 p.2.1

theorem cutoff_cont : Continuous cutoff := by unfold cutoff; fun_prop

structure NonnegativeInner (f g : ℝ → ℝ) (p : DepthTriple) : Prop where
  pos : 0 < p.2.2
  depth : p.2.2 < min p.1 p.2.1
  inner : f (p.1-p.2.2)+g (p.2.1-p.2.2) = p.2.2
  left : 0 ≤ leftChange f p.1 p.2.1 p.2.2
  right : 0 ≤ rightChange g p.1 p.2.1 p.2.2

def inwardF (p : DepthTriple) := p.1-p.2.2
def inwardG (p : DepthTriple) := p.2.1-p.2.2

variable {f g F G : ℝ → ℝ} {s t h u L T : ℝ}

theorem ExitAt.nonnegative (d : ExitAt f g F G T s t h u) :
    NonnegativeInner f g (s,t,h) := ⟨d.short.trans_le d.bound,d.depth,d.inner,d.left,d.right⟩

theorem NonnegativeInner.data {p : DepthTriple} (d : NonnegativeInner f g p) :
    0 < inwardF p ∧ 0 < inwardG p ∧
    inwardF p + inwardG p ≤ 2 * cutoff p ∧
    0 ≤ innerLeft f g (inwardF p) (inwardG p) ∧
    0 ≤ innerLeft g f (inwardG p) (inwardF p) ∧
    max (outerLeft f g (inwardF p) (inwardG p))
      (outerLeft g f (inwardG p) (inwardF p)) = cutoff p := by
  obtain ⟨hp,dep,i,l,r⟩ := d
  obtain ⟨a,b⟩ := lt_min_iff.mp dep
  unfold leftChange at l
  unfold rightChange at r
  unfold inwardF inwardG innerLeft outerLeft cutoff
  rw [add_comm (g (p.2.1-p.2.2)) (f (p.1-p.2.2)),i,sub_add_cancel,sub_add_cancel]
  exact ⟨sub_pos.mpr a,sub_pos.mpr b,
    by linarith only [hp,le_max_left p.1 p.2.1,le_max_right p.1 p.2.1],
    by linarith only [l],by linarith only [r],rfl⟩

theorem exit_band_separation (w : CornerLift (innerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (tp : 0 < T) (tl : 2*T ≤ L) :
    ∃ δ ∈ Ioo 0 T, ∀ C : Set DepthTriple, IsCompact C → IsConnected C →
      (∀ p ∈ C, NonnegativeInner f g p ∧ 2*cutoff p ≤ L) →
      ∀ p ∈ C, ∀ q ∈ C, cutoff p ≤ δ → T ≤ cutoff q → False := by
  obtain ⟨m,mp,high⟩ := inner_floor hf hg cf cg tp (show T ≤ L by linarith)
  obtain ⟨d,dp,sep⟩ := scale_gap w hf hg cf cg mp
  refine ⟨min d (T/2),⟨lt_min dp (half_pos tp),
    (min_le_right _ _).trans_lt (half_lt_self tp)⟩,?_⟩
  intro C kc nc all p hp q hq small large
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp kc
  haveI : ConnectedSpace C := isConnected_iff_connectedSpace.mp nc
  let R := fun z : C => inwardF z.val
  let X := fun z : C => inwardG z.val
  have cr : Continuous R := by unfold R inwardF; fun_prop
  have cx : Continuous X := by unfold X inwardG; fun_prop
  have data (z : C) := (all _ z.property).1.data
  have size (z : C) : R z+X z ≤ L := (data z).2.2.1.trans (all _ z.property).2
  let j : C := ⟨q,hq⟩
  obtain ⟨lo,hi⟩ := high _ _ (data j).1 (data j).2.1 (size j)
    (data j).2.2.2.1 (data j).2.2.2.2.1 (large.trans_eq (data j).2.2.2.2.2.symm)
  have ld : max p.1 p.2.1 ≤ d := small.trans (min_le_left _ _)
  have pu := (all _ hp).1.pos
  exact sep R X cr cx (fun i => (data i).1) (fun i => (data i).2.1) size
    (fun i => (data i).2.2.2.1) (fun i => (data i).2.2.2.2.1) ⟨p,hp⟩ j
    ((sub_le_self _ pu.le).trans (max_le_iff.mp ld).1)
    ((sub_le_self _ pu.le).trans (max_le_iff.mp ld).2) lo hi

end SquarePeg.ArcReturn.PairedDepths
end
