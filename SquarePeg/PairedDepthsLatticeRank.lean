import SquarePeg.PairedDepthsLatticeBox
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.Card

/-! # Resolving equal values in a finite lattice and counting on subsets -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Finset

variable {α : Type*} [LinearOrder α]

def Refines (X : Finset Node) (U : Node → α) (r : Node → ℕ) :=
  ∀ x ∈ X, ∀ y ∈ X, U x < U y → r x < r y

theorem exists_rank (X : Finset Node) (U : Node → α) :
    ∃ r : Node → ℕ, Set.InjOn r ↑X ∧ Refines X U r := by
  classical
  let num := Fintype.equivFin X
  let tag := fun x => if h : x ∈ X then (num ⟨x,h⟩).val else 0
  let key := fun x => toLex (U x, tag x)
  let r := fun x => (X.filter (fun y => key y < key x)).card
  have inc (x) (hx : x ∈ X) (y) (lt : key x < key y) : r x < r y := by
    apply card_lt_card
    refine ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,lt_trans (mem_filter.mp h).2 lt⟩,?_⟩
    intro sub
    exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨hx,lt⟩))).2
  refine ⟨r,?_,fun x hx y _ hy => inc _ hx _ (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hy))⟩
  intro x hx y hy eq
  rcases lt_trichotomy (key x) (key y) with l|e|l
  · exact ((inc _ hx _ l).ne eq).elim
  · have ht : tag x = tag y := congrArg Prod.snd (toLex.injective e)
    rw [show tag x = (num ⟨x,hx⟩).val from dif_pos hx,
        show tag y = (num ⟨y,hy⟩).val from dif_pos hy] at ht
    exact congrArg Subtype.val (num.injective (Fin.ext ht))
  exact ((inc _ hy _ l).ne eq.symm).elim

variable {X Y : Finset Node} {r : Node → ℕ} {v : Node}

/-- Removing cells not owned by a vertex leaves its count unchanged. -/
theorem count_on (sub : Y ⊆ X) (keep : ∀ p ∈ owned X r v, ∀ w, Corner p w → w ∈ Y) :
    count X r v = count Y r v := by
  have eq : owned X r v = owned Y r v := by
    ext p
    constructor
    · intro h
      exact mem_owned.mpr ⟨mem_cellsOn.mpr (keep _ h),(mem_owned.mp h).2⟩
    intro h
    obtain ⟨hp,own⟩ := mem_owned.mp h
    exact mem_owned.mpr ⟨mem_cellsOn.mpr (fun w hw => sub (mem_cellsOn.mp hp w hw)),own⟩
  rw [count,count,eq]

theorem count_above {U : Node → α} {c : α} (ord : Refines X U r) (hi : c < U v) :
    count X r v = count (X.filter (fun w => c < U w)) r v := by
  apply count_on (filter_subset _ _)
  intro p hp w hw
  obtain ⟨a,b,m⟩ := mem_owned.mp hp
  have inside := mem_cellsOn.mp a
  refine mem_filter.mpr ⟨inside w hw,hi.trans_le (le_of_not_gt ?_)⟩
  intro h
  exact (ord w (inside w hw) v (inside v b) h).not_le (m w hw)

theorem sum_above {U : Node → α} (c : α)
    (ord : Refines X U r) (inj : Set.InjOn r ↑X) :
    (∑ v ∈ X.filter (fun w => c < U w), count X r v) =
      euler (X.filter (fun w => c < U w)) := by
  rw [← sum_count _ r (inj.mono (show ↑(X.filter (fun w => c < U w)) ⊆ (X : Set Node)
    from fun _ h => (mem_filter.mp h).1))]
  exact sum_congr rfl (fun v hv => count_above ord (mem_filter.mp hv).2)

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
