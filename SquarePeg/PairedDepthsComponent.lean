import SquarePeg.PairedDepthsDownhill
import SquarePeg.PairedDepthsLatticeRank

/-! # Edge components of a lattice superlevel set -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Finset

def Connects (S : Set Node) (v w : Node) : Prop :=
  v ∈ S ∧ w ∈ S ∧ ∀ P : Node → Prop,
    (∀ x ∈ S, ∀ i, x + dir i ∈ S → (P x ↔ P (x + dir i))) → P v → P w

def basin (Y : Finset Node) (v : Node) : Finset Node := by
  classical
  exact Y.filter (Connects Y v)

variable {S T : Set Node} {v w u : Node} {Y : Finset Node}

theorem Connects.refl (h : v ∈ S) : Connects S v v := ⟨h,h,fun _ _ p => p⟩

theorem Connects.symm (h : Connects S v w) : Connects S w v := by
  refine ⟨h.2.1,h.1,?_⟩
  intro P a pw
  by_contra nv
  exact h.2.2 (fun x => ¬ P x) (fun x hx i hy => not_congr (a x hx i hy)) nv pw

theorem Connects.trans (h : Connects S v w) (k : Connects S w u) : Connects S v u :=
  ⟨h.1,k.2.1,fun P a p => k.2.2 P a (h.2.2 P a p)⟩

theorem Connects.edge (hv : v ∈ S) (hw : w ∈ S) (adj : Adjoins v w) : Connects S v w := by
  refine ⟨hv,hw,?_⟩
  intro P a
  obtain ⟨i,rfl|rfl⟩ := adj
  · exact (a _ hv i hw).mp
  exact (a _ hw i hv).mpr

theorem Connects.mono (h : Connects S v w) (sub : S ⊆ T) : Connects T v w :=
  ⟨sub h.1,sub h.2.1,fun P a => h.2.2 P (fun x hx i hy => a x (sub hx) i (sub hy))⟩

theorem Linked.connects (h : Linked S) (hv : v ∈ S) (hw : w ∈ S) : Connects S v w :=
  ⟨hv,hw,fun P a => h P a v hv w hw⟩

@[simp] theorem mem_basin : w ∈ basin Y v ↔ Connects Y v w := by
  classical
  unfold basin
  rw [mem_filter]
  exact ⟨And.right,fun h => ⟨h.2.1,h⟩⟩

theorem basin_sub (Y : Finset Node) (v : Node) : basin Y v ⊆ Y :=
  fun _ h => (mem_basin.mp h).2.1

theorem basin_mono {Z : Finset Node} (sub : Y ⊆ Z) (v : Node) : basin Y v ⊆ basin Z v :=
  fun _ h => mem_basin.mpr ((mem_basin.mp h).mono sub)

theorem basin_edge (hv : v ∈ basin Y u) (hw : w ∈ Y) (adj : Adjoins v w) :
    w ∈ basin Y u :=
  mem_basin.mpr ((mem_basin.mp hv).trans (.edge (basin_sub Y u hv) hw adj))

private theorem basin_iff (u : Node) (hv : v ∈ Y) (hw : w ∈ Y) (adj : Adjoins v w) :
    v ∈ basin Y u ↔ w ∈ basin Y u :=
  ⟨fun h => basin_edge h hw adj,fun h => mem_basin.mpr
    ((mem_basin.mp h).trans (Connects.edge (S := ↑Y) hv hw adj).symm)⟩

theorem linked_basin (Y : Finset Node) (u : Node) : Linked (basin Y u) := by
  intro P a x hx y hy px
  have h := (mem_basin.mp hx).symm.trans (mem_basin.mp hy)
  refine (h.2.2 (fun z => z ∈ basin Y u ∧ P z) ?_ ⟨hx,px⟩).2
  intro z hz i hi
  have e := basin_iff u hz hi ⟨i,Or.inl rfl⟩
  dsimp only
  rw [← e]
  exact and_congr_right fun b => a z b i (e.mp b)

theorem connects_rect (x y : Node)
    (inside : ∀ z : Node, (∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)) →
      z ∈ S) : Connects S x y := by
  classical
  by_cases eq : x = y
  · subst y
    exact .refl (inside x (by intro i; omega))
  obtain ⟨i,ne⟩ := Function.ne_iff.mp eq
  let d : ℤ := if x i < y i then 1 else -1
  let w := move x i d
  have wi : w i = x i + d := by simp [w]
  have rest (j : Axis) (e : j ≠ i) : w j = x j := move_ne _ _ e
  have bw : ∀ j, min (x j) (y j) ≤ w j ∧ w j ≤ max (x j) (y j) := by
    intro j
    by_cases e : j = i
    · subst j
      rw [wi]
      unfold d
      split <;> omega
    rw [rest j e]
    omega
  have hx := inside x (by intro j; omega)
  have hw := inside w bw
  refine (Connects.edge hx hw (move_adjoins x i (by unfold d; split <;> simp))).trans ?_
  apply connects_rect w y
  intro z hz
  apply inside
  intro j
  have b := bw j
  have c := hz j
  omega
termination_by ∑ j, (x j - y j).natAbs
decreasing_by
  apply sum_lt_sum
  · intro j _
    have b := bw j
    change (w j - y j).natAbs ≤ (x j - y j).natAbs
    omega
  refine ⟨i,mem_univ _,?_⟩
  change (w i - y i).natAbs < (x i - y i).natAbs
  rw [wi]
  unfold d
  split <;> omega

theorem linked_basin_compl (h : Linked (Y : Set Node)ᶜ) (u : Node) :
    Linked (basin Y u : Set Node)ᶜ := by
  intro P a x hx y hy px
  let C := ∀ z ∉ Y, P z
  let Q (z : Node) := (z ∈ basin Y u → C) ∧ (z ∉ basin Y u → P z)
  have out (z : Node) (hz : z ∉ Y) : P z ↔ C := by
    refine ⟨fun p w hw => h P ?_ z hz w hw p,fun c => c z hz⟩
    exact fun v hv i hi => a v (fun b => hv (basin_sub Y u b)) i (fun b => hi (basin_sub Y u b))
  have prop (v w : Node) (adj : Adjoins v w) (equiv : v ∉ basin Y u →
      w ∉ basin Y u → (P v ↔ P w)) : Q v → Q w := by
    intro q
    constructor
    · intro bw
      by_cases bv : v ∈ basin Y u
      · exact q.1 bv
      exact (out v (fun hv => bv ((basin_iff u hv (basin_sub Y u bw) adj).mpr bw))).mp (q.2 bv)
    intro nw
    by_cases bv : v ∈ basin Y u
    · exact q.1 bv w (fun hw => nw (basin_edge bv hw adj))
    exact (equiv bv nw).mp (q.2 bv)
  have path := connects_rect (S := Set.univ) x y (fun _ _ => Set.mem_univ _)
  refine (path.2.2 Q ?_ ⟨fun b => (hx b).elim,fun _ => px⟩).2 hy
  intro z _ i _
  exact ⟨prop _ _ ⟨i,Or.inl rfl⟩ (fun b c => a z b i c),
    prop _ _ ⟨i,Or.inr rfl⟩ (fun b c => (a z c i b).symm)⟩

theorem connects_corners {p : Cell} (inside : ∀ z, Corner p z → z ∈ S)
    (hv : Corner p v) (hw : Corner p w) : Connects S v w := by
  apply connects_rect
  intro z hz
  apply inside
  intro i
  have b := hz i
  have c := hv i
  have d := hw i
  by_cases hi : i ∈ p.2
  · exact or_iff_not_imp_left.mpr fun ne => ⟨hi,by omega⟩
  left
  simp [hi] at c d
  omega

theorem count_basin (r : Node → ℕ) (hv : v ∈ basin Y w) :
    count Y r v = count (basin Y w) r v := by
  apply count_on (basin_sub Y w)
  intro p hp z hz
  obtain ⟨inside,own⟩ := mem_owned.mp hp
  exact mem_basin.mpr ((mem_basin.mp hv).trans
    (connects_corners (S := ↑Y) (mem_cellsOn.mp inside) own.1 hz))

theorem count_high_basin {U : Vec → ℝ} {n : ℕ} {c : ℝ} (r : Node → ℕ)
    (hv : v ∈ basin (high U n c) w) :
    count (high U n c) r v = count (basin (high U n c) w) r v :=
  count_basin r hv

theorem euler_basin {U : Vec → ℝ} {n : ℕ} {r : Node → ℕ}
    (q : Node) (c : ℝ) (ord : Refines (box n) (U ∘ sample n) r)
    (inj : Set.InjOn r ↑(box n)) :
    (∑ v ∈ basin (high U n c) q, count (box n) r v) = euler (basin (high U n c) q) := by
  have sub : (basin (high U n c) q : Set Node) ⊆ ↑(box n) :=
    fun _ h => high_sub U n c (basin_sub _ _ h)
  rw [← sum_count _ r (inj.mono sub)]
  apply sum_congr rfl
  intro v hv
  have hi := (mem_high.mp (basin_sub _ _ hv)).2
  exact (count_above ord (v := v) (c := c) hi).trans (count_high_basin r hv)

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
