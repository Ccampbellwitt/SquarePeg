import SquarePeg.JointForm

/-! Excision on the physical slice. Partition the marked zeros so
distinct markers of the same triangle can carry different labels. -/
noncomputable section
namespace SquarePeg.JointAssembly
open Set LocalDegree PhysicalSideIndex JointBoundary JointGrid
  JointForm JordanCarrier JordanSide ChartBundle DiagonalFibers Filter
open scoped unitInterval Classical

variable {ι : Type*} {D : Collar}

private def combined (L : ι → Label D) (s : Finset ι) : Label D where
  m z := ∑ i ∈ s, (L i).m z
  cm := by
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : Kept D => (0 : ℤ)))
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (L i).cm.add ih
  walls z e := Finset.sum_eq_zero fun i _ => (L i).walls z e
  rim z h e := Finset.sum_eq_zero fun i _ => (L i).rim z h e

private theorem combined_index (L : ι → Label D) (s : Finset ι) :
    (combined L s).index = ∑ i ∈ s, (L i).index := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    apply Label.index_zero
    intro z _
    simp [combined]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,← ih]
    apply Label.index_add
    intro z
    simp only [combined,Finset.sum_insert hi]

private theorem union_mass {H : Kept D × I → ℝ} (ch : Continuous H)
    (z : Kept D) (U : ι → Set (Zeros H)) (cl : ∀ i, IsClopen (U i))
    (dis : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (s : Finset ι) :
    IsClopen (⋃ i ∈ s, U i) ∧ mass ch z (⋃ i ∈ s, U i) = ∑ i ∈ s, mass ch z (U i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset ι), U i) = ∅ by simp,Finset.sum_empty]
    refine ⟨isClopen_empty,?_⟩
    rw [mass,preimage_empty]
    exact Weight.empty _
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    refine ⟨(cl i).union ih.1,?_⟩
    have d : Disjoint (U i) (⋃ j ∈ s, U j) := by
      apply disjoint_left.mpr
      intro x hx h
      obtain ⟨j,hj,m⟩ := mem_iUnion₂.mp h
      exact disjoint_left.mp (dis i j (by rintro rfl; exact hi hj)) hx m
    rw [mass_add ch z _ _ (cl i) ih.1 d,ih.2]

variable {γ : ℝ → ℂ} {A : ChartData γ} {w : JordanRows.Collar}
  {d : ℝ} {hd : 0 < d} {Y : Type*} [MetricSpace Y]
  (T : Data A w hd Y) (L : ι → Data A w hd Y) {V : Set Y}

/-- The disjoint selections need to cover the union only at the
physical cutoff. The hypothesis concerns membership, not indices. -/
theorem weights (v : IsClopen V) (s : Finset ι)
    (dis : ∀ i j, i ≠ j → Disjoint (inside A w hd ((L i).restrict V))
      (inside A w hd ((L j).restrict V)))
    (cover : ∀ x ∈ level (H A w hd), x ∈ inside A w hd (T.restrict V) ↔
      ∃ i ∈ s, x ∈ inside A w hd ((L i).restrict V)) :
    T.weight.val V = ∑ i ∈ s, (L i).weight.val V := by
  let U := fun i => inside A w hd ((L i).restrict V)
  rw [T.value v]
  trans (combined (fun i => (L i).label v) s).index
  · apply Label.index_congr
    intro z hz
    change mass (H_cont A w hd) z (inside A w hd (T.restrict V)) =
      ∑ i ∈ s, mass (H_cont A w hd) z (U i)
    rw [← (union_mass (H_cont A w hd) z U (fun i => (L i).ic v) dis s).2]
    have eq : includeRoot (H A w hd) z ⁻¹' inside A w hd (T.restrict V) =
        includeRoot (H A w hd) z ⁻¹' (⋃ i ∈ s, U i) := by
      ext t
      simp only [mem_preimage,mem_iUnion]
      exact cover (includeRoot (H A w hd) z t) hz
    unfold mass
    rw [eq]
  rw [combined_index]
  exact Finset.sum_congr rfl fun i _ => ((L i).value v).symm

/-- Evaluate the single cubical form with one global selector. -/
theorem total_weight (v : IsClopen V) (B : Selector T V) :
    ∀ᶠ n : ℕ in atTop, TurnIndex.total crossing
      (fields (inner A w hd) (determinant w γ) B.b) n = (T.weight.val V : ℝ) := by
  have h := jordan_degree T v B
  unfold HasDegree at h
  filter_upwards [h] with n hn
  exact (total_eq _ _ _ _).trans hn

end SquarePeg.JointAssembly
