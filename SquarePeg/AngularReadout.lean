import SquarePeg.AngularIndex

/-! Actual planar boundary readout and finite signed fiber balance on
the intrinsic angular index. This does not posit an ordinary Brouwer
degree or require that unselected zeros avoid the boundary. -/

noncomputable section
namespace SquarePeg.AngularIndex
open Set Filter Real Finset Grid DiagonalMeans
open scoped unitInterval Topology Classical

/-- The intrinsic index of an arbitrary clopen selection is the
normalized actual argument circulation on the surviving mesh
boundary chain, for all sufficiently fine meshes. -/
theorem index_boundary {F : Box → ℂ} (cf : Continuous F)
    (S : Selection F) (B : Mask S.roots) :
    ∀ᶠ n : ℕ in atTop, endpointBoundary F B.h (n-1) =
      2*π*(index cf S:ℝ) := by
  obtain ⟨δ,hd,edges⟩ := sliceFlux_boundary cf B.cont B.sep
    (fun x e h => S.inside ⟨x,e⟩ ((B.negative ⟨x,e⟩).mp h))
  have val := index_holds cf S B
  unfold HasValue at val
  filter_upwards [val,eventually_gt_atTop (0:ℕ),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)] with n hv hn hs
  have e : n-1+1=n := by omega
  have p := edges (n-1) (by simpa only [e] using hs)
  rw [e] at p
  exact p.symm.trans hv

private theorem eventually_finite {α κ : Type*} {l : Filter α}
    (s : Finset κ) {P : α → κ → Prop}
    (h : ∀ k ∈ s, ∀ᶠ x in l, P x k) :
    ∀ᶠ x in l, ∀ k ∈ s, P x k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall (by simp)
  | @insert k s hk ih =>
    have a := h k (Finset.mem_insert_self k s)
    have b := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    filter_upwards [a,b] with x a b
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact a
    · exact b j hj

/-- Signed finite linearity of cell flux, with no disjointness demand. -/
theorem weightedSlice_sum_scale {κ : Type*} (F : Box → ℂ)
    (s : Finset κ) (m : κ → ℝ) (w : κ → Box → ℝ) (n : ℕ) :
    weightedSlice F (fun x => ∑ k ∈ s, m k * w k x) n =
      ∑ k ∈ s, m k * weightedSlice F (w k) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using weightedSlice_zero F n
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [weightedSlice_add,weightedSlice_scale,ih]

/-- A finite signed family of clopen selected zero sets may overlap.
If its integer multiplicities sum on each exact root to the indicator
of S, its index is exactly the index of S. In particular this reads
the signed scalar fiber counts from several different mark types or
half-levels without needing disjoint base selections. -/
theorem index_signed_balance {κ : Type*} {F : Box → ℂ} (cf : Continuous F)
    (S : Selection F) (s : Finset κ) (A : κ → Selection F) (m : κ → ℤ)
    (bal : ∀ z : BaseZero F,
      (∑ k ∈ s, if z ∈ (A k).roots then m k else 0) =
        if z ∈ S.roots then 1 else 0) :
    index cf S = ∑ k ∈ s, m k * index cf (A k) := by
  classical
  let H := S.chooseMask cf
  let B (k : κ) := (A k).chooseMask cf
  let w (x : Box) := ∑ k ∈ s, (m k:ℝ) * maskWeight (B k).h x
  have read (z : BaseZero F) : w z.val = maskWeight H.h z.val := by
    have eval (k : κ) :
        (m k:ℝ) * maskWeight (B k).h z.val =
          ((if z ∈ (A k).roots then m k else 0 : ℤ):ℝ) := by
      by_cases hz : z ∈ (A k).roots
      · have hh := ((B k).negative z).mpr hz
        simp [maskWeight,hh,hz]
      · have hh : ¬ (B k).h z.val < 0 :=
          fun h => hz (((B k).negative z).mp h)
        simp [maskWeight,hh,hz]
    have hs : maskWeight H.h z.val =
        ((if z ∈ S.roots then 1 else 0 : ℤ):ℝ) := by
      by_cases hz : z ∈ S.roots
      · have hh := (H.negative z).mpr hz
        simp [maskWeight,hh,hz]
      · have hh : ¬ H.h z.val < 0 := fun h => hz ((H.negative z).mp h)
        simp [maskWeight,hh,hz]
    unfold w
    rw [hs,← bal z,Int.cast_sum]
    exact Finset.sum_congr rfl fun k _ => eval k
  have loc (x : Box) (e : F x = 0) :
      ∀ᶠ y in 𝓝 x, w y = maskWeight H.h y := by
    have near : ∀ᶠ y in 𝓝 x, ∀ k ∈ s,
        maskWeight (B k).h y = maskWeight (B k).h x :=
      eventually_finite s (fun k _ => maskWeight_local (B k).cont ((B k).sep x e))
    filter_upwards [near,maskWeight_local H.cont (H.sep x e)] with y a b
    rw [b,← read ⟨x,e⟩]
    unfold w
    exact Finset.sum_congr rfl fun k hk => by rw [a k hk]
  have cong := weightedSlice_congr cf loc
  have vals : ∀ᶠ n : ℕ in atTop, ∀ k ∈ s,
      localFlux F (B k).h n = 2*π*(index cf (A k):ℝ) :=
    eventually_finite s (fun k _ => index_holds cf (A k) (B k))
  have out : HasValue F H.h (∑ k ∈ s, m k * index cf (A k)) := by
    unfold HasValue
    filter_upwards [cong,vals] with n en hv
    calc
      localFlux F H.h n = weightedSlice F w n := en.symm
      _ = ∑ k ∈ s, (m k:ℝ) * localFlux F (B k).h n :=
        weightedSlice_sum_scale F s (fun k => (m k:ℝ)) (fun k => maskWeight (B k).h) n
      _ = _ := by
        rw [Int.cast_sum,Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk => by
          rw [hv k hk,Int.cast_mul]
          ring
  exact value_unique (index_holds cf S H) out

/-- If the boundary is entirely zero-free, a previously computed
ordinary winding in turns identifies the complete intrinsic index. -/
theorem index_all_of_turn {F : Box → ℂ} (cf : Continuous F)
    (clear : ∀ z : BaseZero F, Inside z.val) (q : ℤ)
    (turn : circulation F = 2*π*(q:ℝ)) :
    index cf (Selection.all clear) = q := by
  have e := (index_all_circulation cf clear).symm.trans turn
  exact Int.cast_injective (mul_left_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) e)

/-- The original oriented diagonal-means chord winding is a genuine
nonzero integer of the intrinsic planar index. Localized marked
selections require the signed balance and actual geometric charts. -/
theorem diagonalMeans_index {γ : ℝ → ℂ} (D : ChartBundle.ChartData γ)
    (s β : ℝ) (hβ : β ∈ Ioo (0:ℝ) 1) :
    index (continuous_mismatch D.cont s β)
      (Selection.all (fun z => zero_inside D hβ z.property)) = -1 := by
  apply index_all_of_turn
  simpa using boundary_turn D s hβ

end SquarePeg.AngularIndex
end
