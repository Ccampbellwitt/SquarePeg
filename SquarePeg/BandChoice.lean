import SquarePeg.RootProjection

/-! Selecting one band component whose binary extension separates the ends. -/

namespace SquarePeg.Exchange
open Set

private theorem binary_sum {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, u i = 0 ∨ u i = 1)
    (hv : ∀ i ∈ s, v i = 0 ∨ v i = 1) :
    ∃ k : ℤ, (∑ i ∈ s, (u i - v i)) = (k : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨k,hk⟩ := ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))
      (fun j hj => hv j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, hk]
    rcases hu i (Finset.mem_insert_self _ _) with h | h <;>
      rcases hv i (Finset.mem_insert_self _ _) with g | g
    · exact ⟨k, by simp [h,g]⟩
    · exact ⟨k-1, by rw [h,g]; push_cast; ring⟩
    · exact ⟨k+1, by rw [h,g]; push_cast; ring⟩
    · exact ⟨k, by simp [h,g]⟩

/-- A finite set of distinct components covers the middle level on a compact
continuum joining the two ends. Subtract
their normalized extensions. If none separates the endpoints, the resulting
function must attain one half, although on the selected components it is
integer-valued and elsewhere it differs from the original by an integer. -/
theorem band_choice {X : Type*} [MetricSpace X]
    [ConnectedSpace X] [LocallyConnectedSpace X]
    (f : X → ℝ) (hf : Continuous f) (hbound : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (a b : X) (ha : f a = 0) (hb : f b = 1)
    (reach : ∃ K : Set X, IsCompact K ∧ IsConnected K ∧ a ∈ K ∧ b ∈ K)
    (h : ∀ x, 0 < f x ∧ f x < 1 → ∃ W : X → ℝ, Continuous W ∧
      (∀ z ∈ connectedComponentIn {y | 0 < f y ∧ f y < 1} x, W z = f z) ∧
      ∀ z ∉ connectedComponentIn {y | 0 < f y ∧ f y < 1} x, W z = 0 ∨ W z = 1) :
    ∃ x, (0 < f x ∧ f x < 1) ∧ ∃ W : X → ℝ, Continuous W ∧
      (∀ z ∈ connectedComponentIn {y | 0 < f y ∧ f y < 1} x, W z = f z) ∧
      (∀ z ∉ connectedComponentIn {y | 0 < f y ∧ f y < 1} x, W z = 0 ∨ W z = 1) ∧
      W a ≠ W b := by
  classical
  let B := {x | 0 < f x ∧ f x < 1}
  have ho : IsOpen B := (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)
  let C := {U : Set X | ∃ x ∈ B, U = connectedComponentIn B x}
  have spec (U : C) : IsOpen U.val ∧ ∃ W : X → ℝ, Continuous W ∧
      (∀ z ∈ U.val, W z = f z) ∧ ∀ z ∉ U.val, W z = 0 ∨ W z = 1 := by
    obtain ⟨x,hx,e⟩ := U.property
    rw [e]
    exact ⟨ho.connectedComponentIn, h x hx⟩
  choose W hW using fun U => (spec U).2
  obtain ⟨K,hK,hconn,hKa,hKb⟩ := reach
  have cover : K ∩ {x | f x = 1/2} ⊆ ⋃ U : C, U.val := by
    rintro x ⟨_,hx⟩
    change f x = 1/2 at hx
    have hm : x ∈ B := by simp [B,hx]; norm_num
    exact mem_iUnion.mpr ⟨⟨connectedComponentIn B x,x,hm,rfl⟩,mem_connectedComponentIn hm⟩
  obtain ⟨s,hs⟩ := (hK.inter_right (isClosed_eq hf continuous_const)).elim_finite_subcover
    (fun U : C => U.val) (fun U => (spec U).1) cover
  by_contra hn
  have same (U : C) : W U a = W U b := by
    by_contra he
    obtain ⟨x,hx,e⟩ := U.property
    have hw := hW U
    rw [e] at hw
    exact hn ⟨x,hx,W U,hw.1,hw.2.1,hw.2.2,he⟩
  have bin (U : C) : W U a = 0 ∨ W U a = 1 := by
    apply (hW U).2.2
    obtain ⟨x,_,e⟩ := U.property
    rw [e]
    intro hy
    exact (lt_irrefl (0 : ℝ)) (ha ▸ (connectedComponentIn_subset B x hy).1)
  let D := fun x => f x - ∑ U ∈ s, (W U x - W U a)
  have hc : Continuous D := by
    apply hf.sub
    clear hs
    induction s using Finset.induction_on with
    | empty => simp; exact continuous_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hW i).1.sub continuous_const).add ih
  have da : D a = 0 := by simp [D,ha]
  have db : D b = 1 := by simp [D,hb,same]
  obtain ⟨x,hxK,hx⟩ := hconn.isPreconnected.intermediate_value hKa hKb
    hc.continuousOn (show (1/2 : ℝ) ∈ Icc (D a) (D b) by rw [da,db]; norm_num)
  unfold D at hx
  have only (k : ℤ) (he : f x - (k : ℝ) = 1/2) : f x = 1/2 := by
    obtain ⟨hl,hr⟩ := hbound x
    have h₁ : (-1 : ℤ) < k := Int.cast_lt (R := ℝ) |>.mp (by push_cast; linarith)
    have h₂ : k < (1 : ℤ) := Int.cast_lt (R := ℝ) |>.mp (by push_cast; linarith)
    have hk : k = 0 := by omega
    simpa [hk] using he
  by_cases hit : ∃ U ∈ s, x ∈ (U : C).val
  · obtain ⟨U,hu,hm⟩ := hit
    have uniq (V : C) (hv : V ∈ s.erase U) : x ∉ V.val := by
      intro hvx
      apply (Finset.mem_erase.mp hv).1
      apply Subtype.ext
      obtain ⟨y,_,ey⟩ := V.property
      obtain ⟨z,_,ez⟩ := U.property
      rw [ey] at hvx
      rw [ez] at hm
      exact (ey.trans (connectedComponentIn_eq hvx)).trans
        (ez.trans (connectedComponentIn_eq hm)).symm
    obtain ⟨k,hk⟩ := binary_sum (s.erase U) (fun V => W V x) (fun V => W V a)
      (fun V hv => (hW V).2.2 _ (uniq V hv)) (fun V _ => bin V)
    rw [← Finset.add_sum_erase _ _ hu, hk, (hW U).2.1 _ hm] at hx
    have he : (W U a) - (k : ℝ) = 1/2 := by linarith
    have h₁ : (-1 : ℤ) < k := Int.cast_lt (R := ℝ) |>.mp
      (by push_cast; rcases bin U with h | h <;> linarith)
    have h₂ : k < (1 : ℤ) := Int.cast_lt (R := ℝ) |>.mp
      (by push_cast; rcases bin U with h | h <;> linarith)
    have kz : k = 0 := by omega
    rw [kz, Int.cast_zero] at he
    rcases bin U with h | h <;> linarith
  · obtain ⟨k,hk⟩ := binary_sum s (fun V => W V x) (fun V => W V a)
      (fun V hv => (hW V).2.2 _ (fun hm => hit ⟨V,hv,hm⟩)) (fun V _ => bin V)
    rw [hk] at hx
    obtain ⟨U,hU⟩ := mem_iUnion.mp (hs ⟨hxK,only k hx⟩)
    obtain ⟨hu,hm⟩ := mem_iUnion.mp hU
    exact hit ⟨U,hu,hm⟩

end SquarePeg.Exchange
