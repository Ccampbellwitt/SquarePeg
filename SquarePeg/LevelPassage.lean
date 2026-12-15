import SquarePeg.OpenCrossing
import SquarePeg.RootProjection

/-! # A single open phase passage on an exact scale level

A separating function W may have constant regions unrelated to
the endpoints of the original test f. Trimming to 0 < W < 1 before
taking the closure recovers both endpoints of f on the same level.
-/

namespace SquarePeg.Exchange
open Set

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [CompactSpace X] [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]

/-- On one connected set of scale roots the two readings coincide and
run through the open interval. They still coincide on the closure,
where their common range is the entire closed interval. -/
theorem level_passage (g f W : X × Y → ℝ)
    (hg : Continuous g) (hf : Continuous f) (hw : Continuous W)
    (a b : X) (c d : Y) (lo : ∀ x, g (x,c) < 0) (hi : ∀ x, 0 < g (x,d))
    (left : ∀ y, W (a,y) = 0) (right : ∀ y, W (b,y) = 1)
    (agree : ∀ p, W p ∈ Ioo (0:ℝ) 1 → W p = f p) :
    ∃ S : Set (X × Y), IsConnected S ∧ W '' S = Ioo 0 1 ∧
      (∀ p ∈ closure S, g p = 0 ∧ W p = f p) ∧ f '' closure S = Icc 0 1 := by
  obtain ⟨T,hc,ht,hz,hit⟩ := continuum_projection g hg c d lo hi
  letI : CompactSpace ↥T := isCompact_iff_compactSpace.mp hc
  letI : ConnectedSpace ↥T := isConnected_iff_connectedSpace.mp ht
  obtain ⟨u,hu⟩ := hit a
  obtain ⟨v,hv⟩ := hit b
  obtain ⟨R,hr,im⟩ := open_strip_crossing (f := fun p : ↥T => W p.val)
    (hw.comp continuous_subtype_val) ⟨(a,u),hu⟩ ⟨(b,v),hv⟩ (left u).le (right v).ge
  let S : Set (X × Y) := Subtype.val '' R
  have image : W '' S = Ioo 0 1 := by unfold S; rw [image_image]; exact im
  have good : closure S ⊆ {p | g p = 0} ∩ {p | W p = f p} := by
    refine closure_minimal ?_ ((isClosed_eq hg continuous_const).inter (isClosed_eq hw hf))
    intro p hp
    have h : W p ∈ Ioo (0:ℝ) 1 := image ▸ mem_image_of_mem _ hp
    refine ⟨?_,agree p h⟩
    obtain ⟨q,_,rfl⟩ := hp
    exact hz _ q.property
  have eq : f '' S = Ioo 0 1 :=
    (Set.EqOn.image_eq (show EqOn f W S from fun p hp =>
      (show W p = f p from (good (subset_closure hp)).2).symm)).trans image
  have compact : IsCompact (closure S) := isClosed_closure.isCompact
  refine ⟨S,hr.image _ continuous_subtype_val.continuousOn,image,
    fun _ hp => good hp,?_⟩
  rw [← closure_Ioo zero_ne_one, ← eq]
  exact Subset.antisymm (image_closure_subset_closure_image hf)
    (closure_minimal (image_mono subset_closure) (compact.image hf).isClosed)

/-- The normalized second coordinate in the diamond norm. -/
noncomputable def cornerValue (G H : ℝ) : ℝ := (|G| + |H| + H) / (2 * (|G| + |H|))

theorem corner_value_tests {G H : ℝ} (hne : G ≠ 0 ∨ H ≠ 0) :
    cornerValue G H ∈ Icc (0:ℝ) 1 ∧
    (cornerValue G H = 0 ↔ G = 0 ∧ H < 0) ∧
    (cornerValue G H = 1 ↔ G = 0 ∧ 0 < H) ∧
    (cornerValue G H = 1 / 2 ↔ H = 0) ∧
    (cornerValue G H ∈ Ioo (0:ℝ) 1 ↔ G ≠ 0) := by
  have pos : 0 < |G| + |H| := by
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr h) (abs_nonneg _)
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr h)
  have hp : 0 < 2 * (|G| + |H|) := by linarith
  unfold cornerValue
  simp only [mem_Icc,mem_Ioo,le_div_iff₀ hp,div_le_iff₀ hp,
    div_eq_iff hp.ne',lt_div_iff₀ hp,div_lt_iff₀ hp]
  rw [← abs_eq_zero (a := G), ← abs_pos (a := G)]
  have hg := abs_nonneg G
  rcases le_total 0 H with h | h
  · rw [abs_of_nonneg h] at *
    constructor
    · constructor <;> linarith
    · refine ⟨?_,?_,?_,?_⟩ <;> constructor <;> intro h' <;>
        first | solve | linarith | solve | constructor <;> linarith
  · rw [abs_of_nonpos h] at *
    constructor
    · constructor <;> linarith
    · refine ⟨?_,?_,?_,?_⟩ <;> constructor <;> intro h' <;>
        first | solve | linarith | solve | constructor <;> linarith

end SquarePeg.Exchange
