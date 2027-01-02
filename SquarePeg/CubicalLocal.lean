import SquarePeg.CubicalCut
import SquarePeg.MirandaFamily
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Localization near simultaneous zeros

If a predicate holds on a neighborhood of every common zero, it
holds throughout every sufficiently fine cell of nonzero charge.
The test may also compare two vertices in the same cell.
-/

noncomputable section
namespace SquarePeg.Cubical
open Set Filter Metric
open scoped unitInterval Topology

variable {ι : Type*} [Fintype ι]

def label (F : (ι → I) → ι → ℝ) (n : ℕ) (i : ι) (x : Node ι) : Bit :=
  if F (sample n x) i < 0 then 0 else 1

def Root (l : List ι) (F : (ι → I) → ι → ℝ) (x : ι → I) : Prop :=
  ∀ i ∈ l, F x i = 0

def Inner (l : List ι) (x : ι → I) : Prop := ∀ i ∈ l, x i ≠ 0 ∧ x i ≠ 1

variable {l : List ι} {F : (ι → I) → ι → ℝ}

omit [Fintype ι] in
theorem inner_open (l : List ι) : IsOpen {x : ι → I | Inner l x} := by
  induction l with
  | nil => simp [Inner]
  | cons i l ih =>
    have he : {x : ι → I | Inner (i::l) x} =
        ({x | x i ≠ 0} ∩ {x | x i ≠ 1}) ∩ {x | Inner l x} := by
      ext x
      simp [Inner]
    rw [he]
    exact ((isOpen_ne.preimage (continuous_apply _)).inter
      (isOpen_ne.preimage (continuous_apply _))).inter ih

/-- Local information at the real zeros holds on all nonquiet faces
of sufficiently fine meshes, also on faces parallel to the time axis. -/
theorem fine_faces (hc : Continuous F) {P : (ι → I) → (ι → I) → Prop}
    (loc : ∀ z, Root l F z → ∃ U ∈ 𝓝 z, ∀ a ∈ U, ∀ b ∈ U, P a b) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : Finset ι) (x : Node ι), (∀ i ∈ s, x i < n) →
      ¬Quiet (label F n) l s x → ∀ y, Corner s x y → P (sample n x) (sample n y) := by
  let good (U : Set (ι → I)) :=
    (∃ i ∈ l, (∀ a ∈ U, F a i < 0) ∨ (∀ a ∈ U, 0 < F a i)) ∨
    (∀ a ∈ U, ∀ b ∈ U, P a b)
  let cover := {U | IsOpen U ∧ good U}
  have full : (univ : Set (ι → I)) ⊆ ⋃₀ cover := by
    intro x _
    by_cases hx : Root l F x
    · obtain ⟨V,hV,h⟩ := loc x hx
      obtain ⟨U,hUV,ho,hx⟩ := _root_.mem_nhds_iff.mp hV
      exact mem_sUnion.mpr ⟨U,⟨ho,.inr (fun a ha b hb => h a (hUV ha) b (hUV hb))⟩,hx⟩
    unfold Root at hx
    push_neg at hx
    obtain ⟨i,hi,hne⟩ := hx
    have cf := (continuous_apply i).comp hc
    rcases lt_or_gt_of_ne hne with hn|hp
    · exact mem_sUnion.mpr ⟨{a | F a i < 0},⟨isOpen_lt cf continuous_const,
        .inl ⟨i,hi,.inl (fun _ ha => ha)⟩⟩,hn⟩
    exact mem_sUnion.mpr ⟨{a | 0 < F a i},⟨isOpen_lt continuous_const cf,
      .inl ⟨i,hi,.inr (fun _ ha => ha)⟩⟩,hp⟩
  obtain ⟨δ,hd,small⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ
    (fun _ h => h.1) full
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)] with n hn hδ
  intro s x hx hq
  obtain ⟨U,hU,sub⟩ := small (sample n x) (mem_univ _)
  have near (z) (hz : Corner s x z) : sample n z ∈ U :=
    sub ((sample_dist hn hx hz).trans_lt hδ)
  rcases hU.2 with ⟨i,hi,h|h⟩|h
  · exact (hq ⟨i,hi,0,fun z hz => if_pos (h _ (near z hz))⟩).elim
  · exact (hq ⟨i,hi,1,fun z hz => if_neg (h _ (near z hz)).asymm⟩).elim
  exact fun y hy => h _ (sub (mem_ball_self hd)) _ (near y hy)

variable [DecidableEq ι] {t : ι} {W : (ι → I) → Bit}

/-- A mask which is locally constant at each zero defines the same
weighted parity on both end faces, provided its selected zeros avoid
the spatial boundary. No condition is needed at unselected boundary zeros. -/
theorem marked_ends (hl : (t::l).Nodup) (hc : Continuous F)
    (hw : ∀ z, Root l F z → ∀ᶠ y in 𝓝 z, W y = W z)
    (hi : ∀ z, Root l F z → W z ≠ 0 → Inner l z) :
    ∀ᶠ n : ℕ in atTop,
      let G := marked (label F n) l (W ∘ sample n)
      box n l (G l.toFinset) 0 = box n l (G l.toFinset) (axis t n) := by
  let P (x y : ι → I) := W y = W x ∧ (W x ≠ 0 → Inner l x)
  have loc (z) (hz : Root l F z) :
      ∃ U ∈ 𝓝 z, ∀ a ∈ U, ∀ b ∈ U, P a b := by
    have h : ∀ᶠ x in 𝓝 z, W x = W z ∧ (W x ≠ 0 → Inner l x) := by
      by_cases he : W z = 0
      · filter_upwards [hw z hz] with x hx
        exact ⟨hx,fun h => (h (hx.trans he)).elim⟩
      filter_upwards [hw z hz,(inner_open l).mem_nhds (hi z hz he)] with x hx ht
      exact ⟨hx,fun _ => ht⟩
    exact ⟨_,h,fun _ ha _ hb => ⟨hb.1.trans ha.1.symm,ha.2⟩⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),fine_faces hc loc] with n hn v
  apply ends_eq hl
  · intro x hx
    apply marked_closed
    by_cases hq : Quiet (label F n) l (t::l).toFinset x
    · exact .inl hq
    exact .inr (fun y hy => (v _ x (fun j hj => hx j (List.mem_toFinset.mp hj)) hq y hy).1)
  · intro i hi' x hx he
    let s := (t::l).toFinset.erase i
    have hs (j) (hj : j ∈ s) : x j < n := by
      obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
      exact hx j ((List.mem_erase_of_ne hne).mpr (List.mem_toFinset.mp hj'))
    change W (sample n x) * charge (label F n) l s x = 0
    by_cases hq : Quiet (label F n) l s x
    · rw [hq.zero,mul_zero]
    apply mul_eq_zero_of_left
    by_contra hw'
    have ht := (v s x hs hq _ (Corner.base s x)).2 hw' i hi'
    rcases he with he|he
    · exact ht.1 (by simp [sample,he])
    · exact ht.2 (by simp [sample,he,Grid.node_last hn])

end SquarePeg.Cubical
