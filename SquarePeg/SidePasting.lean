import SquarePeg.RootProjection
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Localizing a signed crossing to the jump of a sector label

Use the residual r with the sector carrying the larger boundary label
on r ≤ 0. For a jump in the opposite direction replace r by its negative
and exchange sectors. Subtract the threshold from both integer labels
so the selected boundary values are 1 and 0.
-/
noncomputable section
namespace SquarePeg.SidePasting
open Set Metric
open scoped unitInterval

variable {X : Type*} [MetricSpace X]
variable {r : X → ℝ} {a b : X → ℤ}

structure Data (r : X → ℝ) (a b : X → ℤ) : Prop where
  cont : Continuous r
  high : ContinuousOn a {x | r x ≤ 0}
  low : ContinuousOn b {x | 0 ≤ r x}
  jump : ∀ x, r x = 0 → a x = b x ∨ a x = b x + 1

def left (r : X → ℝ) (a b : X → ℤ) : Set X :=
  {x | (r x ≤ 0 ∧ 1 ≤ a x) ∨ (0 ≤ r x ∧ 1 ≤ b x)}

def right (r : X → ℝ) (a b : X → ℤ) : Set X :=
  {x | (r x ≤ 0 ∧ a x ≤ 0) ∨ (0 ≤ r x ∧ b x ≤ 0)}

def selected (r : X → ℝ) (a b : X → ℤ) : Set X :=
  {x | r x = 0 ∧ a x = 1 ∧ b x = 0}

def zone (r : X → ℝ) (a b : X → ℤ) : Set X :=
  ({x | r x ≤ 0 ∧ a x ≤ 0} ∪ {x | 0 ≤ r x ∧ 1 ≤ b x})ᶜ

omit [MetricSpace X] in
theorem cover (r : X → ℝ) (a b : X → ℤ) (x : X) :
    x ∈ left r a b ∨ x ∈ right r a b := by
  simp only [left,right,mem_setOf_eq]
  rcases le_total (r x) 0 with h | h
  · by_cases ha : 1 ≤ a x
    · exact .inl (.inl ⟨h,ha⟩)
    · exact .inr (.inl ⟨h,by omega⟩)
  · by_cases hb : 1 ≤ b x
    · exact .inl (.inr ⟨h,hb⟩)
    · exact .inr (.inr ⟨h,by omega⟩)

theorem Data.closed_left (d : Data r a b) : IsClosed (left r a b) :=
  (d.high.preimage_isClosed_of_isClosed (isClosed_le d.cont continuous_const)
    (isClosed_Ici (a := (1 : ℤ)))).union
  (d.low.preimage_isClosed_of_isClosed (isClosed_le continuous_const d.cont)
    (isClosed_Ici (a := (1 : ℤ))))

theorem Data.closed_right (d : Data r a b) : IsClosed (right r a b) :=
  (d.high.preimage_isClosed_of_isClosed (isClosed_le d.cont continuous_const)
    (isClosed_Iic (a := (0 : ℤ)))).union
  (d.low.preimage_isClosed_of_isClosed (isClosed_le continuous_const d.cont)
    (isClosed_Iic (a := (0 : ℤ))))

theorem Data.open_zone (d : Data r a b) : IsOpen (zone r a b) :=
  ((d.high.preimage_isClosed_of_isClosed (isClosed_le d.cont continuous_const)
    (isClosed_Iic (a := (0 : ℤ)))).union
  (d.low.preimage_isClosed_of_isClosed (isClosed_le continuous_const d.cont)
    (isClosed_Ici (a := (1 : ℤ))))).isOpen_compl

theorem Data.overlap (d : Data r a b) :
    selected r a b = left r a b ∩ right r a b := by
  ext x
  simp only [left,right,selected,mem_setOf_eq,mem_inter_iff]
  constructor
  · rintro ⟨h,e,f⟩
    exact ⟨.inl ⟨h.le,by omega⟩,.inr ⟨h.ge,by omega⟩⟩
  · rintro ⟨h,k⟩
    have e : r x = 0 := by
      rcases h with ⟨h,s⟩ | ⟨h,s⟩ <;> rcases k with ⟨k,t⟩ | ⟨k,t⟩
      · omega
      · exact le_antisymm h k
      · exact le_antisymm k h
      · omega
    have j := d.jump x e
    exact ⟨e,by omega,by omega⟩

omit [MetricSpace X] in
theorem selected_subset_zone : selected r a b ⊆ zone r a b := by
  simp only [subset_def,selected,zone,mem_setOf_eq,mem_compl_iff,mem_union]
  rintro x ⟨_,h,k⟩ (⟨_,s⟩ | ⟨_,s⟩) <;> omega

def cut (r : X → ℝ) (a b : X → ℤ) (x : X) :=
  infDist x (left r a b) - infDist x (right r a b)

theorem continuous_cut : Continuous (cut r a b) :=
  (continuous_infDist_pt _).sub (continuous_infDist_pt _)

theorem Data.cut_sign (d : Data r a b)
    (l : (left r a b).Nonempty) (k : (right r a b).Nonempty) (x : X) :
    (cut r a b x < 0 ↔ x ∉ right r a b) ∧
    (0 < cut r a b x ↔ x ∉ left r a b) ∧
    (cut r a b x = 0 ↔ x ∈ selected r a b) := by
  rw [d.overlap, mem_inter_iff]
  unfold cut
  by_cases hl : x ∈ left r a b
  · rw [infDist_zero_of_mem hl, zero_sub]
    by_cases hr : x ∈ right r a b
    · simp [hl,hr,infDist_zero_of_mem hr]
    · have h := (d.closed_right.notMem_iff_infDist_pos k).mp hr
      simp [hl,hr,h,h.ne',not_lt.mpr h.le]
  · have hr := (cover r a b x).resolve_left hl
    have h := (d.closed_left.notMem_iff_infDist_pos l).mp hl
    simp [hl,hr,infDist_zero_of_mem hr,h,h.ne',not_lt.mpr h.le]

theorem Data.local_sign (d : Data r a b)
    (l : (left r a b).Nonempty) (k : (right r a b).Nonempty)
    {x : X} (h : x ∈ zone r a b) : 0 < cut r a b x ↔ 0 < r x := by
  rw [(d.cut_sign l k x).2.1]
  simp only [zone,mem_compl_iff,mem_union,mem_setOf_eq] at h
  constructor
  · intro hn
    by_contra! e
    exact h (.inl ⟨e,by
      have q : ¬1 ≤ a x := fun ha => hn (.inl ⟨e,ha⟩)
      omega⟩)
  · rintro hr (⟨ha,_⟩ | hb)
    · exact not_le.mpr hr ha
    · exact h (.inr hb)

/-- Simultaneous jumps above every parameter of a continuum of paths. -/
theorem spanning_jumps [ConnectedSpace X] [CompactSpace X]
    {R : X × I → ℝ} {A B : X × I → ℤ} (d : Data R A B)
    (lo : ∀ x, (x,0) ∉ right R A B) (hi : ∀ x, (x,1) ∉ left R A B) :
    ∃ S : Set (X × I), IsCompact S ∧ IsConnected S ∧
      S ⊆ selected R A B ∧ ∀ x : X, ∃ s : I, (x,s) ∈ S := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have l : (left R A B).Nonempty := ⟨_,(cover _ _ _ _).resolve_right (lo x)⟩
  have k : (right R A B).Nonempty := ⟨_,(cover _ _ _ _).resolve_left (hi x)⟩
  obtain ⟨S,hS,cS,zS,pS⟩ := Exchange.root_projection (cut R A B) continuous_cut
    (fun y => ((d.cut_sign l k _).1.mpr (lo y)).le)
    (fun y => ((d.cut_sign l k _).2.1.mpr (hi y)).le)
  exact ⟨S,hS,cS,fun p hp => (d.cut_sign l k p).2.2.mp (zS p hp),pS⟩

section Path
variable {R : I → ℝ} {A B : I → ℤ}

/-- An actual contact of the prescribed label, strictly between the ends. -/
theorem jump (d : Data R A B)
    (lo : 0 ∉ right R A B) (hi : 1 ∉ left R A B) :
    ∃ s ∈ Ioo (0 : I) 1, R s = 0 ∧ A s = 1 ∧ B s = 0 := by
  have l : (left R A B).Nonempty := ⟨_,(cover _ _ _ _).resolve_right lo⟩
  have k : (right R A B).Nonempty := ⟨_,(cover _ _ _ _).resolve_left hi⟩
  have hn := (d.cut_sign l k _).1.mpr lo
  have hp := (d.cut_sign l k _).2.1.mpr hi
  obtain ⟨s,_,hs⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : I))
    (mem_univ (1 : I)) (continuous_cut (r := R) (a := A) (b := B)).continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hn.le,hp.le⟩)
  exact ⟨s,⟨lt_of_le_of_ne (show (0:I) ≤ s from bot_le)
    (fun e => hn.ne (e.symm ▸ hs)),lt_of_le_of_ne (show s ≤ (1:I) from le_top)
    (fun e => hp.ne' (e ▸ hs))⟩,(d.cut_sign l k _).2.2.mp hs⟩

def bit (x : ℝ) : ℤ := if 0 < x then 1 else 0

/-- Subintervals lie in the sign chart or miss every selected contact. -/
def Adapted (R : I → ℝ) (A B : I → ℤ) (t : ℕ → I) : Prop :=
  ∀ i, Icc (t i) (t (i+1)) ⊆ zone R A B ∨
    Icc (t i) (t (i+1)) ⊆ (selected R A B)ᶜ

theorem subdivision (d : Data R A B) :
    ∃ (t : ℕ → I) (N : ℕ), t 0 = 0 ∧ t N = 1 ∧ Monotone t ∧ Adapted R A B t := by
  let V := fun b : Bool => if b then zone R A B else (selected R A B)ᶜ
  have hV : ∀ b, IsOpen (V b) := by
    rintro (_|_)
    · simpa [V,d.overlap] using (d.closed_left.inter d.closed_right).isOpen_compl
    · exact d.open_zone
  have cov : univ ⊆ ⋃ i, V i := by
    intro x _
    by_cases h : x ∈ selected R A B
    · exact mem_iUnion.mpr ⟨true,selected_subset_zone h⟩
    · exact mem_iUnion.mpr ⟨false,h⟩
  obtain ⟨t,h0,mt,⟨N,hN⟩,ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hV cov
  refine ⟨t,N,h0,hN N le_rfl,mt,fun i => ?_⟩
  obtain ⟨b,hb⟩ := ht i
  cases b
  · exact .inr hb
  · exact .inl hb

open scoped Classical in
def localCount (R : I → ℝ) (A B : I → ℤ) (s t : I) : ℤ :=
  if Icc s t ⊆ zone R A B then bit (R t) - bit (R s) else 0

private theorem same_bit (f : I → ℝ) (hf : Continuous f)
    {s t : I} (h : s ≤ t) (nz : ∀ x ∈ Icc s t, f x ≠ 0) :
    bit (f t) = bit (f s) := by
  have hs := left_mem_Icc.mpr h
  have ht := right_mem_Icc.mpr h
  have no {u v : I} (hu : u ∈ Icc s t) (hv : v ∈ Icc s t)
      (e : ¬0 < f u) (g : 0 < f v) : False := by
    obtain ⟨x,hx,hz⟩ := isPreconnected_Icc.intermediate_value hu hv hf.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨le_of_not_gt e,g.le⟩)
    exact nz x hx hz
  unfold bit
  split_ifs with p q q
  · rfl
  · exact (no hs ht q p).elim
  · exact (no ht hs p q).elim
  · rfl

theorem signed_balance (d : Data R A B)
    (l : (left R A B).Nonempty) (k : (right R A B).Nonempty)
    {t : ℕ → I} (N : ℕ) (mt : Monotone t) (ad : Adapted R A B t) :
    ∑ i ∈ Finset.range N, localCount R A B (t i) (t (i+1)) =
      bit (cut R A B (t N)) - bit (cut R A B (t 0)) := by
  let f := fun i => bit (cut R A B (t i))
  have step (i : ℕ) : localCount R A B (t i) (t (i+1)) = f (i+1) - f i := by
    have h := mt (Nat.le_succ i)
    unfold localCount
    split
    · rename_i hsub
      simp only [f,bit,d.local_sign l k (hsub (left_mem_Icc.mpr h)),
        d.local_sign l k (hsub (right_mem_Icc.mpr h))]
    · rename_i hn
      have he := same_bit (cut R A B) continuous_cut h
        (fun x hx hz => (ad i |>.resolve_left hn) hx ((d.cut_sign l k x).2.2.mp hz))
      exact (sub_eq_zero.mpr he).symm
  simp_rw [step]
  rw [Finset.sum_range_sub]

/-- The signed sum is independent of the adapted subdivision. A zero
at a shared endpoint is assigned to the nonpositive side in both pieces,
so intervals of contacts are allowed. -/
theorem signed_sum (d : Data R A B)
    (lo : 0 ∉ right R A B) (hi : 1 ∉ left R A B)
    {t : ℕ → I} {N : ℕ} (h0 : t 0 = 0) (hN : t N = 1)
    (mt : Monotone t) (ad : Adapted R A B t) :
    ∑ i ∈ Finset.range N, localCount R A B (t i) (t (i+1)) = 1 := by
  have l : (left R A B).Nonempty := ⟨_,(cover _ _ _ _).resolve_right lo⟩
  have k : (right R A B).Nonempty := ⟨_,(cover _ _ _ _).resolve_left hi⟩
  rw [signed_balance d l k N mt ad]
  simp [bit,h0,hN,(d.cut_sign l k _).2.1.mpr hi,
    not_lt.mpr ((d.cut_sign l k _).1.mpr lo).le]

theorem signed_sum_reverse (d : Data R A B)
    (lo : 0 ∉ left R A B) (hi : 1 ∉ right R A B)
    {t : ℕ → I} {N : ℕ} (h0 : t 0 = 0) (hN : t N = 1)
    (mt : Monotone t) (ad : Adapted R A B t) :
    ∑ i ∈ Finset.range N, localCount R A B (t i) (t (i+1)) = -1 := by
  have l : (left R A B).Nonempty := ⟨_,(cover _ _ _ _).resolve_right hi⟩
  have k : (right R A B).Nonempty := ⟨_,(cover _ _ _ _).resolve_left lo⟩
  rw [signed_balance d l k N mt ad]
  simp [bit,h0,hN,(d.cut_sign l k _).2.1.mpr lo,
    not_lt.mpr ((d.cut_sign l k _).1.mpr hi).le]

/-- For a downward jump use negated labels, keeping the original
residual. Here the exterior label is one below the interior at a
selected hit, and the selected values are −1 and 0. -/
theorem downward (hR : Continuous R)
    (ha : ContinuousOn A {x | R x ≤ 0}) (hb : ContinuousOn B {x | 0 ≤ R x})
    (hj : ∀ x, R x = 0 → A x = B x ∨ A x = B x - 1)
    (lo : 0 ∉ left R (-A) (-B)) (hi : 1 ∉ right R (-A) (-B)) :
    ∃ (t : ℕ → I) (N : ℕ), t 0 = 0 ∧ t N = 1 ∧ Monotone t ∧
      Adapted R (-A) (-B) t ∧
      ∑ i ∈ Finset.range N, localCount R (-A) (-B) (t i) (t (i+1)) = -1 := by
  have d : Data R (-A) (-B) := ⟨hR, ha.neg, hb.neg, by
    intro x hx
    simp only [Pi.neg_apply]
    specialize hj x hx
    omega⟩
  obtain ⟨t,N,h0,hN,mt,ad⟩ := subdivision d
  exact ⟨t,N,h0,hN,mt,ad,signed_sum_reverse d lo hi h0 hN mt ad⟩

end Path
end SquarePeg.SidePasting
