import SquarePeg.ArcReturnTogether

/-! A single compact paired family, covering the exterior gap band,
retaining both genuine side returns and the median rule. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real
open scoped unitInterval

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}

abbrev DualData := (ℝ × Circle) × MarkData

def outerA (γ : Circle → ℂ) (p : DualData) := γ p.1.2
def outerB (γ : Circle → ℂ) (p : DualData) := γ (rot p.1.2 p.1.1)
def innerU (γ : Circle → ℂ) (p : DualData) := start γ p.2
def innerV (γ : Circle → ℂ) (p : DualData) := finish γ p.2

def Paired (γ : Circle → ℂ) (ρ : ℂ → ℝ) (dir : Bool) (p : DualData) :=
  let A := outerA γ p
  let B := outerB γ p
  let U := innerU γ p
  let V := innerV γ p
  Opposed ρ U V A B ∧
  ∃ k, γ k = third A B ∧ AlignedMarks γ ρ dir p.1.2 (rot p.1.2 p.1.1) k
    p.2.1.1 p.2.1.2 p.2.2

theorem pair_band (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2)))
    {l r : ℝ} (lp : 0 < l) (lh : l ≤ 1/2) (rh : 1/2 ≤ r) (rp : r < 1) :
    ∃ (dir : Bool) (K : Set DualData), IsCompact K ∧ IsConnected K ∧
      (∀ p ∈ K, p.1.1 ∈ Icc l r ∧ Paired γ ρ dir p) ∧
      (∀ t ∈ Icc l r, ∃ p ∈ K, p.1.1 = t) ∧
      ((∀ p ∈ K, FirstBlock (innerU γ p) (innerV γ p) (outerA γ p) (outerB γ p)) ∨
       (∀ p ∈ K, SecondBlock (innerU γ p) (innerV γ p) (outerA γ p) (outerB γ p))) := by
  obtain ⟨T,ct,nt,e,onto⟩ := exterior_band c inj cr bd miss wrap lp lh rh rp
  haveI : CompactSpace T := isCompact_iff_compactSpace.mp ct
  haveI : ConnectedSpace T := isConnected_iff_connectedSpace.mp nt
  let a := fun t : T => t.val.2
  let b := fun t : T => rot t.val.2 t.val.1.val
  have ca : Continuous a := continuous_snd.comp continuous_subtype_val
  have cb : Continuous b := rot_c ca
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have ne (t : T) : a t ≠ b t :=
    (rot_ne _ (Icc_subset_Ioo lp rp t.val.1.property)).symm
  obtain ⟨dir,k,K,_,hk,ck,nk,m,pr,blk⟩ := pair_family c inj cr pos bd miss wrap ca cb ne
    (fun t => e _ t.property)
  let f := fun p : T × MarkData => ((p.1.val.1.val,p.1.val.2),p.2)
  have cf : Continuous f :=
    ((continuous_subtype_val.comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_fst))).prodMk (ca.comp continuous_fst)).prodMk
        continuous_snd
  refine ⟨dir,f '' K,ck.image cf,nk.image f cf.continuousOn,?_,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨p.1.val.1.property,(m p hp).2,k p.1,hk p.1,(m p hp).1⟩
  · intro t ht
    obtain ⟨z,hz⟩ := onto ⟨t,ht⟩
    let a : T := ⟨(⟨t,ht⟩,z),hz⟩
    obtain ⟨j,hj⟩ := pr a
    exact ⟨f (a,j),⟨_,hj,rfl⟩,rfl⟩
  rcases blk with h|h
  · left
    rintro _ ⟨p,hp,rfl⟩
    exact h p hp
  right
  rintro _ ⟨p,hp,rfl⟩
  exact h p hp

theorem band_switch_or_lock (c : Continuous γ) {K : Set DualData} (n : IsPreconnected K)
    {dir : Bool} (m : ∀ p ∈ K, Paired γ ρ dir p) :
    (∃ p ∈ K, SharesBoth (innerU γ p) (innerV γ p) (outerA γ p) (outerB γ p)) ∨
      Locked K (innerU γ) (innerV γ) (outerA γ) (outerB γ) := by
  by_cases d : ∃ p ∈ K, SharesBoth (innerU γ p) (innerV γ p) (outerA γ p) (outerB γ p)
  · exact .inl d
  push_neg at d
  have a : Continuous fun p : DualData => p.1.2 := continuous_snd.comp continuous_fst
  have u : Continuous fun p : DualData => p.2.1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_snd)
  exact .inr (role_lock (c.comp u) (c.comp (rot_c u
    (continuous_fst.comp (continuous_fst.comp continuous_snd)))) (c.comp a)
    (c.comp (rot_c a (continuous_fst.comp continuous_fst))) n (fun p hp => (m p hp).1) d)

theorem band_floor (c : Continuous γ) {K : Set DualData} (ck : IsCompact K)
    (ne : K.Nonempty) {dir : Bool} (m : ∀ p ∈ K, Paired γ ρ dir p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K,
      δ ≤ ‖innerV γ p - innerU γ p‖ ∧ δ ≤ ‖outerB γ p - outerA γ p‖ := by
  have a : Continuous fun p : DualData => p.1.2 := continuous_snd.comp continuous_fst
  have u : Continuous fun p : DualData => p.2.1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_snd)
  let f := fun p => min ‖innerV γ p - innerU γ p‖ ‖outerB γ p - outerA γ p‖
  have cf : Continuous f :=
    ((c.comp (rot_c u (continuous_fst.comp (continuous_fst.comp continuous_snd)))).sub
      (c.comp u)).norm.min ((c.comp (rot_c a (continuous_fst.comp continuous_fst))).sub
        (c.comp a)).norm
  obtain ⟨p,hp,b⟩ := ck.exists_isMinOn ne cf.continuousOn
  have t := (m p hp).1
  exact ⟨f p,lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr t.1.symm))
    (norm_pos_iff.mpr (sub_ne_zero.mpr t.2.1.symm)),fun _ k => le_min_iff.mp (b k)⟩
end SquarePeg.ArcReturn
