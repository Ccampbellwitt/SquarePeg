import SquarePeg.ArcReturnWeighted

/-! A level separating two ends of a cylinder inherits the phase
obstruction even when the phase is defined only on the outer side. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence RelativePhase
open scoped Topology unitInterval

theorem level_essential {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (P : I × Circle → Y) (cp : Continuous P)
    (a : Y → ℝ) (ca : Continuous a) (t : ℝ)
    (lo : ∀ z, a (P (0,z)) ≤ t) (hi : ∀ z, t ≤ a (P (1,z)))
    (H : Y → Circle) (ch : ContinuousOn H {p | t ≤ a p})
    (he : Essential ∅ (fun z => H (P (1,z)))) :
    ∃ C : Set Y, IsCompact C ∧ IsConnected C ∧ (∀ p ∈ C, a p = t ∧ p ∈ range P) ∧
      Essential (∅ : Set ↥C) (fun p => H p.val) := by
  classical
  let E := {x | t ≤ a (P x)}
  let D := {x | a (P x) ≤ t}
  have ce : IsClosed E := isClosed_le continuous_const (ca.comp cp)
  have cd : IsClosed D := isClosed_le (ca.comp cp) continuous_const
  let S := E ∩ D
  have cs : IsClosed S := ce.inter cd
  have co : ContinuousOn (H ∘ P) E := ch.comp cp.continuousOn (fun _ h => h)
  have obs : Essential (∅ : Set ↥S) (fun x => H (P x.val)) := by
    rintro ⟨l,cl,eq,_⟩
    obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq cs (⟨l,cl⟩ : C(↥S,ℝ))
    let F := E.piecewise (H ∘ P) (fun x => Circle.exp (g x))
    have matchS (x : I × Circle) (hx : x ∈ S) : Circle.exp (g x) = H (P x) := by
      have q : g x = l ⟨x,hx⟩ := DFunLike.congr_fun hg ⟨x,hx⟩
      rw [q,eq]
    have cont : Continuous F := by
      apply continuous_piecewise
      · intro x hx
        rw [frontier_eq_closure_inter_closure,ce.closure_eq] at hx
        have sub : Eᶜ ⊆ D := fun p hp => (lt_of_not_ge (show ¬t ≤ a (P p) from hp)).le
        exact (matchS x ⟨hx.1,closure_minimal sub cd hx.2⟩).symm
      · rwa [ce.closure_eq]
      · exact (Circle.exp.continuous.comp g.continuous).continuousOn
    have end1 (z : Circle) : F (1,z) = H (P (1,z)) := by
      have m : ((1:I),z) ∈ E := hi z
      simp [F,m]
    have end0 (z : Circle) : F (0,z) = Circle.exp (g (0,z)) := by
      by_cases m : ((0:I),z) ∈ E
      · simpa [F,m] using (matchS (0,z) ⟨m,lo z⟩).symm
      simp [F,m]
    have base := essential_homotopy he F cont 1 0 end1 end0 (fun _ _ e => e.elim)
    exact base ⟨_,g.continuous.comp (continuous_const.prodMk continuous_id),fun _ => rfl,
      fun _ e => e.elim⟩
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp cs.isCompact
  have cg : Continuous (fun x : ↥S => H (P x.val)) :=
    continuousOn_iff_continuous_restrict.mp (co.mono inter_subset_left)
  obtain ⟨x,hx⟩ := essential_component obs cg
  let A := connectedComponent x
  letI : CompactSpace ↥A := isCompact_iff_compactSpace.mp
    (isClosed_connectedComponent (x := x)).isCompact
  letI : ConnectedSpace ↥A := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let j := fun y : ↥A => P y.val.val
  have cj : Continuous j := cp.comp (continuous_subtype_val.comp continuous_subtype_val)
  refine ⟨range j,isCompact_range cj,isConnected_range cj,?_,essential_image hx j cj H (fun _ => rfl)⟩
  rintro _ ⟨w,rfl⟩
  exact ⟨le_antisymm w.val.property.2 w.val.property.1,⟨w.val.val,rfl⟩⟩

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}

def chord (γ : Circle → ℂ) (p : PairSpace) := dist (γ p.1) (γ p.2)
def phase (γ : Circle → ℂ) (ρ : ℂ → ℝ) (p : PairSpace) :=
  bearing (residual ρ (γ p.1) (γ p.2))

theorem chord_c (c : Continuous γ) : Continuous (chord γ) :=
  (c.comp continuous_fst).dist (c.comp continuous_snd)

theorem separated_phase (c : Continuous γ) (cr : Continuous ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (miss : ¬ Exchange.HasCenteredSquare (range γ))
    {t : ℝ} (tp : 0 < t) :
    ContinuousOn (phase γ ρ) {p | t ≤ chord γ p} := by
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_bearing (f := fun p : ↥{p | t ≤ chord γ p} =>
    residual ρ (γ p.val.1) (γ p.val.2))
  · obtain ⟨u,v⟩ := values_c c cr
    exact ((Complex.continuous_ofReal.comp u).add
      ((Complex.continuous_ofReal.comp v).mul continuous_const)).comp continuous_subtype_val
  intro p a
  have ne : γ p.val.2 ≠ γ p.val.1 := (dist_pos.mp (tp.trans_le p.property)).symm
  exact miss (square_of_zero bd (mem_range_self _) (mem_range_self _) ne a)

def halfSweep (b : Bool) (p : I × Circle) : PairSpace :=
  (p.2,rot p.2 (if b then p.1.val/2 else 1-p.1.val/2))

theorem halfSweep_c (b : Bool) : Continuous (halfSweep b) := by
  apply continuous_snd.prodMk
  apply rot_c continuous_snd
  cases b <;> simp only [if_true,Bool.false_eq_true,if_false] <;> fun_prop

def Carrier (γ : Circle → ℂ) (ρ : ℂ → ℝ) (t : ℝ) (b : Bool) (C : Set PairSpace) :=
  IsCompact C ∧ IsConnected C ∧ (∀ p ∈ C, chord γ p = t ∧ p ∈ range (halfSweep b)) ∧
    Essential (∅ : Set ↥C) (fun p => phase γ ρ p.val)

theorem fixed_length_carrier (c : Continuous γ) (cr : Continuous ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : Essential ∅ (test γ ρ (1/2)))
    {t : ℝ} (tp : 0 < t) (sm : ∀ z, t ≤ dist (γ z) (γ (rot z (1/2)))) (b : Bool) :
    ∃ C, Carrier γ ρ t b C := by
  have u (z : Circle) : halfSweep b (1,z) = (z,rot z (1/2)) := by
    cases b <;> norm_num [halfSweep]
  have v (z : Circle) : halfSweep b (0,z) = (z,z) := by
    cases b <;> simp [halfSweep,rot,Circle.exp_two_pi]
  apply level_essential (halfSweep b) (halfSweep_c b) (chord γ) (chord_c c) t
    (fun z => by rw [v]; simpa [chord] using tp.le)
    (fun z => by rw [u]; exact sm z) _ (separated_phase c cr bd miss tp)
  simp_rw [u]
  exact wrap
end SquarePeg.ArcReturn
