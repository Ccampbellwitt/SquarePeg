import SquarePeg.ArcReturnCompass

/-! A threshold on the full gap cylinder, with a possibly singular
phase at each collapsed end. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence RelativePhase Filter
open scoped Topology unitInterval
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}

theorem late_level {L : ℝ × Circle → ℝ} (cl : Continuous L)
    (hi : ∀ z, 0 < L (1,z)) :
    ∃ r : ℝ, 1/2 ≤ r ∧ r < 1 ∧ ∀ z, 0 < L (r,z) := by
  have sub : ({(1:ℝ)} : Set ℝ) ×ˢ (univ : Set Circle) ⊆ {p | 0 < L p} := by
    rintro ⟨t,z⟩ ⟨h,_⟩
    change t = 1 at h
    subst t
    exact hi z
  obtain ⟨U,V,op,_,a,b,g⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (isOpen_lt continuous_const cl) sub
  obtain ⟨δ,dp,w⟩ := Metric.isOpen_iff.mp op _ (a (mem_singleton _))
  let d := min (1/2) (δ/2)
  have pos : 0 < d := lt_min (by norm_num) (half_pos dp)
  have m : 1-d ∈ U := by
    apply w
    rw [Metric.mem_ball,Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos pos]
    exact (min_le_right _ _).trans_lt (half_lt_self dp)
  exact ⟨1-d,by linarith [show d ≤ 1/2 from min_le_left _ _],
    sub_lt_self _ pos,fun z => g (show (1-d,z) ∈ U ×ˢ V from ⟨m,b (mem_univ z)⟩)⟩

def orbit (p : ℝ × Circle) : PairSpace := (p.2,rot p.2 p.1)
theorem orbit_c : Continuous orbit :=
  continuous_snd.prodMk (rot_c continuous_snd continuous_fst)

theorem phase_on (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    {X : Type*} [TopologicalSpace X] {p : X → ℝ × Circle}
    (cp : Continuous p) (nz : ∀ x, (p x).1 ∈ Ioo (0:ℝ) 1) :
    Continuous (fun x => phase γ ρ (orbit (p x))) := by
  apply continuous_bearing (f := fun x =>
    residual ρ (γ (orbit (p x)).1) (γ (orbit (p x)).2))
  · obtain ⟨u,v⟩ := values_c c cr
    exact ((Complex.continuous_ofReal.comp u).add
      ((Complex.continuous_ofReal.comp v).mul continuous_const)).comp (orbit_c.comp cp)
  intro x e
  exact miss (square_of_zero bd (mem_range_self _) (mem_range_self _)
    (inj.ne (rot_ne (p x).2 (nz x))) e)

def PhaseSet (γ : Circle → ℂ) (ρ : ℂ → ℝ) (C : Set PairSpace) :=
  IsCompact C ∧ IsConnected C ∧ (∀ p ∈ C, p.1 ≠ p.2) ∧
    Essential (∅ : Set ↥C) (fun p => phase γ ρ p.val)

theorem front (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ)) (wrap : Essential ∅ (test γ ρ (1/2)))
    {L : ℝ × Circle → ℝ} (cl : Continuous L)
    (lo : ∀ z, L (0,z) < 0) (hi : ∀ z, 0 < L (1,z)) :
    ∃ C, PhaseSet γ ρ C ∧ ∀ p ∈ C, ∃ h ∈ Ioo (0:ℝ) 1,
      p.2 = rot p.1 h ∧ L (h,p.1) = 0 := by
  obtain ⟨r,rh,rp,best⟩ := late_level cl hi
  let J := Icc ((1:ℝ)/2) r
  haveI : ConnectedSpace J := isConnected_iff_connectedSpace.mp (isConnected_Icc rh)
  let A := fun p : J × Circle => (p.1.val,p.2)
  have ca : Continuous A := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have up : Continuous fun x => phase γ ρ (orbit (A x)) :=
    phase_on c inj cr bd miss ca (fun x =>
      ⟨lt_of_lt_of_le (by norm_num) x.1.property.1,x.1.property.2.trans_lt rp⟩)
  have e : Essential ∅ (test γ ρ r) := essential_homotopy wrap _ up
    ⟨1/2,le_rfl,rh⟩ ⟨r,rh,le_rfl⟩ (fun _ => rfl) (fun _ => rfl) (fun _ _ h => h.elim)
  let F := fun p : I × Circle => (p.1.val*r,p.2)
  have cf : Continuous F := ((continuous_subtype_val.comp continuous_fst).mul
    continuous_const).prodMk continuous_snd
  let H := fun x => phase γ ρ (orbit (F x))
  let S := {x | 0 ≤ L (F x)}
  have gap (x : I × Circle) (h : x ∈ S) : (F x).1 ∈ Ioo (0:ℝ) 1 := by
    have p : 0 ≤ r := by linarith
    refine ⟨lt_of_le_of_ne (mul_nonneg x.1.property.1 p) ?_,
      (mul_le_of_le_one_left p x.1.property.2).trans_lt rp⟩
    intro eq
    have z : F x = (0,x.2) := Prod.ext eq.symm rfl
    change 0 ≤ L (F x) at h
    rw [z] at h
    exact (not_le.mpr (lo _)) h
  have hc : ContinuousOn H S := by
    rw [continuousOn_iff_continuous_restrict]
    exact phase_on c inj cr bd miss (cf.comp continuous_subtype_val) (fun x => gap _ x.property)
  have he : Essential ∅ (fun z => H (1,z)) := by
    simpa [H,F,phase,orbit,test] using e
  obtain ⟨B,k,n,sub,w⟩ := level_essential id continuous_id (L ∘ F) (cl.comp cf) 0
    (fun z => by simpa [F] using (lo z).le) (fun z => by simpa [F] using (best z).le) H hc he
  letI : CompactSpace ↥B := isCompact_iff_compactSpace.mp k
  letI : ConnectedSpace ↥B := isConnected_iff_connectedSpace.mp n
  let d := fun x : ↥B => orbit (F x.val)
  have cd : Continuous d := orbit_c.comp (cf.comp continuous_subtype_val)
  have v (x : ↥B) : (F x.val).1 ∈ Ioo (0:ℝ) 1 := gap _ (sub x.val x.property).1.ge
  refine ⟨range d,⟨isCompact_range cd,isConnected_range cd,?_,
    essential_image w d cd (phase γ ρ) (fun _ => rfl)⟩,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (rot_ne _ (v x)).symm
  rintro _ ⟨x,rfl⟩
  exact ⟨_,v x,rfl,(sub _ x.property).1⟩
end SquarePeg.ArcReturn
