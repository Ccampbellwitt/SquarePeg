import Mathlib
import SquarePeg.OuterArc

/-!
# Relative angular obstruction on a separating set

The parameter space T may be a continuum with no paths. A relative
obstruction on one X-slice survives on the intersection of two closed
sets separating that slice from another. A phase supported in an open
region can then be localized, keeping the prescribed boundary values.
-/

namespace SquarePeg.AngularTransfer

open Set RelativePhase

variable {X T : Type*} [MetricSpace X] [CompactSpace X]
  [MetricSpace T] [PreconnectedSpace T]

/-- The overlap contains the fixed locus. This is harmless in applications
since one can adjoin that locus to both sides of a closed cover. -/
theorem transfer_on_overlap {E D : Set (T × X)} {Z : Set X}
    {H : T × X → Circle} {a b : T}
    (hE : IsClosed E) (hD : IsClosed D) (hcov : ∀ p, p ∈ E ∨ p ∈ D)
    (ha : ∀ x, (a,x) ∈ E) (hb : ∀ x, (b,x) ∈ D)
    (hc : Continuous H) (hz : ∀ t, ∀ z ∈ Z, (t,z) ∈ E ∩ D ∧ H (t,z) = 1)
    (he : Essential Z (fun x => H (a,x))) :
    Essential {p : ↥(E ∩ D) | p.val.2 ∈ Z} (fun p => H p.val) := by
  classical
  rintro ⟨l,hl,el,zl⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq (hE.inter hD)
    (⟨l,hl⟩ : C(↥(E ∩ D), ℝ))
  have eq (p : T × X) (hp : p ∈ E ∩ D) : g p = l ⟨p,hp⟩ :=
    DFunLike.congr_fun hg ⟨p,hp⟩
  have agree (p : T × X) (hp : p ∈ E ∩ D) : H p = Circle.exp (g p) := by
    rw [eq p hp]
    exact (el ⟨p,hp⟩).symm
  let P := E.piecewise H (fun p => Circle.exp (g p))
  have hp : Continuous P := by
    apply continuous_piecewise
    · intro p h
      rw [frontier_eq_closure_inter_closure,hE.closure_eq] at h
      have hs : Eᶜ ⊆ D := fun q hq => (hcov q).resolve_left hq
      exact agree p ⟨h.1,closure_minimal hs hD h.2⟩
    · exact hc.continuousOn
    · exact (Circle.exp.continuous.comp g.continuous).continuousOn
  have left (p : T × X) (h : p ∈ E) : P p = H p := by
    simp only [P,Set.piecewise,if_pos h]
  have right (x : X) : P (b,x) = Circle.exp (g (b,x)) := by
    by_cases h : (b,x) ∈ E
    · exact (left _ h).trans (agree _ ⟨h,hb x⟩)
    · simp only [P,Set.piecewise,if_neg h]
  have rel (t : T) (z : X) (h : z ∈ Z) : P (t,z) = H (a,z) :=
    (left _ (hz t z h).1.1).trans ((hz t z h).2.trans (hz a z h).2.symm)
  have bad : Essential Z (fun x => Circle.exp (g (b,x))) :=
    essential_homotopy he P hp a b (fun x => left _ (ha x)) right rel
  refine bad ⟨fun x => g (b,x), g.continuous.comp (continuous_const.prodMk continuous_id),
    fun _ => rfl, ?_⟩
  intro z h
  exact (eq _ (hz b z h).1).trans (zl ⟨(b,z),(hz b z h).1⟩ h)

omit [CompactSpace X] in
/-- Keep all integer boundary corrections. The support can be restricted
to any closed set P containing U, with zero normalization on P outside U. -/
theorem localize_support {Z P U : Set X} {F : X → Circle}
    (he : Essential Z F) (hp : IsClosed P) (hu : IsOpen U)
    (hs : U ⊆ P) (hd : Disjoint Z U) (hoff : ∀ p ∉ U, F p = 1) :
    Essential {p : P | p.val ∉ U} (fun p => F p.val) := by
  classical
  rintro ⟨l,hl,el,zl⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq hp (⟨l,hl⟩ : C(↥P, ℝ))
  have eq (p : X) (h : p ∈ P) : g p = l ⟨p,h⟩ := DFunLike.congr_fun hg ⟨p,h⟩
  let f := U.piecewise (fun p => g p) (fun _ => (0 : ℝ))
  have hf : Continuous f := by
    apply continuous_piecewise
    · intro p h
      rw [frontier_eq_closure_inter_closure,hu.isClosed_compl.closure_eq] at h
      have hP := closure_minimal hs hp h.1
      exact (eq p hP).trans (zl ⟨p,hP⟩ h.2)
    · exact g.continuous.continuousOn
    · exact continuous_const.continuousOn
  refine he ⟨f,hf,?_,?_⟩
  · intro p
    by_cases h : p ∈ U
    · simp only [f,Set.piecewise,if_pos h,eq p (hs h)]
      exact el ⟨p,hs h⟩
    · simp only [f,Set.piecewise,if_neg h,Circle.exp_zero,hoff p h]
  · intro z h
    simp only [f,Set.piecewise,if_neg (Set.disjoint_left.mp hd h)]

/-- One compact connected subset of the localized overlap reaches both
boundary rays and all intermediate directions. The supplied functions
are the angular coordinates on the closed support. -/
theorem supported_rays {Z P U : Set X} {F : X → Circle}
    (he : Essential Z F) (hp : IsClosed P) (hu : IsOpen U)
    (hs : U ⊆ P) (hd : Disjoint Z U) (hoff : ∀ p ∉ U, F p = 1)
    {x y : ↥P → ℝ} (hx : Continuous x) (hy : Continuous y)
    (up : ∀ p, 0 ≤ y p) (miss : ∀ p, y p = 0 → x p ≠ 0)
    (edge : ∀ p : P, p.val ∉ U → y p = 0)
    (phase : ∀ p : P, F p.val = Circle.exp (OuterArc.angle (x p) (y p))) :
    ∃ C : Set ↥P, IsCompact C ∧ IsConnected C ∧
      (∃ a ∈ C, y a = 0 ∧ x a < 0) ∧ (∃ b ∈ C, y b = 0 ∧ 0 < x b) ∧
      ∀ r : ℝ, ∃ p ∈ C, 0 < y p ∧ x p = r * y p := by
  letI : CompactSpace ↥P := isCompact_iff_compactSpace.mp hp.isCompact
  apply OuterArc.outward_rays hx hy up miss
  have h := localize_support he hp hu hs hd hoff
  rintro ⟨l,hl,el,zl⟩
  exact h ⟨l,hl,fun p => (el p).trans (phase p).symm,fun p hp' => zl p (edge p hp')⟩

end SquarePeg.AngularTransfer
