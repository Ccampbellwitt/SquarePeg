import SquarePeg.ClipExtension
import SquarePeg.JumpExtension

/-!
# Carrying an arbitrary bottom count across a filled comparison

There is no restriction on the number of bottom contacts or their local
structure. An integer jump with nonzero total index cannot be constant on
the bottom trace of every component of the full zero set.
-/
noncomputable section
namespace SquarePeg.Transport
open Set LocalDegree
open scoped unitInterval

abbrev Disk := I × I
def edge (x : I) : Disk := (0,x)

theorem edge_cont : Continuous edge := continuous_const.prodMk continuous_id

theorem disk_lift : Liftable Disk := by
  let H := fun x : I × Disk => (σ x.1 * x.2.1, σ x.1 * x.2.2)
  apply Exchange.contraction_lift H _ (0,0)
  · intro x
    simp [H]
  · intro x
    simp [H]
  · have c := unitInterval.continuous_symm.comp
      (continuous_fst (X := I) (Y := Disk))
    apply Continuous.prodMk <;> apply Continuous.subtype_mk
    · exact (continuous_subtype_val.comp c).mul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    · exact (continuous_subtype_val.comp c).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

variable {R : Disk → ℝ}

private theorem along (c : Continuous R) (P : Potential R)
    {f : I → Disk} (cf : Continuous f) (miss : ∀ x, R (f x) ≠ 0) :
    P.value (f 0) = P.value (f 1) := by
  have h := (P.pull f cf).index_zero (c.comp cf) isPreconnected_univ
    (mem_univ 0) (mem_univ 1) (fun z _ => False.elim (miss z z.property))
  exact sub_eq_zero.mp h

theorem vanish (c : Continuous R) (P : Potential R)
    (sides : ∀ u, ∀ x ∈ ({0,1} : Set I), R (u,x) ≠ 0)
    (top : ∀ x, R (1,x) ≠ 0) :
    (P.pull edge edge_cont).index 0 1 = 0 := by
  have e (x) (hx : x ∈ ({0,1} : Set I)) :=
    along c P (f := fun u => (u,x)) (continuous_id.prodMk continuous_const)
      (fun u => sides u x hx)
  have v := along c P (f := fun x => (1,x))
    (continuous_const.prodMk continuous_id) top
  exact sub_eq_zero.mpr ((e 0 (by simp)).trans (v.trans (e 1 (by simp)).symm))

theorem varies (c : Continuous R)
    (sides : ∀ u, ∀ x ∈ ({0,1} : Set I), R (u,x) ≠ 0)
    (top : ∀ x, R (1,x) ≠ 0)
    (P : Potential (R ∘ edge)) (idx : P.index 0 1 ≠ 0) :
    ∃ z w : Zeros R, z.val.1 = 0 ∧ w.val.1 = 0 ∧ w ∈ connectedComponent z ∧
      P.neg z.val.2 - P.pos z.val.2 ≠ P.neg w.val.2 - P.pos w.val.2 := by
  by_contra! same
  haveI : CompactSpace (Zeros R) :=
    isCompact_iff_compactSpace.mp (isClosed_eq c continuous_const).isCompact
  let S := {z : Zeros R | z.val.1 = 0}
  have k : IsCompact S :=
    (isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const).isCompact
  have eq (z : Zeros R) (hz : z ∈ S) : R (edge z.val.2) = 0 := by
    have e : edge z.val.2 = z.val := Prod.ext (Eq.symm hz) rfl
    rw [e,z.property]
  have cs : ContinuousOn (fun z : Zeros R => P.neg z.val.2 - P.pos z.val.2) S := by
    have a := (continuous_snd (X := I) (Y := I)).comp
      (continuous_subtype_val (p := fun x => R x = 0))
    exact (P.cn.comp a.continuousOn fun z m => (eq z m).le).sub
      (P.cp.comp a.continuousOn fun z m => (eq z m).ge)
  obtain ⟨g,cg,e⟩ := extend_on_components k cs (fun z m w n t => same z w m n t)
  obtain ⟨Q,q⟩ := disk_lift.realize c cg
  apply idx
  refine (P.unique (Q.pull edge edge_cont) (c.comp edge_cont) 0 1 ?_).trans
    (vanish c Q sides top)
  intro z
  let x : Zeros R := ⟨edge z,z.property⟩
  exact ((q x).trans (e (show x ∈ S from rfl))).symm

end SquarePeg.Transport
