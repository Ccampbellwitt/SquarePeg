import SquarePeg.ChosenBranch
import SquarePeg.ExteriorBarrier
import SquarePeg.HeightReturn


/-!
# Crossing the line through the missing corner and the anchor

Prescribe the transverse coordinate of a point at the depth of C.
It can depend on the marks to either side of C and arbitrarily many
additional controls. The collinearities project onto all controls.
-/

namespace SquarePeg.Support
open Set Spokes Exchange RelativePhase
open scoped unitInterval

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {rev : Bool}
  {n : Circle} {Q : ℂ} {C : I → ℂ} {W : ℝ} {K : Set Mark}

theorem Barrier.ends (h : Barrier γ ρ rev n Q C W K) (d : Defining γ ρ)
    (x : K) (e : x.val.2 = 0 ∨ x.val.2 = 1) : depth n (x.val.1-Q) = 0 := by
  have c : depth n (C x.val.2-Q) = -W := by
    rcases e with eq|eq
    · rw [eq]; exact h.left
    · rw [eq]; exact h.right
  have a := (h.strip _ ((d.zero _).mpr (h.corners _ x.property).1).ge).2
  have b := (h.strip _ ((d.zero _).mpr (h.corners _ x.property).2).ge).1
  rw [corner_depth,c] at b
  linarith [h.out _ x.property]


theorem Frame.return_branch (f : Frame γ ρ rev n Q C W) (d : Defining γ ρ)
    (hγ : Continuous γ) (inj : Function.Injective γ) {q : ℝ} (nz : q ≠ 0) :
    ∃ A : I → ℂ, (∀ s, A s ∈ range γ) ∧ Continuous A ∧
      ReturnBranch (outward n Q ∘ C) (outward n Q ∘ A) q := by
  let R := outward n Q
  have cr : Continuous R := outward_cont n Q
  obtain ⟨A,ca,start,finish,mem,disj,v,hv,av⟩ := f.branch_for d hγ inj nz
  have lo (t) (ht : t ∈ Ioo (0:I) 1) : (R (A 1)).re < (R (C t)).re :=
    lt_of_eq_of_lt finish (f.interior _ ht)
  exact ⟨A,mem,ca,cr.comp ca,by simp [start,outward],lo,
    fun t ht s e => disj t ht s (outward_injective n Q e),nz,v,hv,av⟩

/-- A compact connected family of pairs bracketing C at its depth,
with a prescribed height on the line through P and Q. -/
theorem Barrier.track (h : Barrier γ ρ rev n Q C W K) (d : Defining γ ρ)
    (hγ : Continuous γ) (inj : Function.Injective γ) {q : ℝ} (nz : q ≠ 0)
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [ConnectedSpace Y]
    (F : Y × Mark × ℂ × ℂ → ℝ) (cf : Continuous F) :
    ∃ S : Set (Y × Mark × ℂ × ℂ), IsCompact S ∧ IsConnected S ∧
      (∀ z ∈ S, let p := z.2.1
                 let U := z.2.2.1
                 let V := z.2.2.2
                 let R := outward n Q
                 p ∈ K ∧ U ∈ range γ ∧ V ∈ range γ ∧ 0 < (R p.1).re ∧ p.2 ∈ Ioo (0:I) 1 ∧
                 (R U).re = (R (C p.2)).re ∧ (R V).re = (R (C p.2)).re ∧
                 q * (R (C p.2)).im < q * (R U).im ∧ q * (R V).im < q * (R (C p.2)).im ∧
                 (R p.1).re * F z = (R p.1).im * (R (C p.2)).re) ∧
      ∀ y : Y, ∃ w, (y,w) ∈ S := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp h.compact
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp h.conn
  let R := outward n Q
  have cr : Continuous R := outward_cont n Q
  let u := fun x : K => x.val.2
  let P := fun x : K => R x.val.1
  have cp : Continuous P := cr.comp continuous_subtype_val.fst
  have cu : Continuous u := continuous_subtype_val.snd
  have pn (x : K) : P x ≠ 0 := by
    obtain ⟨δ,hδ,m⟩ := h.bounds
    have no : x.val.1 ≠ Q := by
      intro eq
      have v := (m x.val x.property).2.1
      rw [eq,(d.zero _).mpr h.anchor] at v
      linarith
    exact div_ne_zero (sub_ne_zero.mpr no) n.coe_ne_zero
  obtain ⟨A,am,ca,ga⟩ := h.return_branch d hγ inj nz
  obtain ⟨B,bm,cb,gb⟩ := h.return_branch d hγ inj (neg_ne_zero.mpr nz)
  obtain ⟨a,ha,ar,ai⟩ := h.low
  obtain ⟨b,hb,br,bi⟩ := h.high
  let L := fun z : Y × K × I × I => (z.1,z.2.1.val,A z.2.2.1,B z.2.2.2)
  have cl : Continuous L := by unfold L; fun_prop
  obtain ⟨T,kt,ct,ret,covers⟩ := height_track cp cu (cr.comp h.cont)
    (fun x => h.out _ x.property) pn (h.ends d)
    (l := ⟨a,ha⟩) (r := ⟨b,hb⟩) ar ai br bi h.width ga gb (F ∘ L) (cf.comp cl)
  refine ⟨L '' T,kt.image cl,ct.image _ cl.continuousOn,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨z.2.1.property, am _, bm _, ret z hz⟩
  · intro y
    obtain ⟨w,hw⟩ := covers y
    exact ⟨_,_,hw,rfl⟩

end SquarePeg.Support
