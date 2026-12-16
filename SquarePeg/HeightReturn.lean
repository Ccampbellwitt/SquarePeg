import SquarePeg.HeightClip
import SquarePeg.HeightMatch

/-!
# Simultaneous returns above and below a gap mark

Match one point on each complementary branch at the depth of C.
A prescribed transverse height at this depth can depend on both
matches. Keep the collinearities connected over the entire control
space. The clamp is inactive at every selected collinearity.
-/

namespace SquarePeg.Spokes
open Set
open scoped unitInterval

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
  {Y : Type*} [MetricSpace Y] [CompactSpace Y] [ConnectedSpace Y]
  {P : X → ℂ} {u : X → I} {C A B : I → ℂ} {q : ℝ}

/-- Return data for one of the two transverse signs. -/
structure ReturnBranch (C A : I → ℂ) (q : ℝ) : Prop where
  cont : Continuous A
  start : A 0 = 0
  lo : ∀ t ∈ Ioo (0:I) 1, (A 1).re < (C t).re
  disj : ∀ t ∈ Ioo (0:I) 1, ∀ s, C t ≠ A s
  nz : q ≠ 0
  sample : ∃ v ∈ Ioo (0:I) 1, ∀ s, (A s).re = (C v).re → q * (C v).im < q * (A s).im

private theorem ReturnBranch.matches (r : ReturnBranch C A q)
    (hc : Continuous C) (width : ∀ s, (C s).re < 0)
    (hu : Continuous u) (ur : ∀ x, u x ∈ Ioo (0:I) 1) :
    ∃ S : Set (X × I), IsCompact S ∧ IsConnected S ∧
      (∀ z ∈ S, (A z.2).re = (C (u z.1)).re ∧ q * (C (u z.1)).im < q * (A z.2).im) ∧
      ∀ x : X, ∃ s : I, (x,s) ∈ S := by
  obtain ⟨v,hv,test⟩ := r.sample
  exact height_match hu ur hc r.cont r.lo (by intro t _; rw [r.start, Complex.zero_re]; exact width t)
    r.disj r.nz hv test

/-- The two choices live on one connected set projecting onto X. -/
theorem height_pair (hc : Continuous C) (width : ∀ s, (C s).re < 0)
    (a : ReturnBranch C A q) (b : ReturnBranch C B (-q))
    (hu : Continuous u) (ur : ∀ x, u x ∈ Ioo (0:I) 1) :
    ∃ S : Set (X × I × I), IsCompact S ∧ IsConnected S ∧
      (∀ z ∈ S, (A z.2.1).re = (C (u z.1)).re ∧ (B z.2.2).re = (C (u z.1)).re ∧
        q * (C (u z.1)).im < q * (A z.2.1).im ∧ q * (B z.2.2).im < q * (C (u z.1)).im) ∧
      ∀ x : X, ∃ s t : I, (x,s,t) ∈ S := by
  obtain ⟨L,kl,cl,hl,full⟩ := a.matches hc width hu ur
  letI : CompactSpace L := isCompact_iff_compactSpace.mp kl
  letI : ConnectedSpace L := isConnected_iff_connectedSpace.mp cl
  obtain ⟨T,kt,ct,ht,proj⟩ := b.matches hc width
    (hu.comp (continuous_subtype_val (p := fun z => z ∈ L)).fst) (fun z => ur z.val.1)
  let f := fun z : L × I => (z.1.val.1,z.1.val.2,z.2)
  have cf : Continuous f := by unfold f; fun_prop
  refine ⟨f '' T,kt.image cf,ct.image _ cf.continuousOn,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    have m := hl _ z.1.property
    have n := ht _ hz
    exact ⟨m.1,n.1,m.2,by simpa only [neg_mul,neg_lt_neg_iff] using n.2⟩
  · intro x
    obtain ⟨s,hs⟩ := full x
    obtain ⟨t,h⟩ := proj ⟨(x,s),hs⟩
    exact ⟨s,t,_,h,rfl⟩

/-- Prescribe a transverse height on the line at the depth of C.
Find one connected set where the resulting point is on the ray
from P through the origin. All controls are attained. -/
theorem height_track (cp : Continuous P) (hu : Continuous u) (hc : Continuous C)
    (out : ∀ x, 0 ≤ (P x).re) (pn : ∀ x, P x ≠ 0)
    (ends : ∀ x, u x = 0 ∨ u x = 1 → (P x).re = 0)
    {l r : X} (lr : (P l).re = 0) (li : (P l).im < 0)
    (rr : (P r).re = 0) (ri : 0 < (P r).im)
    (width : ∀ s, (C s).re < 0) (a : ReturnBranch C A q) (b : ReturnBranch C B (-q))
    (R : Y × X × I × I → ℝ) (cr : Continuous R) :
    ∃ S : Set (Y × X × I × I), IsCompact S ∧ IsConnected S ∧
      (∀ z ∈ S, 0 < (P z.2.1).re ∧ u z.2.1 ∈ Ioo (0:I) 1 ∧
        (A z.2.2.1).re = (C (u z.2.1)).re ∧ (B z.2.2.2).re = (C (u z.2.1)).re ∧
        q * (C (u z.2.1)).im < q * (A z.2.2.1).im ∧
        q * (B z.2.2.2).im < q * (C (u z.2.1)).im ∧
        (P z.2.1).re * R z = (P z.2.1).im * (C (u z.2.1)).re) ∧
      ∀ y : Y, ∃ w, (y,w) ∈ S := by
  have nz (x : X) (t : I) (v : ℝ)
      (e : (P x).re * v = (P x).im * (C t).re) : (P x).re ≠ 0 := by
    intro f
    rw [f,zero_mul] at e
    exact pn x (Complex.ext f ((mul_eq_zero.mp e.symm).resolve_right (width t).ne))
  let E : Set ((X × I) × Y × I × I) := {z |
    (P z.1.1).re * R (z.2.1,z.1.1,z.2.2) = (P z.1.1).im * (C z.1.2).re}
  have ce : IsClosed E := isClosed_eq (by fun_prop) (by fun_prop)
  have off (x) (h : u x = 0 ∨ u x = 1) : (x,u x) ∉ Prod.fst '' E := by
    rintro ⟨⟨w,y⟩,e,f⟩
    change w = (x,u x) at f
    subst w
    exact nz x (u x) _ e (ends x h)
  obtain ⟨w,cw,rangeW,agree⟩ := height_clip hu (ce.isCompact.image continuous_fst).isClosed off
  obtain ⟨L,kl,cl,pair,full⟩ := height_pair hc width a b cw rangeW
  letI : CompactSpace L := isCompact_iff_compactSpace.mp kl
  letI : ConnectedSpace L := isConnected_iff_connectedSpace.mp cl
  obtain ⟨i,j,hl⟩ := full l
  obtain ⟨s,t,hr⟩ := full r
  let F := fun z : Y × L => (z.1,z.2.val)
  have cf : Continuous F := by unfold F; fun_prop
  let D := fun z : Y × L => (P z.2.val.1).re * R (F z) -
    (P z.2.val.1).im * (C (w z.2.val.1)).re
  have cd : Continuous D := by unfold D; fun_prop
  obtain ⟨T,kt,ct,det,covers⟩ := Exchange.continuum_projection D cd ⟨(l,i,j),hl⟩ ⟨(r,s,t),hr⟩
    (fun y => by simpa [D,lr] using mul_pos_of_neg_of_neg li (width (w l)))
    (fun y => by simpa [D,rr] using mul_neg_of_pos_of_neg ri (width (w r)))
  refine ⟨F '' T,kt.image cf,ct.image _ cf.continuousOn,?_,?_⟩
  · rintro _ ⟨⟨y,⟨⟨x,s,t⟩,h⟩⟩,m,rfl⟩
    have e : (P x).re * R (y,x,s,t) = (P x).im * (C (w x)).re :=
      sub_eq_zero.mp (det _ m)
    have same : w x = u x := agree x ⟨((x,w x),y,s,t),e,rfl⟩
    have g := pair (x,s,t) h
    simp only [F,← same]
    exact ⟨lt_of_le_of_ne (out x) (nz x _ _ e).symm,rangeW x,g.1,g.2.1,g.2.2.1,g.2.2.2,e⟩
  · intro y
    obtain ⟨z,hz⟩ := covers y
    exact ⟨z.val,_,hz,rfl⟩

end SquarePeg.Spokes
