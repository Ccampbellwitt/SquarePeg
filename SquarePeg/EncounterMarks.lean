import SquarePeg.EncounterWindow

/-!
# Mark all five corners and both strict segment contacts

A marked configuration records real parameters for S, the two
additional marks and both open segment fractions, in that order.
The equations are imposed on the unnormalized curve.
-/
noncomputable section
namespace SquarePeg.Encounter.Frame
open Real Set
open scoped unitInterval

variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ} (F : Frame Γ K)
    {H : Set (ℝ × ℝ)}

def atFraction (p : ↥F.live × I) (t : ℝ) :=
  let A := F.missing p (F.b p.1)
  A + (t:ℂ) * (F.missing p (F.mark p) - A)

theorem cFraction {X : Type*} [TopologicalSpace X] {p : X → ↥F.live × I} {t : X → ℝ}
    (a : Continuous p) (b : Continuous t) :
    Continuous (fun x => F.atFraction (p x) (t x)) := by
  have y := continuous_subtype_val.comp (continuous_fst.comp a)
  have l := F.cg.comp (F.cd.comp y)
  have u := l.add (continuous_const (y := P) |>.mul ((F.cg.comp (F.cb.comp y)).sub l))
  have v := l.add (continuous_const (y := P) |>.mul ((F.cg.comp (F.cmark.comp a)).sub l))
  exact u.add ((Complex.continuous_ofReal.comp b).mul (v.sub u))

abbrev Marks := ℝ × ℝ × ℝ × ℝ × ℝ

def strictMarks (p : ↥F.live × I) (m : Marks) :=
  m.1 ∈ Ioo (F.c p.1) (F.d p.1) ∧ m.2.1 ∈ Ioo (F.mark p) (F.c p.1) ∧
  m.2.2.1 ∈ Ioo (F.c p.1) (F.mark p + 1) ∧
  m.2.2.2.1 ∈ Ioo (0:ℝ) 1 ∧ m.2.2.2.2 ∈ Ioo (0:ℝ) 1

def equations (p : ↥F.live × I) (m : Marks) :=
  F.Rotated p m.1 ∧ Γ m.2.1 = F.atFraction p m.2.2.2.1 ∧
    Γ m.2.2.1 = F.atFraction p m.2.2.2.2

theorem lift_marks {p : ↥F.live × I} (h : F.Interlaced p) (k : F.TwoMarks p) :
    ∃ m, F.strictMarks p m ∧ F.equations p m := by
  obtain ⟨_,_,s,hs,e⟩ := h
  obtain ⟨u,hu,v,hv,_,⟨a,ha,l⟩,b,hb,r⟩ := k
  exact ⟨(s,u,v,a,b),⟨hs,hu,hv,ha,hb⟩,e,l,r⟩

variable {X : Type*} [TopologicalSpace X] {p : X → ↥F.live × I} {m : X → Marks}

theorem marks_open (a : Continuous p) (b : Continuous m) :
    IsOpen {x | F.strictMarks (p x) (m x)} := by
  have y := continuous_subtype_val.comp (continuous_fst.comp a)
  have c := F.cc.comp y
  have r := F.cmark.comp a
  exact ((isOpen_lt c b.fst).inter (isOpen_lt b.fst (F.cd.comp y))).inter
    (((isOpen_lt r b.snd.fst).inter (isOpen_lt b.snd.fst c)).inter
    (((isOpen_lt c b.snd.snd.fst).inter (isOpen_lt b.snd.snd.fst (r.add continuous_const))).inter
    ((isOpen_Ioo.preimage b.snd.snd.snd.fst).inter (isOpen_Ioo.preimage b.snd.snd.snd.snd))))

theorem equations_closed (a : Continuous p) (b : Continuous m) :
    IsClosed {x | F.equations (p x) (m x)} := by
  have l := F.cg.comp (F.cd.comp (continuous_subtype_val.comp (continuous_fst.comp a)))
  exact (isClosed_eq ((F.cg.comp b.fst).sub l)
    (continuous_const.mul ((F.cg.comp (F.cmark.comp a)).sub l))).inter
    ((isClosed_eq (F.cg.comp b.snd.fst) (F.cFraction a b.snd.snd.snd.fst)).inter
      (isClosed_eq (F.cg.comp b.snd.snd.fst) (F.cFraction a b.snd.snd.snd.snd)))

end SquarePeg.Encounter.Frame
