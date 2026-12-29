import SquarePeg.ObliqueContacts

/-! Two paths on the curve and a common continuous expansion rule. -/

noncomputable section
namespace SquarePeg.Oblique
open Set Grid Support Exchange SideIndex AlignedIncidence FluxBridge GapDeformation
open scoped unitInterval

structure Setup where
  G : Set ℂ
  ρ : ℂ → ℝ
  B : I → ℂ
  U : I → ℂ
  lo : I → I
  hi : I → I
  a : Cube → ℝ
  b : Cube → ℝ
  η : ℝ
  D : ℝ
  cr : Continuous ρ
  cb : Continuous B
  cu : Continuous U
  cl : Continuous lo
  ch : Continuous hi
  ca : Continuous a
  ce : Continuous b
  zero : ∀ z, ρ z = 0 ↔ z ∈ G
  strip : ∀ z, 0 ≤ ρ z → 0 ≤ z.re ∧ z.re ≤ D
  base : ∀ t, B t ∈ G
  arc : ∀ u, U u ∈ G
  pos : 0 < η
  sep : ∀ t u, η ≤ ‖U u - B t‖
  seam : lo 0 = hi 0
  down : ∀ t, lo t ≤ lo 0
  up : ∀ t, lo 0 ≤ hi t
  left : (B (lo 0)).re = 0
  right : ∀ u, 0 < (U u).re
  ends : ∀ u : I, u = 0 ∨ u = 1 → (U u).re = D
  bottom : ∀ u, (B (lo 1)).im ≤ (U u).im
  top : ∀ z ∈ G, z.im ≤ (B (hi 1)).im
  jump : Changes (fun u => bearing (probe ρ (B (lo 0)) (U u))) 0 1
  clear : ∀ u : I, u = 0 ∨ u = 1 → Safe (probe ρ (B (lo 0)) (U u))
  split : ∀ p, 0 ≤ a p ∧ a p ≤ b p
  start : ∀ p, p.2.2 = 0 → a p = 0 ∧ b p = 0
  strict : ∀ p, p.2.2 ≠ 0 → 0 < a p
  finish : ∀ p, p.2.2 = 1 → D < a p + b p

namespace Setup
variable (W : Setup)

def cornerP (p : Cube) := P (W.B p.1) (W.U p.2.1) (W.a p) (W.b p)
def cornerQ (p : Cube) := Q (W.B p.1) (W.U p.2.1) (W.a p) (W.b p)
def F (p : Cube) : ℂ := W.ρ (W.cornerP p) + W.ρ (W.cornerQ p) * Complex.I
def g (p : Cube) := min ((W.U p.2.1).re - (W.B p.1).re) ((W.B p.1).im - (W.U p.2.1).im)
def zone (t : I → I) := {p : Cube | W.g p = 0 ∧ p.1 ∈ range t}
def motion (t : I → I) (p : Cube) : Cube := (t p.1,p.2)

theorem contF : Continuous W.F := by
  have := W.cr
  have := W.cb
  have := W.cu
  have := W.ca
  have := W.ce
  have mk (a b : Cube → ℝ) (c : Continuous a) (d : Continuous b) :
      Continuous (fun p => (⟨a p,b p⟩ : ℂ)) := by
    have h : Continuous (fun p => (a p : ℂ) + b p * Complex.I) := by fun_prop
    refine h.congr fun p => ?_
    apply Complex.ext <;> simp
  have h := mk (fun p => -W.a p) W.b W.ca.neg W.ce
  have k := mk W.b W.a W.ce W.ca
  unfold F cornerP cornerQ P Q first second
  fun_prop

theorem contg : Continuous W.g := by
  have := W.cb
  have := W.cu
  unfold g
  fun_prop

theorem closed_zone (t : I → I) (ct : Continuous t) : IsClosed (W.zone t) :=
  (isClosed_eq W.contg continuous_const).inter
    ((isCompact_range ct).isClosed.preimage continuous_fst)

theorem readings (p : Cube) : (W.F p).re = W.ρ (W.cornerP p) ∧
    (W.F p).im = W.ρ (W.cornerQ p) := by simp [F]

theorem hits {p : Cube} (e : W.F p = 0) :
    W.cornerP p ∈ W.G ∧ W.cornerQ p ∈ W.G := by
  obtain ⟨x,y⟩ := W.readings p
  rw [e,Complex.zero_re] at x
  rw [e,Complex.zero_im] at y
  exact ⟨(W.zero _).mp x.symm,(W.zero _).mp y.symm⟩

theorem origin {p : Cube} (e : p.2.2 = 0) :
    W.F p = probe W.ρ (W.B p.1) (W.U p.2.1) := by
  obtain ⟨x,y⟩ := W.start p e
  have v : (⟨0,0⟩ : ℂ) = 0 := rfl
  simp [F,cornerP,cornerQ,P,Q,x,y,first,second,probe,v]

theorem points (p : Cube) (h : p ∈ Active W.F W.g) :
    W.B p.1 ∈ W.G ∧ W.U p.2.1 ∈ W.G ∧ W.cornerP p ∈ W.G ∧ W.cornerQ p ∈ W.G ∧
    W.cornerP p - W.U p.2.1 = Complex.I * (W.cornerQ p - W.B p.1) ∧
    MidpointMargin.Separated ((W.B p.1,W.U p.2.1),W.cornerQ p,W.cornerP p) W.η := by
  obtain ⟨m,n⟩ := W.hits h.1
  obtain ⟨s,d⟩ := le_min_iff.mp h.2
  refine ⟨W.base _,W.arc _,m,n,diagonal _ _ _ _,
    separated (W.split p).1 (W.split p).2 (sub_nonneg.mp s) (sub_nonneg.mp d) ?_⟩
  have l := Complex.norm_le_abs_re_add_abs_im (W.U p.2.1 - W.B p.1)
  rw [Complex.sub_re,Complex.sub_im,abs_of_nonneg s,abs_of_nonpos
    (sub_nonpos.mpr (sub_nonneg.mp d)),neg_sub] at l
  exact (W.sep _ _).trans l

end Setup
end SquarePeg.Oblique
