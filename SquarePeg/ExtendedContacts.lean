import SquarePeg.FreeHeight

/-! A longer arc with a low right endpoint and a high endpoint carries
a family of four contacts all the way to zero total overhang. -/

noncomputable section
namespace SquarePeg.Oblique
open Set Grid Support Exchange SideIndex AlignedIncidence FluxBridge GapDeformation
open scoped unitInterval

structure Extended where
  G : Set ℂ
  ρ : ℂ → ℝ
  B : I → ℂ
  U : I → ℂ
  a : Cube → ℝ
  b : Cube → ℝ
  η : ℝ
  D : ℝ
  H : ℝ
  cr : Continuous ρ
  cb : Continuous B
  cu : Continuous U
  ca : Continuous a
  ce : Continuous b
  zero : ∀ z, ρ z = 0 ↔ z ∈ G
  strip : ∀ z, 0 ≤ ρ z → 0 ≤ z.re ∧ z.re ≤ D
  ceiling : ∀ z, 0 ≤ ρ z → z.im ≤ H
  base : ∀ t, B t ∈ G
  arc : ∀ u, U u ∈ G
  pos : 0 < η
  sep : ∀ t u, η ≤ (U u).re - (B t).re
  right : (U 0).re = D
  low : ∀ t, (U 0).im < (B t).im
  high : H < (U 1).im + η
  last : H < (B 1).im + η
  jump : Changes (fun u => bearing (probe ρ (B 0) (U u))) 0 1
  split : ∀ p, 0 ≤ a p ∧ 0 ≤ b p
  start : ∀ p, p.2.2 = 0 → a p = 0 ∧ b p = 0
  finish : ∀ p, p.2.2 = 1 → D < a p + b p

namespace Extended
variable (W : Extended)

def cornerP (p : Cube) := P (W.B p.1) (W.U p.2.1) (W.a p) (W.b p)
def cornerQ (p : Cube) := Q (W.B p.1) (W.U p.2.1) (W.a p) (W.b p)
def F (p : Cube) : ℂ := W.ρ (W.cornerP p) + W.ρ (W.cornerQ p) * Complex.I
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


theorem clear (p : Cube) (out : p.1 = 1 ∨ p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.2.2 = 1) :
    Safe (W.F p) := by
  rw [Safe,(W.readings p).1,(W.readings p).2]
  by_contra! bad
  have q := le_of_eq bad.2.symm
  have m := (W.strip _ bad.1).1
  have n := (W.strip _ q).2
  have x := W.ceiling _ bad.1
  have y := W.ceiling _ q
  unfold cornerP at m x
  unfold cornerQ at n y
  obtain ⟨p1,p2,q1,q2⟩ := coords (W.B p.1) (W.U p.2.1) (W.a p) (W.b p)
  obtain ⟨a,b⟩ := W.split p
  have sep := W.sep p.1 p.2.1
  have top (e : p.1 = 1) : False := by
    have high := W.last
    rw [← e] at high
    linarith
  have left (e : p.2.1 = 0) : False := by
    have high := W.low p.1
    have endx := W.right
    rw [← e] at high endx
    linarith
  have right (e : p.2.1 = 1) : False := by
    have high := W.high
    rw [← e] at high
    linarith
  have large (e : p.2.2 = 1) : False := by linarith [W.pos,W.finish p e]
  exact large (((out.resolve_left top).resolve_left left).resolve_left right)

theorem separated (p : Cube) :
    MidpointMargin.Separated ((W.B p.1,W.U p.2.1),W.cornerQ p,W.cornerP p) (2*W.η) :=
  horizontal_margin (W.split p).1 (W.split p).2 (W.sep _ _)

theorem locate {p : Cube} (e : W.F p = 0) (z : p.2.2 = 0) :
    Located W.G W.B W.U W.η := by
  obtain ⟨x,y⟩ := W.hits e
  obtain ⟨a,b⟩ := W.start p z
  have v : (⟨0,0⟩ : ℂ) = 0 := rfl
  simp only [cornerP,cornerQ,P,Q,a,b,neg_zero,v,add_zero] at x y
  have s := (W.separated p).1
  dsimp only at s
  exact ⟨p.2.1,p.1,W.base _,W.arc _,x,y,by linarith⟩

theorem continuation (no : ∀ u, probe W.ρ (W.B 0) (W.U u) ≠ 0) :
    Bridges {p | W.F p = 0} {p | p.1 = 0} {p | p.2.2 = 0} := by
  have out (p : Cube) (e : W.F p = 0) (o : Outer p) : p.2.2 = 0 := by
    by_contra nz
    have h : p.1 = 1 ∨ p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.2.2 = 1 := by
      by_contra! k
      exact (o.resolve_left k.1) ⟨k.2.1,k.2.2.1,nz,k.2.2.2⟩
    have safe := W.clear p h
    simp [Safe,e] at safe
  refine from_initial W.F W.contF ?_ ?_ out
  · intro p e
    by_contra b
    have z := out (0,p) e (.inr b)
    rw [W.origin z] at e
    exact no _ e
  · have cf := W.contF
    refine jump_flux _ (by fun_prop) ?_ ?_ ?_
    · simpa only [W.origin (p := (0,_,0)) rfl] using W.jump
    · intro u h t
      apply W.clear
      exact h.elim (fun e => .inr (.inl e)) (fun e => .inr (.inr (.inl e)))
    · exact fun u => W.clear (0,u,1) (.inr (.inr (.inr rfl)))

theorem square : Located W.G W.B W.U W.η ∧ HasCenteredSquare W.G := by
  have h : Located W.G W.B W.U W.η := by
    by_cases no : ∀ u, probe W.ρ (W.B 0) (W.U u) ≠ 0
    · obtain ⟨_,sub,_,_,_,p,hp,z⟩ := W.continuation no
      exact W.locate (p := p) (sub hp) z
    push_neg at no
    obtain ⟨u,h⟩ := no
    exact W.locate (p := (0,u,0)) ((W.origin rfl).trans h) rfl
  exact ⟨h,h.square W.pos⟩

end Extended
end SquarePeg.Oblique
