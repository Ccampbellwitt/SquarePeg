import SquarePeg.StripReturns
import SquarePeg.EqualHeight

/-!
# Comparing lifted traces of two ordered projections

The real component records the forward parameter gap, the imaginary
component records the lifted first parameter. Each integer comparison
can use its own pair of paths. Only the two endpoints are fixed.
-/
namespace SquarePeg.Tip
open Set
open scoped unitInterval

/-- The two boundary points of a passage through or back to the collar. -/
structure Ends where
  start : ℂ
  finish : ℂ

def bridge (a h : ℝ) : Ends := ⟨⟨0,a⟩,⟨1,h⟩⟩
def back (a h : ℝ) : Ends := ⟨⟨0,h⟩,⟨0,a⟩⟩
def shift (z : ℂ) (r : ℝ) : ℂ := ⟨z.re,z.im+r⟩

structure Runs (P : I → ℂ) (s : Ends) (r : ℝ) : Prop where
  cont : Continuous P
  start : P 0 = shift s.start r
  finish : P 1 = shift s.finish r
  gap : ∀ t, (P t).re ∈ Icc 0 1

/-- Require access only when the two traces have no common endpoint.
This leaves the endpoint comparisons applicable to actual shared tips. -/
def Apart (s t : Ends) : Prop :=
  ∀ i j : ℤ, shift s.start i ≠ shift t.start j → shift s.start i ≠ shift t.finish j →
    shift s.finish i ≠ shift t.start j → shift s.finish i ≠ shift t.finish j →
    ∃ P Q, Runs P s i ∧ Runs Q t j ∧ ∀ x y, P x ≠ Q y

theorem Apart.symm {s t : Ends} (h : Apart s t) : Apart t s := by
  intro j i a b c d
  obtain ⟨P,Q,u,v,dis⟩ := h i j a.symm c.symm b.symm d.symm
  exact ⟨Q,P,v,u,fun x y => (dis y x).symm⟩

variable {a h b g : ℝ}

private theorem meet {P Q : I → ℂ} {i j : ℝ}
    (p : Runs P (bridge a h) i) (q : Runs Q (bridge b g) j)
    (lo : a+i < b+j) (hi : g+j < h+i) : ∃ x y, P x = Q y := by
  obtain ⟨S,_,c,z,w,e⟩ := Exchange.equal_height (fun x => (P x).re) (fun y => (Q y).re)
    (Complex.continuous_re.comp p.cont) (Complex.continuous_re.comp q.cont) (by dsimp only; rw [p.start,q.start]; rfl) (by dsimp only; rw [p.finish,q.finish]; rfl)
    (fun t => by dsimp only; rw [p.start,p.finish]; exact p.gap t)
    (fun t => by dsimp only; rw [q.start,q.finish]; exact q.gap t)
  let f := fun t : I × I => (P t.1).im - (Q t.2).im
  have hf : Continuous f := ((Complex.continuous_im.comp p.cont).comp continuous_fst).sub ((Complex.continuous_im.comp q.cont).comp continuous_snd)
  have l : f (0,0) ≤ 0 := by
    simp only [f,p.start,q.start,bridge,shift]
    exact sub_nonpos.mpr lo.le
  have r : 0 ≤ f (1,1) := by
    simp only [f,p.finish,q.finish,bridge,shift]
    exact sub_nonneg.mpr hi.le
  obtain ⟨⟨x,y⟩,hx,m⟩ := c.isPreconnected.intermediate_value z w hf.continuousOn
    (show (0:ℝ) ∈ Icc (f (0,0)) (f (1,1)) from ⟨l,r⟩)
  exact ⟨x,y,Complex.ext (e _ hx) (sub_eq_zero.mp m)⟩

theorem Apart.order (h₀ : Apart (bridge a h) (bridge b g)) (i j : ℤ)
    (lo : a+i < b+j) : h+i ≤ g+j := by
  by_contra! hi
  obtain ⟨P,Q,u,v,dis⟩ := h₀ i j
    (fun e => lo.ne (congrArg Complex.im e))
    (fun e => zero_ne_one (α := ℝ) (congrArg Complex.re e))
    (fun e => one_ne_zero (α := ℝ) (congrArg Complex.re e))
    (fun e => hi.ne' (congrArg Complex.im e))
  obtain ⟨x,y,e⟩ := meet u v lo hi
  exact dis x y e

/-- A bridge cannot start strictly between the two ends of a return. -/
theorem Apart.straddle (h₀ : Apart (back a h) (bridge b g)) (i j : ℤ)
    (lo : h+i < b+j) (hi : b+j < a+i) : False := by
  obtain ⟨P,Q,u,v,dis⟩ := h₀ i j
    (fun e => lo.ne (congrArg Complex.im e))
    (fun e => zero_ne_one (α := ℝ) (congrArg Complex.re e))
    (fun e => hi.ne' (congrArg Complex.im e))
    (fun e => zero_ne_one (α := ℝ) (congrArg Complex.re e))
  let w := fun t : I × I => P t.1 - Q t.2
  have hw : Continuous w := (u.cont.comp continuous_fst).sub (v.cont.comp continuous_snd)
  obtain ⟨x,y,e⟩ := HalfPlaneCrossing.moving_zero hw
    (fun x => by simp only [w,v.start,shift,bridge,Complex.sub_re,sub_zero]; exact (u.gap x).1)
    (fun x => by simp only [w,v.finish,shift,bridge,Complex.sub_re]; exact sub_nonpos.mpr (u.gap x).2)
    (a := 1) (b := 0)
    (fun y => by simp only [w,u.finish,shift,back,Complex.sub_re]; exact sub_nonpos.mpr (v.gap y).1)
    (by simp only [w,u.finish,v.start,shift,back,bridge,Complex.sub_im]; exact sub_pos.mpr hi)
    (fun y => by simp only [w,u.start,shift,back,Complex.sub_re]; exact sub_nonpos.mpr (v.gap y).1)
    (by simp only [w,u.start,v.start,shift,back,bridge,Complex.sub_im]; exact sub_neg.mpr lo)
  exact dis x y (sub_eq_zero.mp e)

/-- Two returns to the same boundary cannot interlace. -/
theorem Apart.interlace (h₀ : Apart (back a h) (back b g)) (i j : ℤ)
    (l : h+i < g+j) (m : g+j < a+i) (r : a+i < b+j) : False := by
  obtain ⟨P,Q,u,v,dis⟩ := h₀ i j
    (fun e => l.ne (congrArg Complex.im e))
    (fun e => (l.trans (m.trans r)).ne (congrArg Complex.im e))
    (fun e => m.ne' (congrArg Complex.im e))
    (fun e => r.ne (congrArg Complex.im e))
  obtain ⟨x,y,e⟩ := returns u.cont v.cont (fun x => (u.gap x).1) (fun y => (v.gap y).1)
    (by rw [u.start]; rfl) (by rw [u.finish]; rfl) (by rw [v.start]; rfl) (by rw [v.finish]; rfl)
    (by rw [u.start,v.start]; exact l) (by rw [v.start,u.finish]; exact m)
    (by rw [u.finish,v.finish]; exact r)
  exact dis x y e

/-- Two returns with the same limiting points cannot span more than a period.
Orient each return from the smaller lifted reading to the larger. -/
theorem Apart.span (q : Apart (back a h) (back a h)) : a-h ≤ 1 := by
  by_contra! gt
  exact q.interlace 0 1 (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith)

end SquarePeg.Tip
