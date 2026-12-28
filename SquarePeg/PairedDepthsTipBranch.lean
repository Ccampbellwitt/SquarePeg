import SquarePeg.PairedDepthsTip

/-! # Comparing real branches on paths in the punctured chart -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Localization
open Set Real AlignedIncidence

structure TipBranch (V : ℝ → ℝ → ℂ) (L : ℝ) where
  angle : ℝ × ℝ → ℝ
  cont : ContinuousOn angle (chart L)
  field_cont : Continuous (Function.uncurry V)
  lift : ∀ p ∈ chart L, Circle.exp (angle p) = bearing (V p.1 p.2)

namespace TipBranch

variable {V W X : ℝ → ℝ → ℂ} {L : ℝ}

def Principal (u : TipBranch V L) (p : ℝ × ℝ) :=
  u.angle p = Complex.arg (V p.1 p.2)

theorem of_range (u : TipBranch V L) {p : ℝ × ℝ} (hp : p ∈ chart L)
    (range : u.angle p ∈ Ioc (-π) π) : u.Principal p := by
  have eq := congrArg (fun z : Circle => Complex.arg (z : ℂ)) (u.lift p hp)
  change Complex.arg (Circle.exp (u.angle p) : ℂ) =
    Complex.arg (Circle.exp (Complex.arg (V p.1 p.2)) : ℂ) at eq
  rwa [Circle.arg_exp range.1 range.2,
    Circle.arg_exp (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)] at eq

theorem normalized (cv : Continuous (Function.uncurry V))
    (nz : ∀ p ∈ chart L, V p.1 p.2 ≠ 0) (lp : 0 < L) :
    ∃ u : TipBranch V L, u.Principal (0,L) := by
  obtain ⟨φ,c,e,a⟩ := chart_argument cv nz lp
  exact ⟨⟨φ,c,cv,e⟩,a⟩

theorem transport (u : TipBranch V L) {I : Set ℝ} (conn : IsPreconnected I)
    (r : ℝ → ℝ × ℝ) (cr : Continuous r)
    (mem : ∀ z ∈ I, r z ∈ chart L)
    (avoid : ∀ z ∈ I, V (r z).1 (r z).2 ∈ Complex.slitPlane)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (start : u.Principal (r a)) : u.Principal (r b) := by
  have cv : Continuous (fun z => V (r z).1 (r z).2) := u.field_cont.comp cr
  have ca : ContinuousOn (fun z => Complex.arg (V (r z).1 (r z).2)) I :=
    fun z hz => ((Complex.continuousAt_arg (avoid z hz)).comp
      (f := fun t => V (r t).1 (r t).2) cv.continuousAt).continuousWithinAt
  have e := Support.constant_exp conn ((u.cont.comp cr.continuousOn mem).sub ca)
    (v := 1) (fun z hz => by rw [Circle.exp_sub,Function.comp_apply,u.lift _ (mem z hz)]
                             exact div_self' _) hb ha
  exact sub_eq_zero.mp (e.trans (sub_eq_zero.mpr start))

/-- The branch with the unknown correction is the middle field. -/
theorem split (u : TipBranch V L) (w : TipBranch W L) (x : TipBranch X L)
    {I : Set ℝ} (conn : IsPreconnected I)
    (r : ℝ → ℝ × ℝ) (cr : Continuous r)
    (mem : ∀ z ∈ I, r z ∈ chart L)
    (ca : ContinuousOn (fun z => Complex.arg (V (r z).1 (r z).2) -
      Complex.arg (W (r z).1 (r z).2) - Complex.arg (X (r z).1 (r z).2)) I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (ua : u.Principal (r a)) (wa : w.Principal (r a)) (xa : x.Principal (r a))
    (ub : u.Principal (r b)) (xb : x.Principal (r b)) : w.Principal (r b) := by
  have c := ((u.cont.comp cr.continuousOn mem).sub
    (w.cont.comp cr.continuousOn mem)).sub (x.cont.comp cr.continuousOn mem)
  have e := Support.constant_exp conn (c.sub ca) (v := 1) (fun z hz => by
    simp only [Function.comp_apply,Circle.exp_sub,u.lift _ (mem z hz),
      w.lift _ (mem z hz),x.lift _ (mem z hz),bearing]
    exact div_self' _) hb ha
  unfold Principal at *
  simp only [Function.comp_apply,ua,wa,xa,ub,xb] at e
  linarith only [e]

end TipBranch
end SquarePeg.ArcReturn.PairedDepths.Localization
end
