import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Transferring a critical action interval

We use the positive action coordinate, so a class at a larger
action restricts to a smaller one. Only the ordinary maps of sets on
one cohomological degree are needed in the transfer. Constructing
these maps from sheaves is a separate input.
-/

noncomputable section
namespace SquarePeg.PegScale

universe u v

structure Tower where
  atLevel : ℝ → Type u
  down {r s : ℝ} : r ≤ s → atLevel s → atLevel r
  comp {p r s : ℝ} (hp : p ≤ r) (hr : r ≤ s) (x : atLevel s) :
    down hp (down hr x) = down (hp.trans hr) x

variable {X : Tower.{u}} {Y : Tower.{v}} {d : ℝ}

/-- We only require the round trip starting on X. Allow additional
downward moves to avoid any choice of endpoints at jump values. -/
structure Comparison (X : Tower.{u}) (Y : Tower.{v}) (d : ℝ) where
  send {a b : ℝ} : b+d ≤ a → X.atLevel a → Y.atLevel b
  back {b c : ℝ} : c+d ≤ b → Y.atLevel b → X.atLevel c
  commute {p r s : ℝ} (hp : p+d ≤ r) (hr : r ≤ s) (y : Y.atLevel s) :
    back hp (Y.down hr y) = back (hp.trans hr) y
  down_back {p r s : ℝ} (hp : p ≤ r) (hr : r+d ≤ s) (y : Y.atLevel s) :
    X.down hp (back hr y) = back (show p+d ≤ s by linarith) y
  round {a b c : ℝ} (ha : b+d ≤ a) (hb : c+d ≤ b) (hc : c ≤ a) (x : X.atLevel a) :
    back hb (send ha x) = X.down hc x

def Tower.reaches (X : Tower) (x : X.atLevel 0) (s : ℝ) : Prop :=
  ∃ h : 0 ≤ s, ∃ y : X.atLevel s, X.down h y = x

theorem Comparison.obstruction (T : Comparison X Y d)
    {a b p q : ℝ} {x : X.atLevel 0}
    (yes : X.reaches x a) (no : ¬ X.reaches x b)
    (h₀ : 0 ≤ b) (hp : p+d ≤ a) (hd : d ≤ p) (hq : b+d ≤ q)
    (h : p ≤ q) : ¬ Function.Surjective (Y.down h) := by
  rintro full
  obtain ⟨ha,z,hz⟩ := yes
  obtain ⟨y,hy⟩ := full (T.send hp z)
  apply no
  refine ⟨h₀,T.back hq y,?_⟩
  have h₁ : 0+d ≤ p := by linarith
  rw [T.down_back h₀ hq, ← T.commute h₁ h,hy,T.round _ _ ha,hz]

/-- A level at which a class loses its lift. -/
def Threshold (X : Tower) (x : X.atLevel 0) (s : ℝ) : Prop :=
  (∀ r, 0 < r → r < s → X.reaches x r) ∧
  (∀ r, s < r → ¬ X.reaches x r)

theorem Comparison.critical (T : Comparison X Y d)
    {s p q : ℝ} {x : X.atLevel 0} (hs : Threshold X x s)
    (hd : 0 ≤ d) (hp : d ≤ p) (hl : p+d < s) (hr : s+d < q) :
    ¬ Function.Surjective (Y.down (show p ≤ q by linarith)) := by
  have ha := hs.1 ((s+p+d)/2) (by linarith) (by linarith)
  have hb := hs.2 ((s+q-d)/2) (by linarith)
  exact T.obstruction ha hb (by linarith) (by linarith) hp (by linarith) (by linarith)

theorem Comparison.witness (T : Comparison X Y d)
    {s p q : ℝ} {x : X.atLevel 0} (hs : Threshold X x s)
    (hd : 0 ≤ d) (hp : d ≤ p) (hl : p+d < s) (hr : s+d < q)
    (contact : ℝ → Prop)
    (clear : (∀ r, p ≤ r → r ≤ q → ¬ contact r) →
      Function.Surjective (Y.down (show p ≤ q by linarith))) :
    ∃ r, p ≤ r ∧ r ≤ q ∧ contact r := by
  by_contra h
  exact T.critical hs hd hp hl hr (clear fun r a b z => h ⟨r,a,b,z⟩)

end SquarePeg.PegScale
