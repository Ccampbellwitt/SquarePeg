import SquarePeg.SixChords

/-!
# A common center and three genuine chords

Given the relative obstruction for a compact family of triples of
chords on G, either G contains a nondegenerate square or one balanced
subfamily sees both perpendicular length orders.
-/
noncomputable section
namespace SquarePeg.Six
open Set Exchange AlignedIncidence

variable {X : Type*} [MetricSpace X] {G : Set ℂ}

structure Centered (G : Set ℂ) (X : Type*) [MetricSpace X] where
  m : X → ℂ
  p : X → ℂ
  q : X → ℂ
  r : X → ℂ
  cp : Continuous p
  cq : Continuous q
  cr : Continuous r
  first : ∀ t, Chord G (m t) (p t)
  middle : ∀ t, Chord G (m t) (q t)
  last : ∀ t, Chord G (m t) (r t)

namespace Centered
variable (T : Centered G X)

def left (t : X) := T.p t ^ 2 / T.q t ^ 2
def right (t : X) := T.r t ^ 2 / T.q t ^ 2
def phase (t : X) := bearing (ratio (T.left t) (T.right t))
def faces := {t : X | T.left t = 1 ∨ T.right t = 1}

theorem ln (t : X) : T.left t ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (T.first t).1) (pow_ne_zero _ (T.middle t).1)
theorem rn (t : X) : T.right t ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (T.last t).1) (pow_ne_zero _ (T.middle t).1)

theorem cl : Continuous T.left :=
  (T.cp.pow 2).div (T.cq.pow 2) (fun t => pow_ne_zero _ (T.middle t).1)
theorem cright : Continuous T.right :=
  (T.cr.pow 2).div (T.cq.pow 2) (fun t => pow_ne_zero _ (T.middle t).1)

private theorem ctUnit {u : X → ℂ} (c : Continuous u) (e : ∀ x, u x ≠ 0) :
    Continuous (fun x => unit (u x)) :=
  c.div (Complex.continuous_ofReal.comp c.norm)
    (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (e x)))

def cut (n : ¬HasCenteredSquare G) (h : NoRoot T.phase T.faces) : Cut X where
  u t := unit (T.left t)
  v t := unit (T.right t)
  a t := ‖T.left t‖
  b t := ‖T.right t‖
  cu := ctUnit T.cl T.ln
  cv := ctUnit T.cright T.rn
  ca := T.cl.norm
  cb := T.cright.norm
  hu t := unit_norm (T.ln t)
  hv t := unit_norm (T.rn t)
  safe t := (T.first t).safe (T.middle t) (T.last t) n
  face := T.faces
  merge := by
    intro x hx
    rcases hx with e|e
    · exact Or.inl (by simp [unit,e])
    exact Or.inr (by simp [unit,e])
  parity := by simpa only [score,weight] using h

private theorem recover (x : ℂ) (e : unit x = 1 ∧ ‖x‖ = 1) : x = 1 := by
  have t := weight x
  rw [e.1,e.2,Complex.ofReal_one,mul_one] at t
  exact t.symm

theorem cut_full (n : ¬HasCenteredSquare G) (h : NoRoot T.phase T.faces) :
    (T.cut n h).full := by
  intro x hx
  exact hx.imp (recover (T.left x)) (recover (T.right x))

variable [CompactSpace X]

theorem alternative (h : NoRoot T.phase T.faces) :
    HasCenteredSquare G ∨
      ∃ S : Set X, IsCompact S ∧ IsConnected S ∧
        (∀ t ∈ S, Balanced (unit (T.left t)) (unit (T.right t))) ∧
        (∃ t ∈ S, (unit (T.left t) = -1 ∧ ‖T.left t‖ ≤ 1) ∨
          (unit (T.right t) = -1 ∧ 1 ≤ ‖T.right t‖) ∨
          (unit (T.left t) = -unit (T.right t) ∧ ‖T.left t‖ ≤ ‖T.right t‖)) ∧
        ∃ t ∈ S, (unit (T.left t) = -1 ∧ 1 ≤ ‖T.left t‖) ∨
          (unit (T.right t) = -1 ∧ ‖T.right t‖ ≤ 1) ∨
          (unit (T.left t) = -unit (T.right t) ∧ ‖T.right t‖ ≤ ‖T.left t‖) := by
  by_cases n : HasCenteredSquare G
  · exact Or.inl n
  obtain ⟨S,c,k,b,⟨x,hx,u⟩,⟨y,hy,d⟩⟩ := (T.cut n h).component (T.cut_full n h)
  exact Or.inr ⟨S,c,k,fun _ m => b m,⟨x,hx,u⟩,⟨y,hy,d⟩⟩

end Centered
end SquarePeg.Six
