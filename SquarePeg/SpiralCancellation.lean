import SquarePeg.SpiralClosure

/-! # Ordered compensation on a diagonal slab
The signed count and the letter lists are inputs from the winding analysis.
-/

namespace SquarePeg.SpiralCancellation
open Set
variable {K : Type*} [MetricSpace K] [CompactSpace K] {P J : Set K}

theorem transport (cp : IsClosed P) (cj : IsClosed J)
    (q : Set K → ℤ) (net : ℤ) (nz : net ≠ 0)
    (window : ∀ U, IsClopen U → P ⊆ U → Disjoint U J → q U = net)
    (balance : ∀ U, IsClopen U → q U = 0) :
    ∃ S : Set K, IsCompact S ∧ IsConnected S ∧ (P ∩ S).Nonempty ∧ (J ∩ S).Nonempty := by
  by_contra no
  obtain ⟨U,op,h,d⟩ := (OuterArc.clopen_separation_iff cp cj).mpr (by
    intro x hx
    apply disjoint_left.mpr
    intro y hy hj
    exact no ⟨connectedComponent x, isClosed_connectedComponent.isCompact,
      isConnected_connectedComponent, ⟨x,hx,mem_connectedComponent⟩, y,hj,hy⟩)
  exact nz ((window U op h d).symm.trans (balance U op))

omit [CompactSpace K] in
theorem double_sweep {S : Set K} {x y : K} {a b : K → ℝ}
    (hs : IsConnected S) (hx : x ∈ S) (hy : y ∈ S)
    (ca : Continuous a) (cb : Continuous b) :
    Icc (max (a x) (b x)) (min (a y) (b y)) ⊆ (a '' S) ∩ (b '' S) := by
  intro z hz
  exact ⟨hs.isPreconnected.intermediate_value hx hy ca.continuousOn
    ⟨(le_max_left _ _).trans hz.1,hz.2.trans (min_le_left _ _)⟩,
    hs.isPreconnected.intermediate_value hx hy cb.continuousOn
    ⟨(le_max_right _ _).trans hz.1,hz.2.trans (min_le_right _ _)⟩⟩

structure Turns (a b c : ℝ) (i j k : ℤ) : Prop where
  first : a = 90 + 360 * i
  second : b = 45 + 360 * j
  third : c = 45 + 360 * k

theorem observer_turns {a b c : ℝ} (h : Turns a b c (-1) 1 0) :
    a = -270 ∧ b = 405 ∧ c = 45 := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  norm_num at *
  exact ⟨h₁,h₂,h₃⟩

theorem first_barrier {a b c x y : ℝ} (h : Turns a b c (-1) 1 0)
    (e : y - x = a) (narrow : x - y < 270) : False := by
  linarith [(observer_turns h).1]

theorem second_barrier {a b c x y : ℝ} (h : Turns a b c (-1) 1 0)
    (e : y - x = b) (narrow : y - x < 405) : False := by
  linarith [(observer_turns h).2.1]

theorem acute_ratio (A B C : ℂ) (h : C - A = Complex.I * (B - A)) :
    ‖C-B‖ ^ 2 = 2 * ‖A-B‖ ^ 2 := by
  have e : C - B = (1 - Complex.I) * (A - B) := by linear_combination h
  have t : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
    norm_num [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [e, norm_mul, mul_pow, t]

inductive Model | u | v | w | z
  deriving DecidableEq

open Model

def letters : Model → List ℤ
  | u => [-1,2,3,-4,5,-6,-7,8,5,-9,6,-5]
  | v => [4,-6,10,-4,-11,2,6,-4,5,-3,-7,1]
  | w => [4,-3,-2,1,5,-6,9,-5,-8,7,6,-5]
  | z => [4,-6,-2,11,4,-10,6,-4,-1,7,3,-5]

def reduced : List ℤ → Bool
  | a :: b :: l => (a != -b) && reduced (b :: l)
  | _ => true

def marked (j : ℤ) : Bool := (8 ≤ j.natAbs) && (j.natAbs ≤ 11)

theorem blocks (m : Model) :
    (letters m).length = 12 ∧ reduced (letters m) = true ∧
    ((letters m).drop 1 |>.take 10).any marked = true ∧
    (letters m).all (fun j => j.natAbs ≤ 11) = true := by
  cases m <;> decide

theorem joints (m n : Model) :
    (letters m)[11]! ≠ -(letters n)[0]! ∨ (letters m)[10]! ≠ -(letters n)[1]! := by
  cases m <;> cases n <;> decide

theorem passage_scale {r q t u c : ℝ}
    (hu : 0 < u) (h₁ : t < r*q) (h₂ : t*c < q) (stop : u = r ∨ u*c = 1) : t < u*q := by
  rcases stop with h|h
  · rwa [h]
  · have eq : u * (t*c) = t := by linear_combination t * h
    exact eq ▸ (mul_lt_mul_of_pos_left h₂ hu)

/-- Opposite charges in every encoded symbol, for each pitch separately. -/
def cancels (l : List ℤ) : Bool :=
  l.all fun j => l.count j == l.count (-j)

theorem opposite_charges :
    cancels (letters u ++ letters w) = true ∧
    cancels (letters v ++ letters z) = true := by decide

end SquarePeg.SpiralCancellation
