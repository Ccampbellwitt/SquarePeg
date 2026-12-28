import SquarePeg.PairedDepthsLatticeBox
import SquarePeg.PairedDepthsSwitch

/-! # A scalar function on a three-dimensional box

The first coordinate is the cutoff, the second the retreat and
the third the shift, each scaled to [0,1]. The continuous scalar
mask is positive on an isolated part of the tangential zeros.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Set

abbrev Vec := Axis → ℝ

def domain : Set Vec := {x | ∀ i, x i ∈ Icc 0 1}

def change (x : Vec) (i : Axis) (a : ℝ) : Vec := fun j => if j = i then a else x j

def Tangent (D : Vec → Vec) (x : Vec) : Prop := D x 1 = 0 ∧ D x 2 = 0

def Blocked (D : Vec → Vec) (x : Vec) : Prop :=
  ∀ i, (x i < 1 → D x i ≤ 0) ∧ (0 < x i → 0 ≤ D x i)

/-- An ordinary coordinate slope, allowing a strictly increasing
reparametrization of each edge. Only the sign of the scale factor is
used, so it need not have a uniform positive lower bound. -/
def EdgeComparison (U : Vec → ℝ) (D : Vec → Vec) : Prop :=
  ∀ a i s, ∃ t ∈ Icc (0:ℝ) 1, ∃ k > (0:ℝ),
    U (change a i (a i + s)) - U a = D (change a i (a i + t*s)) i * s * k

structure RegularBox (U : Vec → ℝ) (D : Vec → Vec) : Prop where
  cont : Continuous U
  slopes : Continuous D
  edges : EdgeComparison U D
  critical : ∀ x ∈ domain, (∀ i, D x i = 0) → x 0 = 0 ∧ U x = 0
  left : ∀ x ∈ domain, x 2 = 0 → 0 < U x ∧ D x 2 < 0
  right : ∀ x ∈ domain, x 2 = 1 → 0 < U x ∧ 0 < D x 2
  blocked : ∀ x ∈ domain, 0 < x 2 → x 2 < 1 → 0 < U x → Blocked D x →
    x 0 = 1 ∧ Tangent D x ∧ 0 < D x 0

structure Selected (D : Vec → Vec) (m : Vec → ℝ) : Prop where
  cont : Continuous m
  strict : ∀ x ∈ domain, Tangent D x → m x ≠ 0
  inside : ∀ x ∈ domain, 0 ≤ m x →
    0 < x 0 ∧ x 1 ∈ Ioo 0 1 ∧ x 2 ∈ Ioo 0 1 ∧ 0 < D x 0
  full : ∀ x ∈ domain, x 0 = 1 → Tangent D x → 0 < D x 0 → 0 < m x

def Rail (U : Vec → ℝ) (b : ℝ) : Prop :=
  ∀ x ∈ domain, x 0 = 1 → x 1 = b → 0 < U x

def Failed (U : Vec → ℝ) (D : Vec → Vec) : Prop :=
  ∃ x ∈ domain, x 0 = 1 ∧ Tangent D x ∧ 0 < D x 0 ∧
    ∃ u ∈ Ioc 0 (x 1), U (change x 1 u) ≤ 0

theorem domain_compact : IsCompact domain :=
  by
    simpa [domain, Set.pi, Set.setOf_forall] using
      (isCompact_univ_pi (fun _ : Axis => isCompact_Icc (a := (0:ℝ)) (b := 1)))

theorem change_cont (i : Axis) : Continuous (fun p : Vec × ℝ => change p.1 i p.2) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simp [change,h,continuous_snd]
  simpa only [change,if_neg h] using (continuous_apply j).comp (continuous_fst (Y := ℝ) (X := Vec))

@[simp] theorem change_same (x : Vec) (i : Axis) : change x i (x i) = x := by
  funext j
  by_cases e : j = i <;> simp [change,e]

theorem change_mem {x : Vec} (hx : x ∈ domain) (i : Axis) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : change x i t ∈ domain := by
  intro j
  by_cases e : j = i
  · simpa [change, e] using ht
  simpa [change,e] using hx j

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
