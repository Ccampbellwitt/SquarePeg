import SquarePeg.JumpTrack
import SquarePeg.OuterTurns

/-!
# The four readings of a single family of exterior parents

Use b < c < d < b+1 as in Hull.Frame. In each row the compared
point is exactly the missing point P. All three X,Y,Z projections
use the same lifted parameters, including at the two witnesses.
-/
noncomputable section
namespace SquarePeg.SidePasting
open Set Exchange Hull

variable {γ : ℝ → ℂ} {a : Sectors γ} {T : Type*} [TopologicalSpace T]
  {b c d : T → ℝ} {p : T → ℂ}

namespace Test
variable (j : Test)

def pair (b c d : T → ℝ) (x : T) : Plane := match j with
  | E => (c x,d x)
  | F => (d x,b x+1)
  | G | GV => (c x,b x+1)

theorem point {k : Chart γ} (f : Frame k b c d p) (x : T) :
    atPair γ j.Z (j.pair b c d x) = p x := by
  have key (z : ℂ) : Complex.I * (Complex.I * z) = -z := by
    rw [← mul_assoc,Complex.I_mul_I,neg_one_mul]
  cases j <;> simp only [atPair,pair,Z,f.per (b x),f.B,f.D]
  · rw [add_sub_cancel_left,key]
    ring
  · rw [show p x+Complex.I*(γ (c x)-p x)-(γ (c x)+Complex.I*(γ (c x)-p x)) =
        -(γ (c x)-p x) by ring,mul_neg]
    ring
  all_goals
    rw [add_mul,one_mul,mul_sub Complex.I (_+_) _,mul_add Complex.I,key]
    ring

theorem pair_mem {k : Chart γ} (f : Frame k b c d p) (x : T) {r : ℝ}
    (hr : b x+1-c x < r) : j.pair b c d x ∈ band r := by
  obtain ⟨l,m,n⟩ := f.ord x
  cases j <;> constructor <;> simp only [pair] <;> linarith

theorem pair_cont {k : Chart γ} (f : Frame k b c d p) : Continuous (j.pair b c d) := by
  have k := f.cb.add (continuous_const (y := (1:ℝ)))
  cases j
  · exact f.cc.prodMk f.cd
  · exact f.cd.prodMk k
  · exact f.cc.prodMk k
  · exact f.cc.prodMk k

end Test

def access (k : Chart γ) (b c d : T → ℝ) (p : T → ℂ) (x : T) :=
  k.χ (p x) (γ (b x)) - k.χ (γ (c x)) (γ (d x))

structure Neutral (a : Sectors γ) (b c d : T → ℝ) (p : T → ℂ) : Prop
    extends Frame a.k b c d p where
  exterior : ∀ x, a.ρ (p x) < 0
  prev : ∀ x, a.k.χ (p x) (γ (b x)) - a.k.χ (p x) (γ (c x)) - 1/4 = 0
  diag : ∀ x, a.k.χ (p x) (γ (d x)) - a.k.χ (p x) (γ (c x)) - 1/8 = 0
  first : ∀ x, a.k.X (p x) (γ (b x)) (γ (c x)) (γ (d x)) = 0
  second : ∀ x, a.k.Y (p x) (γ (b x)) (γ (c x)) (γ (d x)) = 0

namespace Neutral
variable (f : Neutral a b c d p)
include f

theorem levels (h : Calibrated a) (j : Test) (x : T) :
    j.level a (j.pair b c d x) =
      if j.sign = 1 then access a.k b c d p x else
        1 - (access a.k b c d p x + (b x+1-c x)) := by
  have prev := f.prev x
  have diag := f.diag x
  have l := f.first x
  have r := f.second x
  unfold Chart.X at l
  unfold Chart.Y at r
  obtain ⟨s,u,v⟩ := f.ord x
  have gap' := h.forward (u := c x) (v := b x+1) (by linarith) (by linarith)
  rw [gap,f.per] at gap'
  rw [Test.level,j.point f.toFrame]
  cases j <;>
    norm_num [Sectors.exterior,Test.atPair,Test.X,Test.Y,Test.sign,Test.pair,access,f.per (b x)] <;>
    linarith

end Neutral

theorem Test.Track.reverse {j : Test} {l u : Plane} {δ r : ℝ} {K : Set Plane}
    (f : j.Track a u l δ r K) : j.Track a l u δ r K := by
  refine ⟨f.compact, f.connected, f.ordered, f.actual, f.label, f.side, ?_, ?_,
    f.covers, f.floor⟩
  · rw [segment_symm]
    exact f.high
  · rw [segment_symm]
    exact f.low

/-- The four tests use one pair of parents. Each produces its own
connected set, potentially with a different sign of the fourth point. -/
theorem Neutral.paired [PreconnectedSpace T] (f : Neutral a b c d p)
    (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ)) :
    ∃ r > 0, ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∃ t > 0,
      ∀ l u : T, b l+1-c l < t → b u+1-c u < t →
        access a.k b c d p l + (b l+1-c l) < 1/2 → 1/2 < access a.k b c d p u →
          ∀ j : Test, ∃ K, j.Track a (j.pair b c d l) (j.pair b c d u) δ r K := by
  obtain ⟨r,hr,tracks⟩ := Test.tracks h miss
  refine ⟨r,hr,?_⟩
  intro δ pos bd
  obtain ⟨t,ht,go⟩ := tracks δ pos bd
  refine ⟨t,ht,?_⟩
  intro l u bl bu low high j
  have sub : range (j.pair b c d) ⊆ band 1 := by
    rintro _ ⟨x,rfl⟩
    exact j.pair_mem f.toFrame x (by linarith [(f.ord x).1])
  have out : j.exteriorOn a (range (j.pair b c d)) := by
    rintro _ ⟨x,rfl⟩
    rw [j.point f.toFrame]
    exact f.exterior _
  have conn := isPreconnected_range (j.pair_cont f.toFrame)
  have ml := j.pair_mem f.toFrame l bl
  have mu := j.pair_mem f.toFrame u bu
  have gap (x : T) : 0 < b x+1-c x := by
    linarith [(f.ord x).2.1,(f.ord x).2.2]
  by_cases e : j.sign = 1
  · obtain ⟨K,hK⟩ := go j conn sub out (mem_range_self u) (mem_range_self l) mu ml
      (by rw [f.levels h,if_pos e]; exact high)
      (by rw [f.levels h,if_pos e]; linarith [gap l])
    exact ⟨K,hK.reverse⟩
  exact go j conn sub out (mem_range_self l) (mem_range_self u) ml mu
    (by rw [f.levels h,if_neg e]; linarith)
    (by rw [f.levels h,if_neg e]; linarith [gap u])

end SquarePeg.SidePasting
