import SquarePeg.HeightEnvelope
import SquarePeg.PeakSquare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# An integral test on the heights at a graph tip

Integrate the largest drop across each abscissa. No variation bound
is needed. Both extrema are monotone, so their difference with
negative part removed is integrable even for a compact point set.
-/

noncomputable section
namespace SquarePeg.DropIntegral
open Set MeasureTheory ProfileSteps ProfilePeaks HeightEnvelope DropCost

variable {A B : Set ProfileSteps.Point} {R X P T : ℝ} {a : ProfileSteps.Point}

def total (B : Set ProfileSteps.Point) (T x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, loss B T t

theorem integrable (k : IsCompact B) (T x y : ℝ) :
    IntervalIntegrable (loss B T) volume x y := by
  have m : Monotone (fun t => min (high B t) (low B T t)) :=
    fun _ _ h => min_le_min (high_mono k h) (low_mono k T h)
  exact (high_mono k).intervalIntegrable.sub m.intervalIntegrable

theorem difference (k : IsCompact B) (T x y : ℝ) :
    total B T y - total B T x = ∫ t in x..y, loss B T t := by
  have h := intervalIntegral.integral_add_adjacent_intervals (integrable k T 0 x) (integrable k T x y)
  unfold total
  linarith only [h]

theorem cost (k : IsCompact B) (T : ℝ) : Cost B T (total B T) := by
  refine ⟨by simp [total],?_,?_⟩
  · intro x hx y hy h
    apply sub_nonneg.mp
    rw [difference k]
    exact intervalIntegral.integral_nonneg_of_forall h (loss_nonneg B T)
  · intro d hd c hc _ ht _ x hx
    rw [difference k]
    have ci : IntervalIntegrable (fun _ => d.2-c.2) volume x c.1 := intervalIntegrable_const
    have z := intervalIntegral.integral_mono_on hx.2 ci (integrable k T x c.1)
      (fun _ h => drop_le k hd hc ht ⟨hx.1.trans h.1,h.2⟩)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at z
    exact z

theorem bound (f : Leads A B R) (k : IsCompact B) (hX : X ≤ R) (cap : Cap A X P)
    (ha : a ∈ A) (hx : a.1 ≤ X) (hp : 0 < a.2) :
    a.2^2 < 2 * total B (X+P) (X+P) :=
  DropCost.bound f hX cap (cost k _) ha hx hp

theorem violation (k : IsCompact B) (cap : Cap A X P)
    (ha : a ∈ A) (hx : a.1 ≤ X) (hp : 0 < a.2)
    (e : 2 * total B (X+P) (X+P) ≤ a.2^2) : PeakSquare.Violation A B X :=
  ⟨a,ha,hx,hp,Or.inr ⟨P,_,cap,cost k _,Or.inl e⟩⟩

end SquarePeg.DropIntegral
end
