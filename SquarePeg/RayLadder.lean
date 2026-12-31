import SquarePeg.RayMarker

/-! Integer threshold and bridge algebra for the outward-ray
winding ladder. The actual Jordan-ray winding, clopen degree and
marker topology are paper inputs. -/
namespace SquarePeg.RayLadder
open scoped BigOperators

theorem short_threshold {w l j : ℤ} (hw : 0 ≤ w ∧ w ≤ 1) :
    1-2*j ≤ w-2*l ↔ l < j ∨ (l=j ∧ w=1) := by
  omega

theorem long_short_threshold {w k j : ℤ} (hw : 0 ≤ w ∧ w ≤ 1) :
    1-2*j ≤ 2*k-w ↔ 1-j ≤ k := by
  omega

theorem long_threshold {w k j : ℤ} (hw : 0 ≤ w ∧ w ≤ 1) :
    2*j ≤ 2*k-w ↔ j < k ∨ (k=j ∧ w=0) := by
  omega

theorem short_long_threshold {w l j : ℤ} (hw : 0 ≤ w ∧ w ≤ 1) :
    2*j ≤ w-2*l ↔ l ≤ -j := by
  omega

/-- The wide short threshold is constant ONE across a narrow
long marker. This is the endpoint of the ordered prefixMass degree. -/
theorem prefix_endpoint {w : ℤ} (hw : 0 ≤ w ∧ w ≤ 1) :
    -1 ≤ -w := by
  omega

theorem exterior_endpoints :
    (-1:ℤ) > 2*(-1)-0 ∧ (0:ℤ) ≥ -1 ∧
    (0:ℤ) > 2*(-1)-0 := by
  norm_num

theorem interior_companion_endpoint : (2*(0:ℤ)-1)<0 := by
  norm_num

/-- The constant interior coordinate along a bridge between adjacent
exterior colors forces the required two endpoint modes. -/
theorem bridge_modes {j ka kb da db : ℤ}
    (ha : ka ≤ -1) (hb : 0 ≤ kb)
    (hda : 0 ≤ da ∧ da ≤ 1) (hdb : 0 ≤ db ∧ db ≤ 1)
    (left : j=ka+da) (right : j=kb+db) :
    j=0 ∧ ka = -1 ∧ kb=0 ∧ da=1 ∧ db=0 := by
  omega

/-- Signed increments of an integer potential telescope. -/
theorem prefix_telescope (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f i-f (i+1))) = f 0-f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih] <;> ring

/-- Ordered product mass: each long fiber has prefix mass −1,
and the selected long fibers have total mass +1. The existence
and continuity of the geometric fiber masses are separate. -/
theorem ordered_product {ι : Type*} (s : Finset ι)
    (prefixMass mass : ι → ℤ)
    (hp : ∀ i ∈ s, prefixMass i = -1)
    (hm : (∑ i ∈ s, mass i)=1) :
    (∑ i ∈ s, prefixMass i * mass i) = -1 := by
  calc
    _ = ∑ i ∈ s, -(mass i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hp i hi] <;> ring
    _ = -(∑ i ∈ s, mass i) := Finset.sum_neg_distrib
    _ = -1 := by rw [hm]

end SquarePeg.RayLadder
