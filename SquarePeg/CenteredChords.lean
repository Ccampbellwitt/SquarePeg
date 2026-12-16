import SquarePeg.NestedChords

/-!
# A centered pair on the original curve

The zero tilt and zero slope member gives a genuine rhombus.
The conclusion specifies the geometric order, with no claim on
the cyclic order of the marks around the original curve.
-/

noncomputable section
namespace SquarePeg.Bisector
open Set
open scoped unitInterval

private theorem frame {p : Pair} (ha : 0 < len p.1) (hb : 0 < len p.2)
    (le : len p.1 ≤ len p.2) (per : dir p.2 = Complex.I * dir p.1)
    (eq : disp p = 0) :
    ∃ (Z V : ℂ) (r : ℝ), V ≠ 0 ∧ 1 ≤ r ∧
      p.1.1 = Z-V ∧ p.1.2 = Z+V ∧ p.2.1 = Z-r*Complex.I*V ∧ p.2.2 = Z+r*Complex.I*V := by
  let r := len p.2 / len p.1
  have ne := norm_pos_iff.mp (show 0 < ‖vec p.1‖ from ha)
  have e : (r:ℂ) * Complex.I * vec p.1 = vec p.2 := by
    rw [← dir_mul _ ha,← dir_mul _ hb,per]
    calc
      _ = Complex.I * dir p.1 * ((r:ℂ) * len p.1) := by ring
      _ = _ := by rw [← Complex.ofReal_mul,show r * len p.1 = len p.2 from
        div_mul_cancel₀ _ ha.ne']
  have same : total p.1 = total p.2 := (sub_eq_zero.mp eq).symm
  refine ⟨total p.1 / 2,vec p.1 / 2,r,div_ne_zero ne (by norm_num),
    (one_le_div ha).mpr le,?_,?_,?_,?_⟩
  · unfold total vec; ring
  · unfold total vec; ring
  · rw [same,← mul_div_assoc,e]
    unfold total vec; ring
  · rw [same,← mul_div_assoc,e]
    unfold total vec; ring

/-- A rhombus, allowing the two diagonal lengths to differ by a
factor r. Only the case r = 1 gives the square being sought. -/
theorem centered_rhombus {γ : Circle → ℂ} (hc : Continuous γ) (hin : Function.Injective γ) :
    ∃ (Z V : ℂ) (r : ℝ), V ≠ 0 ∧ 1 ≤ r ∧ Z-V ∈ range γ ∧ Z+V ∈ range γ ∧
      Z-r*Complex.I*V ∈ range γ ∧ Z+r*Complex.I*V ∈ range γ := by
  obtain ⟨O,D,P,R,hd,_,mem,sw⟩ := nested_chords hc hin
  obtain ⟨c,W,hc',h⟩ := sw 0 1 zero_lt_one (by norm_num)
  obtain ⟨p,hp,ep⟩ := h.slopes 0 (by norm_num)
  have zero : disp p = 0 := by
    rw [ep,show (⟨0,0⟩ : ℂ) = 0 from rfl,zero_mul]
  obtain ⟨lo,le⟩ := h.lengths p hp
  obtain ⟨Z,V,r,hv,hr,a,b,d,e⟩ := frame (hc'.trans_le lo) (hc'.trans_le (lo.trans le))
    le (h.perpendicular p hp) zero
  obtain ⟨first,second⟩ := h.split p hp
  obtain ⟨u,v⟩ := first.mem
  obtain ⟨x,y⟩ := second.mem
  rw [a] at u
  rw [b] at v
  rw [d] at x
  rw [e] at y
  refine ⟨O+D*Z,D*V,r,mul_ne_zero hd hv,hr,?_,?_,?_,?_⟩
  · convert mem _ u using 1; ring
  · convert mem _ v using 1; ring
  · convert mem _ x using 1; ring
  · convert mem _ y using 1; ring

end SquarePeg.Bisector
