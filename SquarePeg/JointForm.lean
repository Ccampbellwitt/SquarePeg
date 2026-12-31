import SquarePeg.JointGrid
import SquarePeg.TurnIndex

/-! The full three-direction cubical form on a triangular map.
The first coordinate is the marker, followed by the two base coordinates.
The cyclic permutation preserves orientation. The two sideways fluxes
vanish identically, including at mesh vertices on the zero set. -/
noncomputable section
namespace SquarePeg.JointForm
open Real Grid FoldTransport PhysicalSideIndex PhysicalCells JointSlice TurnIndex
open scoped unitInterval

/-- Real and imaginary parts of the second component are the last
residual and its selector, respectively. -/
def crossing (a b : Value) : ℝ :=
  ((bit b.2.re - bit a.2.re) * bit a.2.im : ℤ)

def fields (D : Collar) (h b : Window × I → ℝ) (p : Cube) : Value :=
  (raw D p.2,⟨h (p.2,p.1),b (p.2,p.1)⟩)

private theorem collapsed (a b c d : Value) (p : a.1 = b.1) (q : c.1 = d.1) :
    flux a b c d = 0 := by
  simp [flux,faceChange,p,q,delta]

variable (D : Collar) (h b : Window × I → ℝ)

theorem entry_eq (n i j k : ℕ) :
    entry crossing (fields D h b) n i j k * (2 * π) =
      (((bit (h ((node n j,node n k),node n (i+1))) -
        bit (h ((node n j,node n k),node n i))) *
        bit (b ((node n j,node n k),node n i)) : ℤ) : ℝ) * cell D n j k := by
  let g := TurnIndex.sample (fields D h b) n
  have y := collapsed (g i (j+1) k) (g (i+1) (j+1) k)
    (g i (j+1) (k+1)) (g (i+1) (j+1) (k+1)) rfl rfl
  have z := collapsed (g i j (k+1)) (g (i+1) j (k+1))
    (g i (j+1) (k+1)) (g (i+1) (j+1) (k+1)) rfl rfl
  unfold g at y z
  simp only [entry,form,y,z,mul_zero,sub_zero,add_zero]
  rw [flux,mul_assoc,div_mul_cancel₀ _ two_pi_pos.ne'] <;> rfl

/-- No limiting argument or local degree assumptions enter this equality. -/
theorem total_eq (n : ℕ) :
    TurnIndex.total crossing (fields D h b) n = JointGrid.sample D h b n := by
  rw [JointGrid.sample,eq_div_iff two_pi_pos.ne',TurnIndex.total,grid]
  simp_rw [Finset.sum_mul,entry_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [column,Int.cast_sum,Finset.sum_mul]

end SquarePeg.JointForm
