import SquarePeg.PairedDepthsInterpolation
import SquarePeg.PairedDepthsOuterIndex

/-!
# Transferring a local index through scalar root sets

The two faces may be cut at different scales. A field on the cube
need only agree with the corresponding path along the zeros of the
scalar equation on each end. This avoids a choice of a root as the
parameter varies.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Real Set Grid Filter
open scoped unitInterval

def sectionPath (R : ℝ) (t : I) := (R*t.val,R*(1-t.val))

theorem section_continuous (R : ℝ) : Continuous (sectionPath R) := by
  unfold sectionPath
  fun_prop

@[simp] theorem section_sum (R : ℝ) (t : I) :
    (sectionPath R t).1 + (sectionPath R t).2 = R := by
  unfold sectionPath
  dsimp
  ring

@[simp] theorem section_start (R : ℝ) : sectionPath R 0 = (0,R) := by simp [sectionPath]
@[simp] theorem section_finish (R : ℝ) : sectionPath R 1 = (R,0) := by simp [sectionPath]

variable {R L M : ℝ} {v w : ℝ → ℝ → ℂ} {j k : ℤ}

theorem section_mem (rp : 0 < R) (rl : R ≤ L) (t : I) : sectionPath R t ∈ chart L := by
  have a : 0 ≤ (sectionPath R t).1 := mul_nonneg rp.le t.property.1
  have b : 0 ≤ (sectionPath R t).2 := mul_nonneg rp.le (sub_nonneg.mpr t.property.2)
  have s := section_sum R t
  exact ⟨⟨a,by linarith only [b,s,rl]⟩,⟨b,by linarith only [a,s,rl]⟩,s.symm ▸ rp⟩

/-- End faces are identified only along the scalar roots. -/
theorem face_index (W : IndexedLift v L k) (axes : AxisSigns v L)
    (cv : Continuous (Function.uncurry v)) (rp : 0 < R) (rl : R ≤ L)
    {V : Face → ℂ} {N : Face → ℝ} (field : Continuous V) (scalar : Continuous N)
    (neg : ∀ t, N (t,0) < 0) (pos : ∀ t, 0 < N (t,1))
    (agree : ∀ p, N p = 0 → V p = along v (sectionPath R) p.1) :
    ∀ᶠ n : ℕ in atTop, Odd n → signedGrid V N n = -((k:ℝ)*(2*π)) := by
  have m := section_mem rp rl
  have e : R ∈ Ioc 0 L := ⟨rp,rl⟩
  apply W.grid (section_continuous R) m (by simp) (by simp)
  refine ⟨field,scalar,clockwise_cont.comp (cv.comp (section_continuous R)),
    (fun t => clockwise_ne (W.nonzero _ (m t))),?_,?_,neg,pos,agree⟩
  · simpa [along] using (axes.vertical R e).1.ne
  simpa [along] using (axes.horizontal R e).1.ne'

/-- Equality of the actual integers, including their signs. -/
theorem transfer_grid (W : IndexedLift v L k) (Z : IndexedLift w M j)
    (av : AxisSigns v L) (aw : AxisSigns w M)
    (cv : Continuous (Function.uncurry v)) (cw : Continuous (Function.uncurry w))
    (rp : 0 < R) (rl : R ≤ L) (rm : R ≤ M)
    {V : Cube → ℂ} {N : Cube → ℝ} (field : Continuous V) (scalar : Continuous N)
    (neg : ∀ u t, N (u,t,0) < 0) (pos : ∀ u t, 0 < N (u,t,1))
    (sides : ∀ p, N p = 0 → (V p).im = 0 → p.2.1 ≠ 0 ∧ p.2.1 ≠ 1)
    (nz : ∀ p, N p = 0 → V p ≠ 0)
    (start : ∀ p, N (0,p) = 0 → V (0,p) = along v (sectionPath R) p.1)
    (finish : ∀ p, N (1,p) = 0 → V (1,p) = along w (sectionPath R) p.1) :
    k = j := by
  have i (p : Cube) (h : N p = 0) (e : (V p).im = 0) : Interior p.2 := by
    obtain ⟨a,b⟩ := sides p h e
    refine ⟨a,b,?_,?_⟩
    · intro y
      have l := neg p.1 p.2.1
      rw [← y,Prod.mk.eta,h] at l
      exact lt_irrefl _ l
    intro y
    have l := pos p.1 p.2.1
    rw [← y,Prod.mk.eta,h] at l
    exact lt_irrefl _ l
  have f (u : I) : Continuous (fun p => V (u,p)) :=
    field.comp (continuous_const.prodMk continuous_id)
  have s (u : I) : Continuous (fun p => N (u,p)) :=
    scalar.comp (continuous_const.prodMk continuous_id)
  exact equal_grid_index (face_index W av cv rp rl (f 0) (s 0) (neg 0) (pos 0) start)
    (face_index Z aw cw rp rm (f 1) (s 1) (neg 1) (pos 1) finish)
    (grid_invariant field scalar i nz)

end SquarePeg.ArcReturn.PairedDepths
end
