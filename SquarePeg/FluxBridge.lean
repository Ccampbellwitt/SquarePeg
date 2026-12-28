import SquarePeg.BoxWinding
import SquarePeg.RayEscape

/-! Join two deformations with a common initial face. Unselected zeros
may lie anywhere, including the side faces of the two cubes. -/

noncomputable section
namespace SquarePeg.FluxBridge
open Set Grid DiagonalMeans Filter
open scoped unitInterval

def Outer (x : Cube) : Prop := x.1 = 1 ∨ ¬ Inside x.2

theorem closed_outer : IsClosed {p : Cube | Outer p} := by
  have op : IsOpen {p : Cube | Inside p.2} :=
    (isOpen_ne.preimage (continuous_fst.comp continuous_snd)).inter
      ((isOpen_ne.preimage (continuous_fst.comp continuous_snd)).inter
        ((isOpen_ne.preimage (continuous_snd.comp continuous_snd)).inter
          (isOpen_ne.preimage (continuous_snd.comp continuous_snd))))
  exact (isClosed_eq continuous_fst continuous_const).union op.isClosed_compl

/-- If the selected part misses all outer faces, it contributes zero
to the winding on the common face. The weight has the prescribed sign
at every initial zero. -/
theorem local_zero (G : Cube → ℂ) (h : Cube → ℝ)
    (cg : Continuous G) (ch : Continuous h)
    (inside : ∀ p, G (0,p) = 0 → Inside p)
    (sep : ∀ x, G x = 0 → h x ≠ 0)
    (outside : ∀ x, G x = 0 → Outer x → 0 < h x) :
    ∃ k : Cube → ℝ, Continuous k ∧
      (∀ p, G (0,p) = 0 → 0 < k (0,p) * h (0,p)) ∧
      ∀ᶠ n : ℕ in atTop, maskedFaceFlux G k n 0 = 0 := by
  let L := {x | G x = 0 ∧ h x ≤ 0}
  let R := {x | G x = 0 ∧ 0 ≤ h x} ∪ {x | Outer x}
  have cl : IsClosed L := (isClosed_eq cg continuous_const).inter (isClosed_le ch continuous_const)
  have cr : IsClosed R := ((isClosed_eq cg continuous_const).inter
    (isClosed_le continuous_const ch)).union closed_outer
  have dis : Disjoint L R := by
    refine disjoint_left.mpr ?_
    rintro x ⟨e,l⟩ (⟨_,p⟩|o)
    · exact sep x e (le_antisymm l p)
    · exact not_lt.mpr l (outside x e o)
  obtain ⟨f,z,o,_⟩ := exists_continuous_zero_one_of_isClosed cl cr dis
  let k := fun x => f x - 1/4
  have ck : Continuous k := f.continuous.sub continuous_const
  let w := fun x => max (2*f x - 1) 0
  let H := fun x : Cube => G x + (w x : ℂ) * (G (0,x.2) - G x)
  have cw : Continuous w := by unfold w; fun_prop
  have cH : Continuous H := by unfold H; fun_prop
  have ini (p : Box) : H (0,p) = G (0,p) := by simp [H]
  have out (x : Cube) (e : Outer x) : f x = 1 := o (Or.inr e)
  have nz (x : Cube) (e : H x = 0) : Inside x.2 := by
    by_contra b
    have eq : H x = G (0,x.2) := by
      unfold H w
      rw [out x (.inr b)]
      norm_num
    exact b (inside _ (eq.symm.trans e))
  have sign (x) (e : G x = 0) : 0 < k x * h x := by
    unfold k
    rcases lt_or_gt_of_ne (sep x e) with a|a
    · rw [z (show x ∈ L from ⟨e,a.le⟩)]
      exact mul_pos_of_neg_of_neg (by norm_num) a
    · rw [o (show x ∈ R from .inl ⟨e,a.le⟩)]
      exact mul_pos (by norm_num) a
  have good (x) (e : H x = 0) : k x ≠ 0 := by
    intro b
    have v : w x = 0 := by unfold w; unfold k at b; rw [max_eq_right (by linarith)]
    have a : G x = 0 := by simpa [H,v] using e
    exact (ne_of_gt (sign x a)) (by rw [b,zero_mul])
  refine ⟨k,ck,fun p => sign (0,p),?_⟩
  filter_upwards [masked_cube_flux cH ck nz good] with n hn
  have last : maskedFaceFlux H k n 1 = 0 := by
    have pos (p : Box) : ¬ k (1,p) < 0 := by
      unfold k
      rw [out _ (.inl rfl)]
      norm_num
    simp [maskedFaceFlux,pos]
  have eq : maskedFaceFlux G k n 0 = maskedFaceFlux H k n 0 := by
    simp only [maskedFaceFlux,faceCurl,ini]
  exact eq.trans (hn.1.trans last)

end SquarePeg.FluxBridge
