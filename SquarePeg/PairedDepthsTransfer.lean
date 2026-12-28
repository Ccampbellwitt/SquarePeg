import SquarePeg.PairedDepthsTransverse

/-!
# Equality of the outer and inner angular indices

The scalar equation is the suspension from the outer to the inner
height sum. At both ends we read the index on the line a+b=R.
The homotopy uses the full scalar zero set. The inner marks are
allowed to be nonpositive in the intermediate calculation.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Grid Real
open scoped unitInterval

def movingHeight (R : ℝ) (p : Cube) := 3*R*p.2.2.val

def movingNormal (f g : ℝ → ℝ) (R : ℝ) (p : Cube) :=
  suspended f g (sectionPath R p.2.1).1 (sectionPath R p.2.1).2 (movingHeight R p) p.1.val

def movingChanges (f g : ℝ → ℝ) (R : ℝ) (p : Cube) :=
  clockwise (changes f g ((sectionPath R p.2.1).1 + p.1.val*movingHeight R p)
    ((sectionPath R p.2.1).2 + p.1.val*movingHeight R p) (movingHeight R p))

variable {f g : ℝ → ℝ} {R L M : ℝ} {j k : ℤ}

theorem moving_cont (cf : Continuous f) (cg : Continuous g) (R : ℝ) :
    Continuous (movingChanges f g R) ∧ Continuous (movingNormal f g R) := by
  have cp : Continuous (fun p : Cube => sectionPath R p.2.1) :=
    (section_continuous R).comp (continuous_fst.comp continuous_snd)
  have ch : Continuous (movingHeight R) := by unfold movingHeight; fun_prop
  have ca := cp.fst
  have cb := cp.snd
  constructor
  · unfold movingChanges changes
    apply clockwise_cont.comp
    apply coords_cont
    · unfold leftChange; fun_prop
    unfold rightChange; fun_prop
  unfold movingNormal suspended
  fun_prop

theorem moving_sides (hf : InCone f) (hg : InCone g) (rp : 0 < R) (p : Cube)
    (root : movingNormal f g R p = 0) (eq : (movingChanges f g R p).im = 0) :
    p.2.1 ≠ 0 ∧ p.2.1 ≠ 1 := by
  have m := section_mem rp le_rfl p.2.1
  have hn : 0 ≤ movingHeight R p := mul_nonneg (by positivity) p.2.2.property.1
  have b := (suspension_size hf hg m.1.1 m.2.1.1 hn p.1.property root.le).2
  simp only [movingChanges,clockwise_im,changes,coords_re,neg_eq_zero] at eq
  obtain ⟨l,r⟩ := suspension_sides hf m.1.1 m.2.1.1 m.2.2 hn p.1.property b eq
  constructor
  · intro e
    simp [e] at l
  intro e
  simp [e] at r

theorem moving_endpoints (f g : ℝ → ℝ) (R : ℝ) (p : Face) :
    (movingNormal f g R (0,p) = 0 →
      movingChanges f g R (0,p) = along (outerVector f g) (sectionPath R) p.1) ∧
    (movingNormal f g R (1,p) = 0 →
      movingChanges f g R (1,p) = along (innerVector f g) (sectionPath R) p.1) := by
  constructor
  · intro eq
    simp [movingNormal,suspended,movingHeight,sub_eq_zero] at eq
    simp [movingChanges,movingHeight,along,outerVector,eq]
  intro eq
  simp [movingNormal,suspended,movingHeight,sub_eq_zero] at eq
  simp [movingChanges,movingHeight,along,innerVector,eq]

theorem transfer_index (W : IndexedLift (outerVector f g) L k)
    (Z : IndexedLift (innerVector f g) M j)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (lp : 0 < L) (mp : 0 < M) : k = j := by
  let R := min (L/2) M
  have rp : 0 < R := lt_min (half_pos lp) mp
  have sz : 2*R ≤ L := by linarith only [show R ≤ L/2 from min_le_left _ _]
  obtain ⟨cv,cn⟩ := moving_cont cf cg R
  apply transfer_grid W Z (outer_signs hf hg L) (inner_signs hf hg M)
    (outer_continuous cf cg) (inner_continuous cf cg) rp (by linarith only [sz,rp])
    (min_le_right _ _) cv cn _ _ (moving_sides hf hg rp) _
    (fun p => (moving_endpoints f g R p).1) (fun p => (moving_endpoints f g R p).2)
  · intro u t
    have m := section_mem rp le_rfl t
    simpa [movingNormal,movingHeight] using
      suspension_bottom hf hg m.1.1 m.2.2 u.val
  · intro u t
    have m := section_mem rp le_rfl t
    simpa [movingNormal,movingHeight] using
      suspension_top hf hg m.1.1 m.2.1.1 m.2.2 u.property
  intro p eq
  have m := section_mem rp le_rfl p.2.1
  have hn : 0 ≤ movingHeight R p := mul_nonneg (by positivity) p.2.2.property.1
  exact clockwise_ne (suspension_zero hf hg m.1.1 m.2.1.1 m.2.2 (by rwa [section_sum])
    hn p.1.property W.nonzero eq)

end SquarePeg.ArcReturn.PairedDepths
end
