import SquarePeg.PairedDepthsTransfer
import SquarePeg.PairedDepthsSwitch

/-!
# Inner angular data from the outer chart

On the chart of size L/3 both forward marks are still in the original
chart. We can therefore construct the inner lift from the outer field,
then compute its integer by the transverse count. The common-cut theorem
below no longer assumes an independent inner angle.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Real
open scoped unitInterval

variable {v : ℝ → ℝ → ℂ} {L M : ℝ} {k : ℤ}

/-- The two axis inequalities in CornerLift already witness a positive
index. The difference of arguments is constant along a transverse cut. -/
theorem CornerLift.positive_index (w : CornerLift v L) (W : IndexedLift v L k)
    (lp : 0 < L) : 0 < k := by
  let d := fun t => w.angle (sectionPath L t) - W.angle (sectionPath L t)
  have m := section_mem lp le_rfl
  have cd : Continuous d := (w.continuous.comp_continuous (section_continuous L) m).sub
    (W.continuous.comp_continuous (section_continuous L) m)
  have ed (t) (_ : t ∈ univ) : Circle.exp (d t) = 1 := by
    unfold d
    rw [Circle.exp_sub,w.lift _ (m t),W.lift _ (m t),div_self']
  have e := Support.constant_exp isPreconnected_univ cd.continuousOn ed
    (mem_univ (0:I)) (mem_univ 1)
  simp only [d,section_start,section_finish] at e
  have l : L ∈ Ioc 0 L := ⟨lp,le_rfl⟩
  apply lt_of_not_ge
  intro n
  have n' : (k:ℝ) ≤ 0 := by exact_mod_cast n
  linarith only [e,(W.vertical _ l).1,(W.horizontal _ l).2,w.horizontal _ l,w.vertical _ l,
    mul_nonpos_of_nonpos_of_nonneg n' (by positivity : 0 ≤ 2*π),pi_pos]

variable {f g F G : ℝ → ℝ} {T : ℝ}

theorem inner_nonzero (hf : InCone f) (hg : InCone g)
    (nz : ∀ p ∈ chart L, outerVector f g p.1 p.2 ≠ 0) (size : 3*M ≤ L) :
    ∀ p ∈ chart M, innerVector f g p.1 p.2 ≠ 0 := by
  rintro ⟨r,x⟩ ⟨⟨rn,rm⟩,⟨xn,xm⟩,rx⟩ z
  dsimp at rn rm xn xm rx z
  let h := f r + g x
  have hn : 0 ≤ h := add_nonneg (nonnegative_height hf _) (nonnegative_height hg _)
  have bound : h ≤ r+x := add_le_add (cone_upper hf rn) (cone_upper hg xn)
  have mem : (r+h,x+h) ∈ chart L :=
    ⟨⟨add_nonneg rn hn,by dsimp; linarith only [rm,xm,bound,size]⟩,
      ⟨add_nonneg xn hn,by dsimp; linarith only [rm,xm,bound,size]⟩,
      by dsimp; linarith only [rx,hn]⟩
  change changes f g (r+h) (x+h) h = 0 at z
  have l := congrArg Complex.re z
  have b := congrArg Complex.im z
  simp only [changes,coords_re,coords_im,Complex.zero_re,Complex.zero_im,
    leftChange,rightChange,add_sub_cancel_right] at l b
  have e : f (r+h)+g (x+h) = h := by
    linarith only [l,b,show h = f r + g x from rfl]
  apply nz _ mem
  change outerVector f g (r+h) (x+h) = 0
  rw [outerVector,e,z]

theorem inner_index (W : IndexedLift (outerVector f g) L k)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (mp : 0 < M) (size : 3*M ≤ L) :
    Nonempty (IndexedLift (innerVector f g) M k) := by
  obtain ⟨j,⟨Z⟩⟩ := indexed_lift (inner_continuous cf cg)
    (inner_nonzero hf hg W.nonzero size) mp (inner_signs hf hg M)
  have e := transfer_index W Z hf hg cf cg (by linarith) mp
  subst j
  exact ⟨Z⟩

theorem inherit_inner (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (mp : 0 < M) (size : 3*M ≤ L) :
    Nonempty (CornerLift (innerVector f g) M) := by
  obtain ⟨k,⟨W⟩⟩ := indexed_lift (outer_continuous cf cg) w.nonzero
    (show 0 < L by linarith) (outer_signs hf hg L)
  obtain ⟨Z⟩ := inner_index W hf hg cf cg mp size
  exact ⟨Z.corner (w.positive_index W (by linarith))⟩

theorem chart_mono (le : M ≤ L) : chart M ⊆ chart L := by
  intro p h
  exact ⟨⟨h.1.1,h.1.2.trans le⟩,⟨h.2.1.1,h.2.1.2.trans le⟩,h.2.2⟩

def CornerLift.shrink (w : CornerLift v L) (le : M ≤ L) : CornerLift v M where
  angle := w.angle
  continuous := w.continuous.mono (chart_mono le)
  nonzero p hp := w.nonzero p (chart_mono le hp)
  lift p hp := w.lift p (chart_mono le hp)
  horizontal s hs := w.horizontal s ⟨hs.1,hs.2.trans le⟩
  vertical t ht := w.vertical t ⟨ht.1,ht.2.trans le⟩

/-- Only the outer angular input is required in this version. -/
theorem three_from_outer (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 6*T ≤ L) (fail : ∀ y ∈ Ioc 0 T, TopFailures f g F G y) :
    ∃ y ∈ Ioo 0 T, ∃ p q r : DepthTriple,
      CommonLevel f g y p ∧ CommonLevel f g y q ∧ CommonLevel f g y r ∧
      p ≠ q ∧ ExitOn f g F G p ∧ ExitOn f g F G q ∧
      0 < outerGap f g p ∧ 0 < outerGap f g q ∧ outerGap f g r < 0 := by
  obtain ⟨v⟩ := inherit_inner w hf hg cf cg (show 0 < 2*T by positivity) (by linarith)
  exact three_at_cut (w.shrink (by linarith : 2*T ≤ L)) v hf hg cf cg e j tp le_rfl fail

end SquarePeg.ArcReturn.PairedDepths
end
