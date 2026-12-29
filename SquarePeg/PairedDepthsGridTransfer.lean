import SquarePeg.PairedDepthsInterpolation
import SquarePeg.PairedDepthsOuterIndex

/-!
# Transfer of the index from outer marks to inner marks

The transverse cut has constant sum R. On this cut the scalar equation
interpolates between the outer and inner prescriptions of the retreat.
All solutions are used, including when the intermediate prescription
is multivalued. The count is the signed grid count already normalized
in PairedDepthsGridIndex.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Real Grid AlignedIncidence Filter
open scoped unitInterval

variable {f g : ℝ → ℝ} {L R : ℝ} {k j : ℤ}

theorem inner_nonvanishing (hf : InCone f) (hg : InCone g)
    (size : 3*R ≤ L) (nz : ∀ p ∈ chart L, outerVector f g p.1 p.2 ≠ 0) :
    ∀ p ∈ chart R, innerVector f g p.1 p.2 ≠ 0 := by
  rintro ⟨r,x⟩ ⟨⟨rn,rb⟩,⟨xn,xb⟩,pos⟩ z
  dsimp only at rn rb xn xb pos z
  let h := f r+g x
  have hn : 0 ≤ h := add_nonneg (nonnegative_height hf _) (nonnegative_height hg _)
  have hb : h ≤ r+x := add_le_add (cone_upper hf rn) (cone_upper hg xn)
  have mem : (r+h,x+h) ∈ chart L := by
    refine ⟨⟨add_nonneg rn hn,?_⟩,⟨add_nonneg xn hn,?_⟩,?_⟩ <;>
      dsimp only <;> linarith only [size,rb,xb,pos,hn,hb]
  change changes f g (r+h) (x+h) h = 0 at z
  have l := congrArg Complex.re z
  have m := congrArg Complex.im z
  simp only [changes,coords_re,coords_im,Complex.zero_re,Complex.zero_im,
    leftChange,rightChange,add_sub_cancel_right] at l m
  have e : f (r+h) + g (x+h) = h := by
    have hval : h = f r+g x := rfl
    linarith only [hval,l,m]
  apply nz _ mem
  change outerVector f g (r+h) (x+h) = 0
  rw [outerVector,e,z]

namespace Transfer

def cut (R : ℝ) (v : I) : ℝ × ℝ := (R*v.val,R*(1-v.val))

def height (R : ℝ) (w : I) : ℝ := 3*R*w.val

def field (f g : ℝ → ℝ) (R : ℝ) (p : Cube) : ℂ :=
  clockwise (changes f g ((cut R p.2.1).1+p.1.val*height R p.2.2)
    ((cut R p.2.1).2+p.1.val*height R p.2.2) (height R p.2.2))

def scalar (f g : ℝ → ℝ) (R : ℝ) (p : Cube) : ℝ :=
  suspended f g (cut R p.2.1).1 (cut R p.2.1).2 (height R p.2.2) p.1.val

theorem cut_sum (R : ℝ) (v : I) : (cut R v).1+(cut R v).2 = R := by
  unfold cut
  dsimp only
  ring

theorem cut_mem (rp : 0 < R) (bound : R ≤ L) (v : I) : cut R v ∈ chart L := by
  have a := mul_nonneg rp.le v.property.1
  have b := mul_nonneg rp.le (sub_nonneg.mpr v.property.2)
  refine ⟨⟨a,?_⟩,⟨b,?_⟩,(cut_sum R v).symm ▸ rp⟩ <;>
    unfold cut <;> dsimp only <;> linarith only [a,b,bound]

theorem field_cont (R : ℝ) (cf : Continuous f) (cg : Continuous g) :
    Continuous (field f g R) := by
  unfold field cut height
  apply clockwise_cont.comp
  unfold changes
  apply coords_cont
  · unfold leftChange; fun_prop
  unfold rightChange; fun_prop

theorem scalar_cont (R : ℝ) (cf : Continuous f) (cg : Continuous g) :
    Continuous (scalar f g R) := by
  unfold scalar suspended cut height
  fun_prop

theorem bottom (hf : InCone f) (hg : InCone g) (rp : 0 < R)
    (u v : I) : scalar f g R (u,v,0) < 0 := by
  have c := cut_mem rp le_rfl v
  simpa [scalar,height] using suspension_bottom hf hg c.1.1 c.2.2 u.val

theorem top (hf : InCone f) (hg : InCone g) (rp : 0 < R)
    (u v : I) : 0 < scalar f g R (u,v,1) := by
  have c := cut_mem rp le_rfl v
  simpa [scalar,height,cut_sum] using suspension_top hf hg c.1.1 c.2.1.1 c.2.2 u.property

theorem inside (hf : InCone f) (hg : InCone g) (rp : 0 < R) (p : Cube)
    (n : scalar f g R p = 0) (z : (field f g R p).im = 0) :
    Interior p.2 := by
  rcases p with ⟨u,v,w⟩
  have c := cut_mem rp le_rfl v
  have hn : 0 ≤ height R w := mul_nonneg (by positivity) w.property.1
  have bound := (suspension_size hf hg c.1.1 c.2.1.1 hn u.property n.le).2
  simp only [field,clockwise_im,changes,coords_re,neg_eq_zero] at z
  obtain ⟨l,r⟩ := suspension_sides hf c.1.1 c.2.1.1 c.2.2 hn u.property bound z
  change v ≠ 0 ∧ v ≠ 1 ∧ w ≠ 0 ∧ w ≠ 1
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    simp [e,cut] at l
  · intro e
    simp [e,cut] at r
  · intro e
    subst w
    exact (bottom hf hg rp u v).ne n
  intro e
  subst w
  exact (top hf hg rp u v).ne' n

theorem stable (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (rp : 0 < R) (sz : 2*R ≤ L) (nz : ∀ p ∈ chart L, outerVector f g p.1 p.2 ≠ 0) :
    ∀ᶠ n : ℕ in atTop, signedGrid (fun p => field f g R (0,p)) (fun p => scalar f g R (0,p)) n =
      signedGrid (fun p => field f g R (1,p)) (fun p => scalar f g R (1,p)) n := by
  apply grid_invariant (field_cont R cf cg) (scalar_cont R cf cg) (inside hf hg rp)
  intro p eq
  have c := cut_mem rp le_rfl p.2.1
  exact clockwise_ne (suspension_zero hf hg c.1.1 c.2.1.1 c.2.2
    (by rw [cut_sum]; exact sz) (mul_nonneg (by positivity) p.2.2.property.1) p.1.property nz eq)

theorem cut_cont (R : ℝ) : Continuous (cut R) := by unfold cut; fun_prop

theorem endpoint_grid {v : ℝ → ℝ → ℂ} (u : I) (w : IndexedLift v L k)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (cv : Continuous (Function.uncurry v)) (signs : AxisSigns v L)
    (rp : 0 < R) (bound : R ≤ L)
    (atRoot : ∀ p : Face, scalar f g R (u,p) = 0 →
      field f g R (u,p) = along v (cut R) p.1) :
    ∀ᶠ n : ℕ in atTop, Odd n → signedGrid (fun p => field f g R (u,p))
      (fun p => scalar f g R (u,p)) n = -((k:ℝ)*(2*π)) := by
  apply w.grid (cut_cont R) (cut_mem rp bound) (by simp [cut]) (by simp [cut])
  refine ⟨(field_cont R cf cg).comp (continuous_const.prodMk continuous_id),
    (scalar_cont R cf cg).comp (continuous_const.prodMk continuous_id),
    clockwise_cont.comp (cv.comp (cut_cont R)),fun t =>
      clockwise_ne (w.nonzero _ (cut_mem rp bound t)),?_,?_,
    bottom hf hg rp u,top hf hg rp u,atRoot⟩
  · simpa [along,cut] using (signs.vertical R ⟨rp,bound⟩).1.ne
  simpa [along,cut] using (signs.horizontal R ⟨rp,bound⟩).1.ne'

theorem outer_agree (f g : ℝ → ℝ) (R : ℝ) (p : Face)
    (eq : scalar f g R (0,p) = 0) :
    field f g R (0,p) = along (outerVector f g) (cut R) p.1 := by
  simp [scalar,suspended,sub_eq_zero] at eq
  simp [field,along,outerVector,eq]

theorem inner_agree (f g : ℝ → ℝ) (R : ℝ) (p : Face)
    (eq : scalar f g R (1,p) = 0) :
    field f g R (1,p) = along (innerVector f g) (cut R) p.1 := by
  simp [scalar,suspended,sub_eq_zero] at eq
  simp [field,along,innerVector,eq]

end Transfer

open Transfer

/-- Outer and inner normalized indices coincide. Only the size of the
transverse cut and nonvanishing on the outer chart are used along
the interpolation. -/
theorem same_index (wo : IndexedLift (outerVector f g) L k)
    (wi : IndexedLift (innerVector f g) R j)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (rp : 0 < R) (sz : 2*R ≤ L) : k = j := by
  exact equal_grid_index
    (endpoint_grid 0 wo hf hg cf cg (outer_continuous cf cg) (outer_signs hf hg L)
      rp (by linarith only [rp,sz]) (outer_agree f g R))
    (endpoint_grid 1 wi hf hg cf cg (inner_continuous cf cg) (inner_signs hf hg R)
      rp le_rfl (inner_agree f g R))
    (stable hf hg cf cg rp sz wo.nonzero)

/-- An indexed outer lift supplies its inner counterpart on any
positive chart of at most one third the original depth. -/
theorem inner_index_from_outer (wo : IndexedLift (outerVector f g) L k)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (rp : 0 < R) (sz : 3*R ≤ L) :
    Nonempty (IndexedLift (innerVector f g) R k) := by
  obtain ⟨j,⟨wi⟩⟩ := indexed_lift (inner_continuous cf cg)
    (inner_nonvanishing hf hg sz wo.nonzero) rp (inner_signs hf hg R)
  have eq := same_index wo wi hf hg cf cg rp (by linarith only [rp,sz])
  subst j
  exact ⟨wi⟩

/-- A nonzero normalized outer index forces both corner lifts used
by the common-cutoff theorems. -/
theorem both_corners_of_nonzero (wo : IndexedLift (outerVector f g) L k) (kn : k ≠ 0)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (lp : 0 < L) :
    Nonempty (CornerLift (outerVector f g) L) ∧
      Nonempty (CornerLift (innerVector f g) (L/3)) := by
  have pos : 0 < k := (outer_index_one wo hf hg cf cg lp kn).symm ▸ (by decide : (0:ℤ) < 1)
  obtain ⟨wi⟩ := inner_index_from_outer (R := L/3) wo hf hg cf cg (by positivity) (by linarith)
  exact ⟨⟨wo.corner pos⟩,⟨wi.corner pos⟩⟩

theorem CornerLift.restrict {v : ℝ → ℝ → ℂ} (w : CornerLift v L) (le : R ≤ L) :
    Nonempty (CornerLift v R) := by
  have sub : chart R ⊆ chart L := fun _ p =>
    ⟨⟨p.1.1,p.1.2.trans le⟩,⟨p.2.1.1,p.2.1.2.trans le⟩,p.2.2⟩
  exact ⟨⟨w.angle,w.continuous.mono sub,fun p h => w.nonzero p (sub h),
    fun p h => w.lift p (sub h),fun y h => w.horizontal y ⟨h.1,h.2.trans le⟩,
    fun y h => w.vertical y ⟨h.1,h.2.trans le⟩⟩⟩

/-- Even an unnormalized corner lift fixes the sign of the index.
Compare the two angles along the same transverse cut. -/
theorem positive_of_corner {v : ℝ → ℝ → ℂ} (w : CornerLift v L)
    (i : IndexedLift v L k) (lp : 0 < L) : 0 < k := by
  have mem := cut_mem lp le_rfl
  have c := (w.continuous.comp_continuous (cut_cont L) mem).sub
    (i.continuous.comp_continuous (cut_cont L) mem)
  have e := Support.constant_exp isPreconnected_univ c.continuousOn (v := 1)
    (fun t _ => by
      simp only [Function.comp_apply,Pi.sub_apply,Circle.exp_sub,w.lift _ (mem t),i.lift _ (mem t)]
      exact div_self' _)
    (mem_univ (0:I)) (mem_univ (1:I))
  simp [cut] at e
  by_contra! bad
  have n : (k:ℝ) ≤ 0 := by exact_mod_cast bad
  have a : L ∈ Ioc 0 L := ⟨lp,le_rfl⟩
  linarith only [e,w.horizontal L a,w.vertical L a,(i.horizontal L a).2,
    (i.vertical L a).1,pi_pos,mul_nonpos_of_nonpos_of_nonneg n (show 0 ≤ 2*π by positivity)]

/-- Both corner lifts at the same restricted scale from just the
outer corner lift on a chart three times as large. -/
theorem transfer_corners (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (rp : 0 < R) (sz : 3*R ≤ L) :
    Nonempty (CornerLift (outerVector f g) R) ∧
      Nonempty (CornerLift (innerVector f g) R) := by
  have lp : 0 < L := by linarith only [rp,sz]
  obtain ⟨k,⟨wo⟩⟩ := indexed_lift (outer_continuous cf cg) w.nonzero lp (outer_signs hf hg L)
  obtain ⟨wi⟩ := inner_index_from_outer wo hf hg cf cg rp sz
  exact ⟨w.restrict (by linarith only [rp,sz]),⟨wi.corner (positive_of_corner w wo lp)⟩⟩

end SquarePeg.ArcReturn.PairedDepths
end
