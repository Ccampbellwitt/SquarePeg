import SquarePeg.PairedDepthsEarlierStationary
import SquarePeg.RootProjection

/-!
# Continuing earlier stationary placements over a parameter space

The scalar equation is the outer residual on the actual inner equation.
Taking a minimum with a second test forces both the earlier inner marks
and a strict lower bound on the outer marks. The root projection theorem
continues a connected set of such roots without choosing a branch.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
open scoped unitInterval

/-- At inner marks r,x the predicted outer gap is positive. At a shorter
retreat u the outer gap is nonpositive, with u beyond the absolute shift. -/
structure StationaryWindow (f g : ℝ → ℝ) (r x u : ℝ) : Prop where
  left : 0 < r
  right : 0 < x
  shift : |x-r| < u
  short : u < f r + g x
  gap : 0 < earlierResidual f g r x 0
  low : f (r+u) + g (x+u) ≤ u

/-- Strict bounds relative to the reference marks and the shorter retreat. -/
def StationaryBounds (r x u : ℝ) (p : DepthTriple) : Prop :=
  inwardF p ∈ Ioo 0 r ∧ inwardG p ∈ Ioo 0 x ∧ r+u < p.1 ∧ x+u < p.2.1

variable {f g : ℝ → ℝ} {r x u y : ℝ}

theorem StationaryBounds.open_set (r x u : ℝ) :
    IsOpen {p | StationaryBounds r x u p} := by
  simp only [StationaryBounds, setOf_and]
  exact ((isOpen_Ioo.preimage (show Continuous inwardF by unfold inwardF; fun_prop))).inter
    ((isOpen_Ioo.preimage (show Continuous inwardG by unfold inwardG; fun_prop)).inter
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))))

theorem StationaryBounds.bounded {p : DepthTriple} (b : StationaryBounds r x u p)
    {D : ℝ} (h : FixedShiftStationary f g D p.1 p.2.1 p.2.2)
    (hf : InCone f) (hg : InCone g) : cutoff p < 3 * max r x :=
  (h.bounded hf hg).trans_le (mul_le_mul_of_nonneg_left
    (max_le_max b.1.2.le b.2.1.2.le) (by norm_num))

namespace StationaryWindow

def point (f g : ℝ → ℝ) (r x y : ℝ) : DepthTriple :=
  let k := earlierHeight f g r x y
  (r-y+k,x-y+k,k)

def clip (f g : ℝ → ℝ) (r x u y : ℝ) :=
  min (earlierResidual f g r x y) (earlierHeight f g r x y - y - u)

theorem start (w : StationaryWindow f g r x u) : 0 < clip f g r x u 0 := by
  exact lt_min w.gap (by simpa [earlierHeight] using sub_pos.mpr w.short)

theorem stop (w : StationaryWindow f g r x u) (hf : InCone f) (hg : InCone g) :
    clip f g r x u (min r x) < 0 := by
  apply min_lt_of_right_lt
  have d := w.shift
  have l := w.left
  have h := w.right
  unfold earlierHeight
  rcases lt_trichotomy r x with rx|eq|xr
  · rw [min_eq_left rx.le,sub_self,hf.1 _ le_rfl]
    linarith [(hg.2 _ (sub_pos.mpr rx)).2,le_abs_self (x-r)]
  · subst x
    rw [min_self,sub_self,hf.1 _ le_rfl,hg.1 _ le_rfl]
    linarith [abs_nonneg (r-r)]
  rw [min_eq_right xr.le,sub_self,hg.1 _ le_rfl]
  linarith [(hf.2 _ (sub_pos.mpr xr)).2,neg_le_abs (x-r)]

theorem bounds (w : StationaryWindow f g r x u) (hf : InCone f) (hg : InCone g)
    (hy : y ∈ Icc 0 (min r x)) (zero : clip f g r x u y = 0) :
    StationaryBounds r x u (point f g r x y) := by
  have yp := hy.1.lt_of_ne (by rintro rfl; exact w.start.ne' zero)
  have ym := hy.2.lt_of_ne (by rintro rfl; exact (w.stop hf hg).ne zero)
  obtain ⟨yr,yx⟩ := lt_min_iff.mp ym
  obtain ⟨p,q⟩ := le_min_iff.mp (show 0 ≤ clip f g r x u y from zero.ge)
  have z : u < earlierHeight f g r x y - y := by
    by_contra! le
    have e : earlierHeight f g r x y = u+y := by linarith
    unfold earlierResidual at p
    simp only [e, show r-y+(u+y)=r+u by ring, show x-y+(u+y)=x+u by ring] at p
    linarith [w.low]
  simp only [StationaryBounds,inwardF,inwardG,point,add_sub_cancel_right,mem_Ioo]
  exact ⟨⟨sub_pos.mpr yr,by linarith⟩,⟨sub_pos.mpr yx,by linarith⟩,by linarith,by linarith⟩

theorem stationary (hf : InCone f) (hg : InCone g)
    (zero : clip f g r x u y = 0) (l : 0 < inwardF (point f g r x y))
    (h : 0 < inwardG (point f g r x y)) (past : r+u < (point f g r x y).1) :
    let p := point f g r x y
    FixedShiftStationary f g (x-r) p.1 p.2.1 p.2.2 := by
  simp only [point,inwardF,inwardG,add_sub_cancel_right] at l h past
  have z : 0 < earlierHeight f g r x y - y - u := by linarith
  have a : earlierResidual f g r x y = 0 := by
    apply le_antisymm _ (le_min_iff.mp zero.ge).1
    exact (min_le_iff.mp zero.le).resolve_right (not_le.mpr z)
  simp only [point]
  exact ⟨by ring,add_pos (hf.2 _ l).1 (hg.2 _ h).1,
    lt_min (by linarith) (by linarith),sub_eq_zero.mp a,by simp [earlierHeight]⟩

def step (r x : ℝ) (t : I) := t.val * min r x

theorem step_mem (w : StationaryWindow f g r x u) (t : I) :
    step r x t ∈ Icc 0 (min r x) := by
  have a := (lt_min w.left w.right).le
  exact ⟨mul_nonneg t.property.1 a,mul_le_of_le_one_left a t.property.2⟩

variable {K : Type*} [MetricSpace K] {R X U : K → ℝ}

theorem continuous_clip (cf : Continuous f) (cg : Continuous g)
    (cr : Continuous R) (cx : Continuous X) (cu : Continuous U) :
    Continuous (fun p : K × I => clip f g (R p.1) (X p.1) (U p.1) (step (R p.1) (X p.1) p.2)) := by
  unfold clip earlierResidual earlierHeight step
  fun_prop

theorem continuous_point (cf : Continuous f) (cg : Continuous g)
    (cr : Continuous R) (cx : Continuous X) :
    Continuous (fun p : K × I => point f g (R p.1) (X p.1) (step (R p.1) (X p.1) p.2)) := by
  unfold point earlierHeight step
  fun_prop

variable [CompactSpace K] [ConnectedSpace K]

/-- Continue over a compact connected parameter space with bounds referred
to possibly different reference marks. -/
theorem project_bounds (hf : InCone f) (hg : InCone g) (cf : Continuous f)
    (cg : Continuous g) (cr : Continuous R) (cx : Continuous X) (cu : Continuous U)
    (start : ∀ z, 0 < clip f g (R z) (X z) (U z) 0)
    (stop : ∀ z, clip f g (R z) (X z) (U z) (min (R z) (X z)) < 0)
    (B : K → ℝ)
    (inside : ∀ z t, clip f g (R z) (X z) (U z) (step (R z) (X z) t) = 0 →
      StationaryBounds (R z) (B z) (U z)
        (point f g (R z) (X z) (step (R z) (X z) t))) :
    ∃ C : Set (K × DepthTriple), IsCompact C ∧ IsConnected C ∧
      (∀ p ∈ C, StationaryBounds (R p.1) (B p.1) (U p.1) p.2 ∧
        FixedShiftStationary f g (X p.1-R p.1) p.2.1 p.2.2.1 p.2.2.2) ∧
      ∀ z, ∃ p, (z,p) ∈ C := by
  let M (p : K × I) := step (R p.1) (X p.1) p.2
  let J (p : K × I) := clip f g (R p.1) (X p.1) (U p.1) (M p)
  have cj : Continuous J := continuous_clip cf cg cr cx cu
  have lo (z : K) : -J (z,0) ≤ 0 := by
    simpa only [J,M,step,show (0 : I).val = 0 from rfl,zero_mul] using neg_nonpos.mpr (start z).le
  have hi (z : K) : 0 ≤ -J (z,1) := by
    simpa only [J,M,step,show (1 : I).val = 1 from rfl,one_mul] using neg_nonneg.mpr (stop z).le
  obtain ⟨C,co,cn,zr,all⟩ := Exchange.root_projection _ cj.neg lo hi
  let P (p : K × I) := point f g (R p.1) (X p.1) (M p)
  have cp : Continuous P := continuous_point cf cg cr cx
  let Q (p : K × I) := (p.1,P p)
  have cq : Continuous Q := continuous_fst.prodMk cp
  refine ⟨Q '' C,co.image cq,cn.image Q cq.continuousOn,?_,?_⟩
  · rintro _ ⟨⟨z,t⟩,hz,rfl⟩
    have eq : J (z,t) = 0 := neg_eq_zero.mp (zr _ hz)
    have b := inside z t eq
    exact ⟨b,stationary hf hg eq b.1.1 b.2.1.1 b.2.2.1⟩
  intro z
  obtain ⟨t,ht⟩ := all z
  exact ⟨_,(z,t),ht,rfl⟩

/-- A connected family preserving both gap equations and covering the entire
parameter space. It may contain several placements over one parameter. -/
theorem projection (hf : InCone f) (hg : InCone g) (cf : Continuous f)
    (cg : Continuous g) (cr : Continuous R) (cx : Continuous X) (cu : Continuous U)
    (all : ∀ z, StationaryWindow f g (R z) (X z) (U z)) :
    ∃ C : Set (K × DepthTriple), IsCompact C ∧ IsConnected C ∧
      (∀ p ∈ C, StationaryBounds (R p.1) (X p.1) (U p.1) p.2 ∧
        FixedShiftStationary f g (X p.1-R p.1) p.2.1 p.2.2.1 p.2.2.2) ∧
      ∀ z, ∃ p, (z,p) ∈ C :=
  project_bounds hf hg cf cg cr cx cu (fun z => (all z).start)
    (fun z => (all z).stop hf hg) X
    (fun z t => (all z).bounds hf hg ((all z).step_mem t))

end StationaryWindow
end SquarePeg.ArcReturn.PairedDepths
end
