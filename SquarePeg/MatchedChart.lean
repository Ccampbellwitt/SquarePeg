import SquarePeg.LegOrder
import SquarePeg.AngularFactor

/-! Exact signed chart algebra at a guarded gap. The change from the
ordered-leg residual to the matched-ends ratio uses a continuous
nowhere-zero complex factor on the entire guarded box, not merely
at the roots. Both cyclic-order parameter changes preserve planar
orientation. The global odd cylinder winding is a separate input. -/

noncomputable section
namespace SquarePeg.MatchedChart
open Set Real AngularIndex DiagonalMeans
open scoped unitInterval

def ratio (X Y Z : ℂ) : ℂ := (Y-Z)/(X-Z)
def target : ℂ := (1+Complex.I)/2
def normalFactor (R : ℂ) : ℂ := (-1-Complex.I)/(1-R)

theorem ratio_ne_one {X Y Z : ℂ} (xz : X≠Z) (xy : X≠Y) : ratio X Y Z≠1 := by
  intro e
  change (Y-Z)/(X-Z)=1 at e
  have a := (div_eq_iff (sub_ne_zero.mpr xz)).mp e
  apply xy
  linear_combination -a

theorem normalFactor_ne_zero {X Y Z : ℂ} (xz : X≠Z) (xy : X≠Y) :
    normalFactor (ratio X Y Z) ≠ 0 := by
  have a : (-1-Complex.I:ℂ)≠0 := by
    intro e
    have r := congrArg Complex.re e
    norm_num at r
  exact div_ne_zero a (sub_ne_zero.mpr (Ne.symm (ratio_ne_one xz xy)))

/-- This is the original side-probe residual in LegOrder, with its
exact complex multiplier in the matched-ends chart. -/
theorem probe_factor {X Y Z : ℂ} (xz : X≠Z) (xy : X≠Y) :
    LegOrder.probe X Y Z = normalFactor (ratio X Y Z) * (ratio X Y Z-target) := by
  let R := ratio X Y Z
  have rmul : R*(X-Z)=Y-Z := div_mul_cancel₀ _ (sub_ne_zero.mpr xz)
  have den : (1-R)*(X-Z)=X-Y := by linear_combination -rmul
  have nd : 1-R≠0 := sub_ne_zero.mpr (Ne.symm (ratio_ne_one xz xy))
  have pred : Z-LegOrder.third X Y = ((-1-Complex.I)*(R-target))*(X-Z) := by
    unfold LegOrder.third target
    linear_combination (1+Complex.I)*rmul - (X-Z)/2*Complex.I_mul_I
  change (Z-LegOrder.third X Y)/(X-Y) =
    ((-1-Complex.I)/(1-R))*(R-target)
  rw [pred,←den]
  field_simp [nd,sub_ne_zero.mpr xz] <;> ring

theorem factor_at_target : normalFactor target = -2*Complex.I := by
  unfold normalFactor target
  have d : (1-(1+Complex.I)/2:ℂ)≠0 := by
    intro e
    have r := congrArg Complex.re e
    norm_num at r
  rw [div_eq_iff d]
  linear_combination -Complex.I_mul_I

/-- Positive or negative traversal of the same period-one curve. -/
def orderedCurve (γ : ℝ → ℂ) (positive : Bool) (t : ℝ) : ℂ :=
  if positive then γ t else γ (-t)

theorem orderedCurve_inj {γ : ℝ → ℂ}
    (hi : ∀ u v : ℝ, u<v → v<u+1 → γ u≠γ v)
    (positive : Bool) (u v : ℝ) (hu : u<v) (hv : v<u+1) :
    orderedCurve γ positive u ≠ orderedCurve γ positive v := by
  cases positive
  · change γ (-u)≠γ (-v)
    exact Ne.symm (hi (-v) (-u) (by linarith) (by linarith))
  · exact hi u v hu hv

/-- The three chart marks are all distinct throughout the guarded
parameter domain, not just on the selected solution space. -/
theorem chart_distinct {γ : ℝ → ℂ}
    (hi : ∀ u v : ℝ, u<v → v<u+1 → γ u≠γ v)
    (positive : Bool) (t r a : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (ha : a ∈ Ioo (0:ℝ) r) :
    let X := orderedCurve γ positive (t+r-a)
    let Y := orderedCurve γ positive (t-a)
    let Z := orderedCurve γ positive t
    X≠Z ∧ X≠Y ∧ Y≠Z := by
  refine ⟨?_,?_,?_⟩
  · exact Ne.symm (orderedCurve_inj hi positive t (t+r-a) (by linarith [ha.2])
      (by linarith [hr.2,ha.1]))
  · exact Ne.symm (orderedCurve_inj hi positive (t-a) (t+r-a) (by linarith [hr.1])
      (by linarith [hr.2]))
  · exact orderedCurve_inj hi positive (t-a) t (by linarith [ha.1])
      (by linarith [ha.2,hr.2])

/-- (t,a) to the two variable coordinates (s,u) at fixed r.
The order-dependent h is 1-r or r, respectively. -/
def shear (positive : Bool) (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if positive then (p.1+r-p.2,1-r+p.2) else (-(p.1+r-p.2),r-p.2)

def shearInv (positive : Bool) (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if positive then (p.1+p.2-1,p.2-1+r) else (-p.1-p.2,r-p.2)

def legGap (positive : Bool) (r : ℝ) : ℝ := if positive then 1-r else r

theorem shear_left_inv (positive : Bool) (r : ℝ) (p : ℝ × ℝ) :
    shearInv positive r (shear positive r p)=p := by
  cases positive <;> apply Prod.ext <;> simp [shearInv,shear] <;> ring

theorem shear_right_inv (positive : Bool) (r : ℝ) (p : ℝ × ℝ) :
    shear positive r (shearInv positive r p)=p := by
  cases positive <;> apply Prod.ext <;> simp [shearInv,shear] <;> ring

def triangleDet (p q v : ℝ × ℝ) : ℝ :=
  (q.1-p.1)*(v.2-p.2)-(q.2-p.2)*(v.1-p.1)

/-- The negative traversal reverses both coordinates. Neither order
introduces a negative planar orientation, with increasing (t,a)
and increasing (s,u) in the respective charts. -/
theorem shear_orientation (positive : Bool) (r : ℝ) (p q v : ℝ × ℝ) :
    triangleDet (shear positive r p) (shear positive r q) (shear positive r v) =
      triangleDet p q v := by
  cases positive <;> simp [triangleDet,shear] <;> ring

theorem shear_order (positive : Bool) {t r a : ℝ} (hr : r ∈ Ioo (0:ℝ) 1)
    (ha : a ∈ Ioo (0:ℝ) r) :
    if positive then legGap positive r < (shear positive r (t,a)).2 ∧
      (shear positive r (t,a)).2<1
    else 0<(shear positive r (t,a)).2 ∧
      (shear positive r (t,a)).2<legGap positive r := by
  cases positive
  · change 0<r-a ∧ r-a<r
    constructor <;> linarith [ha.1,ha.2]
  · change 1-r<1-r+a ∧ 1-r+a<1
    constructor <;> linarith [ha.1,ha.2]

/-- The ordered-leg parameters give exactly the same three boundary
marks, with period-one correction in the positive order. -/
theorem chart_marks {γ : ℝ → ℂ} (hp : Function.Periodic γ 1)
    (positive : Bool) (t r a : ℝ) :
    let p := shear positive r (t,a)
    γ p.1 = orderedCurve γ positive (t+r-a) ∧
    γ (p.1+legGap positive r) = orderedCurve γ positive (t-a) ∧
    γ (p.1+p.2) = orderedCurve γ positive t := by
  cases positive
  · change γ (-(t+r-a)) = γ (-(t+r-a)) ∧
      γ (-(t+r-a)+r)=γ (-(t-a)) ∧ γ (-(t+r-a)+(r-a))=γ (-t)
    refine ⟨rfl,?_,?_⟩
    · congr 1
      ring
    · congr 1
      ring
  · change γ (t+r-a) = γ (t+r-a) ∧
      γ (t+r-a+(1-r))=γ (t-a) ∧ γ (t+r-a+(1-r+a))=γ t
    refine ⟨rfl,?_,?_⟩
    · rw [show t+r-a+(1-r)=t-a+1 by ring,hp]
    · rw [show t+r-a+(1-r+a)=t+1 by ring,hp]

/-- Equality of planar residual functions transports the actual
selection along the equality, including its intrinsic index. -/
theorem index_of_eq {F G : Box → ℂ} (e : F=G)
    (cf : Continuous F) (cg : Continuous G) (S : Selection F) :
    ∃ T : Selection G, (∀ x, T.selected x ↔ S.selected x) ∧
      AngularIndex.index cf S = AngularIndex.index cg T := by
  subst G
  exact ⟨S,fun _ => Iff.rfl,rfl⟩

/-- Actual index comparison for the two residuals in the SAME guarded
parameter box. X,Y,Z are arbitrary continuously varying distinct marks
in the two required pairs, e.g. the period-one chart above at fixed r.
The separate shear theorem checks the orientation of its reparametrization. -/
theorem matched_probe_index {X Y Z : Box → ℂ}
    (cx : Continuous X) (cy : Continuous Y) (cz : Continuous Z)
    (xz : ∀ p, X p≠Z p) (xy : ∀ p, X p≠Y p)
    (S : Selection (fun p => ratio (X p) (Y p) (Z p)-target)) :
    ∃ (cf : Continuous (fun p => ratio (X p) (Y p) (Z p)-target))
      (cp : Continuous (fun p => LegOrder.probe (X p) (Y p) (Z p)))
      (T : Selection (fun p => LegOrder.probe (X p) (Y p) (Z p))),
      (∀ p, T.selected p ↔ S.selected p) ∧ AngularIndex.index cf S = AngularIndex.index cp T := by
  let R (p : Box) := ratio (X p) (Y p) (Z p)
  let F (p : Box) := R p-target
  let K (p : Box) := normalFactor (R p)
  let P (p : Box) := LegOrder.probe (X p) (Y p) (Z p)
  have cR : Continuous R := (cy.sub cz).div (cx.sub cz) (fun p => sub_ne_zero.mpr (xz p))
  have cf : Continuous F := cR.sub continuous_const
  have ck : Continuous K := continuous_const.div (continuous_const.sub cR)
    (fun p => sub_ne_zero.mpr (Ne.symm (ratio_ne_one (xz p) (xy p))))
  have nz (p : Box) : K p≠0 := normalFactor_ne_zero (xz p) (xy p)
  have ep : factorMap F K=P := funext fun p => (probe_factor (xz p) (xy p)).symm
  have cFK : Continuous (factorMap F K) := ck.mul cf
  have cp : Continuous P := ep ▸ cFK
  obtain ⟨U,same,value⟩ := index_nonzero_factor cf ck nz S
  obtain ⟨T,st,ix⟩ := index_of_eq ep cFK cp U
  exact ⟨cf,cp,T,fun p => (st p).trans (same p),value.trans ix⟩

end SquarePeg.MatchedChart
end
