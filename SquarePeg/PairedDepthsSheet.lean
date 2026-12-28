import SquarePeg.PairedDepthsCrossing
import SquarePeg.ForceComponent

/-!
# Two simultaneous tests on a single compact connected set

Write z for the retreat beyond the outer equation, so p = -z.
The shares prescribe the ratios of A to A+B and of -(A+B) to z-(A+B).
The latter ranges from profile steps (0) through the inner equation
(1/2) to the outer equation (1). A collar at z = 0 allows endpoint
tests without any limiting choice of component.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set AlignedIncidence ForceComponent
open scoped unitInterval

def amount (A B z : ℝ) : ℝ := z + max (-(A+B)) 0

def Shares (A B z : ℝ) (θ η : I) : Prop :=
  A + (θ : ℝ) * η * amount A B z = 0 ∧
  B + (1-(θ : ℝ)) * η * amount A B z = 0

variable {A B z : ℝ} {θ η : I}

theorem shares_nonpos (hz : 0 ≤ z) (h : Shares A B z θ η) :
    A ≤ 0 ∧ B ≤ 0 := by
  have d : 0 ≤ amount A B z := add_nonneg hz (le_max_right _ _)
  have a := mul_nonneg (mul_nonneg θ.property.1 η.property.1) d
  have b := mul_nonneg (mul_nonneg (sub_nonneg.mpr θ.property.2) η.property.1) d
  exact ⟨by linarith only [h.1,a],by linarith only [h.2,b]⟩

theorem shares_eq (hz : 0 ≤ z) (h : Shares A B z θ η) :
    A = (θ : ℝ)*(A+B) ∧ B = (1-(θ : ℝ))*(A+B) ∧
      -(A+B) = (η : ℝ)*(z-(A+B)) := by
  obtain ⟨a,b⟩ := shares_nonpos hz h
  have d : amount A B z = z-(A+B) := by
    unfold amount
    rw [max_eq_left (by linarith : 0 ≤ -(A+B)),sub_eq_add_neg]
  have e : -(A+B) = (η : ℝ)*amount A B z := by
    linarith only [h.1,h.2]
  refine ⟨?_,?_,d ▸ e⟩
  · rw [← neg_neg (A+B),e]
    linarith only [h.1]
  · rw [← neg_neg (A+B),e]
    linarith only [h.2]

private def collar (u : I) : ℝ := min (2 * (u : ℝ)) 1

private def squeeze (u : I) : I :=
  ⟨max 0 (2 * (u : ℝ)-1),le_max_left _ _,
    max_le zero_le_one (by linarith [u.property.2])⟩

private theorem collar_zero {k : ℝ} (kn : 0 ≤ k) (ku : k < 1)
    (a : A + (θ : ℝ) * k * amount A B 0 = 0)
    (b : B + (1-(θ : ℝ)) * k * amount A B 0 = 0) :
    A = 0 ∧ B = 0 := by
  have e : A+B + k * amount A B 0 = 0 := by linarith only [a,b]
  have d : 0 ≤ amount A B 0 := add_nonneg le_rfl (le_max_right _ _)
  have n : A+B ≤ 0 := by linarith only [e,mul_nonneg kn d]
  have j : amount A B 0 = 0 := by
    have r : amount A B 0 = -(A+B) := by
      unfold amount
      rw [zero_add,max_eq_left (neg_nonneg.mpr n)]
    rcases d.eq_or_lt with eq|lt
    · exact eq.symm
    linarith only [r,e,mul_lt_of_lt_one_left lt ku]
  rw [j,mul_zero,add_zero] at a b
  exact ⟨a,b⟩

variable {X : Type*} [MetricSpace X] [PreconnectedSpace X]
  {U V Z : X × I → ℝ} {φ : X → ℝ} {a b : X}

/-- Prescribe both shares by continuous functions of the very same
point that realizes them. -/
theorem shares_forced
    (cu : Continuous U) (cv : Continuous V) (cz : Continuous Z)
    (zn : ∀ p, 0 ≤ Z p) (z0 : ∀ x, Z (x,0) = 0)
    (ne : ∀ x, U (x,0) = 0 → V (x,0) = 0 → False)
    (cφ : Continuous φ) (base : ∀ x, Circle.exp (φ x) = bearing (coords (U (x,0)) (V (x,0))))
    (hi : southwest < φ a) (lo : φ b < southwest)
    (first : ∀ t, 0 ≤ U (a,t)) (last : ∀ t, 0 ≤ V (b,t))
    (lid : ∀ x, 0 ≤ U (x,1) + V (x,1)) :
    Forces {p | U p ≤ 0 ∧ V p ≤ 0} (fun p => Shares (U p) (V p) (Z p)) := by
  intro θ η cθ cη
  let q : X × I → X × I := fun p => (p.1,squeeze p.2)
  have cs : Continuous squeeze := by
    apply Continuous.subtype_mk
    exact continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  have cq : Continuous q := continuous_fst.prodMk (cs.comp continuous_snd)
  have cc : Continuous collar :=
    (continuous_const.mul continuous_subtype_val).min continuous_const
  let k := fun p : X × I => collar p.2 * (η (q p) : ℝ)
  let d := fun p => amount (U (q p)) (V (q p)) (Z (q p))
  let w := fun p => coords
    (U (q p) + (θ (q p) : ℝ) * k p * d p)
    (V (q p) + (1-(θ (q p) : ℝ)) * k p * d p)
  have ck : Continuous k := (cc.comp continuous_snd).mul
    (continuous_subtype_val.comp (cη.comp cq))
  have cd : Continuous d := (cz.comp cq).add
    (((cu.comp cq).add (cv.comp cq)).neg.max continuous_const)
  have ct := continuous_subtype_val.comp (cθ.comp cq)
  have cw : Continuous w := coords_cont
    ((cu.comp cq).add ((ct.mul ck).mul cd))
    ((cv.comp cq).add (((continuous_const.sub ct).mul ck).mul cd))
  have kn (p : X × I) : 0 ≤ k p := mul_nonneg
    (le_min (mul_nonneg (by norm_num) p.2.property.1) zero_le_one) (η (q p)).property.1
  have dn (p : X × I) : 0 ≤ d p := add_nonneg (zn _) (le_max_right _ _)
  have s0 : squeeze 0 = 0 := Subtype.ext (by norm_num [squeeze])
  have s1 : squeeze 1 = 1 := Subtype.ext (by norm_num [squeeze])
  have left (p : X × I) : U (q p) ≤ (w p).re := by
    simp only [w,coords_re]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (θ _).property.1 (kn p)) (dn p))
  have right (p : X × I) : V (q p) ≤ (w p).im := by
    simp only [w,coords_im]
    exact le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr (θ _).property.2) (kn p)) (dn p))
  obtain ⟨p,hp⟩ := crossing_zero cw cφ
    (fun x => by simpa [w,q,k,s0,collar] using base x) hi lo
    (fun u => (first _).trans (left (a,u)))
    (fun u => (last _).trans (right (b,u)))
    (fun x => le_trans (by simpa [q,s1] using lid x :
      0 ≤ U (q (x,1)) + V (q (x,1))) (add_le_add (left _) (right _)))
  have e := congrArg Complex.re hp
  have j := congrArg Complex.im hp
  simp only [w,coords_re,coords_im,Complex.zero_re,Complex.zero_im] at e j
  have full : collar p.2 = 1 := by
    by_contra h
    have small : 2 * (p.2 : ℝ) < 1 := lt_of_not_ge (fun le => h (min_eq_right le))
    have sq : squeeze p.2 = 0 :=
      Subtype.ext (max_eq_left (sub_nonpos.mpr small.le))
    have zero : Z (q p) = 0 := by simp only [q,sq,z0]
    have less : k p < 1 := by
      unfold k collar
      rw [min_eq_left small.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_right
        (mul_nonneg (by norm_num) p.2.property.1) (η _).property.2) small
    unfold d at e j
    rw [zero] at e j
    obtain ⟨l,r⟩ := collar_zero (kn p) less e j
    simp only [q,sq] at l r
    exact ne _ l r
  have test : Shares (U (q p)) (V (q p)) (Z (q p)) (θ (q p)) (η (q p)) := by
    unfold k at e j
    rw [full,one_mul] at e j
    exact ⟨e,j⟩
  exact ⟨q p,shares_nonpos (zn _) test,test⟩

theorem shares_closed {Y : Type*} [TopologicalSpace Y] {S : Set Y} (cs : IsClosed S)
    {u v w : Y → ℝ} (cu : Continuous u) (cv : Continuous v) (cw : Continuous w)
    {f g : Y → I} (cf : Continuous f) (cg : Continuous g) :
    IsClosed {p ∈ S | Shares (u p) (v p) (w p) (f p) (g p)} := by
  have d : Continuous (fun p => amount (u p) (v p) (w p)) :=
    cw.add ((cu.add cv).neg.max continuous_const)
  have a := continuous_subtype_val.comp cf
  have b := continuous_subtype_val.comp cg
  exact cs.inter ((isClosed_eq (cu.add ((a.mul b).mul d)) continuous_const).inter
    (isClosed_eq (cv.add (((continuous_const.sub a).mul b).mul d)) continuous_const))

theorem shares_component [CompactSpace X]
    (cu : Continuous U) (cv : Continuous V) (cz : Continuous Z)
    (zn : ∀ p, 0 ≤ Z p) (z0 : ∀ x, Z (x,0) = 0)
    (ne : ∀ x, U (x,0) = 0 → V (x,0) = 0 → False)
    (cφ : Continuous φ) (base : ∀ x, Circle.exp (φ x) = bearing (coords (U (x,0)) (V (x,0))))
    (hi : southwest < φ a) (lo : φ b < southwest)
    (first : ∀ t, 0 ≤ U (a,t)) (last : ∀ t, 0 ≤ V (b,t))
    (lid : ∀ x, 0 ≤ U (x,1) + V (x,1)) :
    ∃ K ⊆ {p | U p ≤ 0 ∧ V p ≤ 0}, IsCompact K ∧ IsConnected K ∧
      Forces K (fun p => Shares (U p) (V p) (Z p)) := by
  have c : IsClosed {p | U p ≤ 0 ∧ V p ≤ 0} :=
    (isClosed_le cu continuous_const).inter (isClosed_le cv continuous_const)
  exact component c.isCompact (fun _ _ f g => shares_closed c cu cv cz f g)
    (shares_forced cu cv cz zn z0 ne cφ base hi lo first last lid)

end SquarePeg.ArcReturn.PairedDepths
end
