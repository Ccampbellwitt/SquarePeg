import SquarePeg.PairedDepthsLift
import SquarePeg.SupportCut

/-!
# A normalized angular index on the punctured corner

A nonvanishing field with the two prescribed open axis quadrants
has a real argument with a single integer offset on the horizontal
axis. This construction does not require a winding theorem.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Real AlignedIncidence
open scoped unitInterval

structure AxisSigns (v : ℝ → ℝ → ℂ) (L : ℝ) : Prop where
  horizontal : ∀ y ∈ Ioc 0 L, 0 < (v y 0).re ∧ (v y 0).im < 0
  vertical : ∀ y ∈ Ioc 0 L, (v 0 y).re < 0 ∧ 0 < (v 0 y).im

structure IndexedLift (v : ℝ → ℝ → ℂ) (L : ℝ) (k : ℤ) where
  angle : ℝ × ℝ → ℝ
  continuous : ContinuousOn angle (chart L)
  nonzero : ∀ p ∈ chart L, v p.1 p.2 ≠ 0
  lift : ∀ p ∈ chart L, Circle.exp (angle p) = bearing (v p.1 p.2)
  horizontal : ∀ y ∈ Ioc 0 L,
    angle (y,0) ∈ Ioo ((k:ℝ)*(2*π)-π/2) ((k:ℝ)*(2*π))
  vertical : ∀ y ∈ Ioc 0 L, angle (0,y) ∈ Ioo (π/2) π

variable {v : ℝ → ℝ → ℂ} {L : ℝ} {k : ℤ}

theorem chart_argument (cv : Continuous (Function.uncurry v))
    (nz : ∀ p ∈ chart L, v p.1 p.2 ≠ 0) (lp : 0 < L) :
    ∃ φ : ℝ × ℝ → ℝ, ContinuousOn φ (chart L) ∧
      (∀ p ∈ chart L, Circle.exp (φ p) = bearing (v p.1 p.2)) ∧
      φ (0,L) = Complex.arg (v 0 L) := by
  classical
  let X := chart L
  let H := fun p : X × I => (p.2.val*p.1.val.1,(1-p.2.val)*L+p.2.val*p.1.val.2)
  have ch : Continuous H := by unfold H; fun_prop
  have ok (p : X × I) : H p ∈ chart L := by
    obtain ⟨⟨a,b⟩,⟨c,d⟩,e⟩ := p.1.property
    have j := p.2.property.1
    have l := sub_nonneg.mpr p.2.property.2
    refine ⟨⟨mul_nonneg j a,(mul_le_of_le_one_left a p.2.property.2).trans b⟩,
      ⟨add_nonneg (mul_nonneg l lp.le) (mul_nonneg j c),?_⟩,?_⟩
    · dsimp only [H]
      linarith only [mul_le_mul_of_nonneg_left d j]
    dsimp only [H]
    rcases j.eq_or_lt with z|q
    · rw [← z]
      simpa using lp
    linarith only [mul_pos q e,mul_nonneg l lp.le]
  obtain ⟨ψ,cψ,ex,st⟩ := extend_argument (cv.comp ch) (fun p => nz _ (ok p))
    (continuous_const (y := Complex.arg (v 0 L))) (by
      intro y
      simp [Function.comp,Function.uncurry,H,bearing])
  let φ := fun p => if hp : p ∈ X then ψ (⟨p,hp⟩,1) else 0
  have atp (p) (hp : p ∈ X) : φ p = ψ (⟨p,hp⟩,1) := dif_pos hp
  refine ⟨φ,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    exact (cψ.comp (continuous_id.prodMk (continuous_const (y := (1:I))))).congr
      (fun y => (atp _ y.property).symm)
  · intro p hp
    rw [atp p hp]
    simpa [Function.comp,Function.uncurry,H] using ex ((⟨p,hp⟩ : X),1)
  let o : X := ⟨(0,L),⟨⟨le_rfl,lp.le⟩,⟨lp.le,le_rfl⟩,by simpa using lp⟩⟩
  have co : Continuous (fun u => ψ (o,u)) := cψ.comp (continuous_const.prodMk continuous_id)
  have eo (u : I) (_ : u ∈ univ) : Circle.exp (ψ (o,u)) = bearing (v 0 L) := by
    have e : (1-u.val)*L + u.val*L = L := by ring
    simpa [Function.comp,Function.uncurry,H,o,e] using ex (o,u)
  rw [atp _ o.property]
  exact (Support.constant_exp isPreconnected_univ co.continuousOn eo
    (mem_univ (1:I)) (mem_univ 0)).trans (st o)

theorem axis_correction {S : ℝ → ℝ} (cs : ContinuousOn S (Ioc 0 L))
    {z : ℝ → ℂ} (cz : Continuous z) (slit : ∀ y ∈ Ioc 0 L, z y ∈ Complex.slitPlane)
    (lift : ∀ y ∈ Ioc 0 L, Circle.exp (S y) = bearing (z y))
    (lp : 0 < L) (y : ℝ) (hy : y ∈ Ioc 0 L) :
    S y - Complex.arg (z y) = S L - Complex.arg (z L) := by
  have ca : ContinuousOn (fun w => Complex.arg (z w)) (Ioc 0 L) :=
    fun w hw => ((Complex.continuousAt_arg (slit w hw)).comp (f := z) (cz.continuousAt)).continuousWithinAt
  exact Support.constant_exp isPreconnected_Ioc (cs.sub ca)
    (v := 1) (fun w hw => by rw [Circle.exp_sub,lift _ hw]; exact div_self' _)
    hy ⟨lp,le_rfl⟩

theorem indexed_lift (cv : Continuous (Function.uncurry v))
    (nz : ∀ p ∈ chart L, v p.1 p.2 ≠ 0) (lp : 0 < L) (axes : AxisSigns v L) :
    ∃ k : ℤ, Nonempty (IndexedLift v L k) := by
  obtain ⟨φ,cφ,eφ,st⟩ := chart_argument cv nz lp
  have a (y) (hy : y ∈ Ioc 0 L) : (y,0) ∈ chart L :=
    ⟨⟨hy.1.le,hy.2⟩,⟨le_rfl,lp.le⟩,by simpa using hy.1⟩
  have b (y) (hy : y ∈ Ioc 0 L) : (0,y) ∈ chart L :=
    ⟨⟨le_rfl,lp.le⟩,⟨hy.1.le,hy.2⟩,by simpa using hy.1⟩
  have h : Circle.exp (φ (L,0) - Complex.arg (v L 0)) = 1 := by
    rw [Circle.exp_sub,eφ _ (a _ ⟨lp,le_rfl⟩)]
    exact div_self' _
  obtain ⟨k,hk⟩ := Circle.exp_eq_one.mp h
  refine ⟨k,⟨φ,cφ,nz,eφ,?_,?_⟩⟩
  · intro y hy
    have c : Continuous (fun y => v y 0) := cv.comp (continuous_id.prodMk continuous_const)
    have ca : ContinuousOn (fun y => φ (y,0)) (Ioc 0 L) :=
      cφ.comp (continuous_id.prodMk continuous_const).continuousOn a
    have d := axis_correction ca c
      (fun z hz => Complex.mem_slitPlane_iff.mpr (Or.inl (axes.horizontal z hz).1))
      (fun z hz => eφ _ (a z hz)) lp y hy
    have hp := axes.horizontal y hy
    have abs := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp.1))
    have neg := Complex.arg_neg_iff.mpr hp.2
    exact ⟨by linarith only [abs.1,d,hk],by linarith only [d,hk,neg]⟩
  intro y hy
  have c : Continuous (fun y => v 0 y) := cv.comp (continuous_const.prodMk continuous_id)
  have cb : ContinuousOn (fun y => φ (0,y)) (Ioc 0 L) :=
    cφ.comp (continuous_const.prodMk continuous_id).continuousOn b
  have d := axis_correction cb c
    (fun z hz => Complex.mem_slitPlane_iff.mpr (Or.inr (axes.vertical z hz).2.ne'))
    (fun z hz => eφ _ (b z hz)) lp y hy
  rw [st,sub_self] at d
  rw [sub_eq_zero.mp d]
  have hp := axes.vertical y hy
  exact ⟨lt_of_not_ge (fun h => (Complex.arg_le_pi_div_two_iff.mp h).elim hp.1.not_le (fun k => hp.2.not_le k.le)),
    Complex.arg_lt_pi_iff.mpr (Or.inr hp.2.ne')⟩

def IndexedLift.corner (w : IndexedLift v L k) (pos : 0 < k) : CornerLift v L where
  angle := w.angle
  continuous := w.continuous
  nonzero := w.nonzero
  lift := w.lift
  horizontal y hy := by
    have big : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    unfold southwest
    linarith only [(w.horizontal y hy).1,mul_le_mul_of_nonneg_right big (show 0 ≤ 2*π by positivity),
      pi_pos]
  vertical y hy := by unfold southwest; linarith only [(w.vertical y hy).2,pi_pos]

end SquarePeg.ArcReturn.PairedDepths
end
