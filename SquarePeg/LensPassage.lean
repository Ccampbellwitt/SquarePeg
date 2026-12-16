import SquarePeg.SlitMarks

/-!
# Ordered passage through the intersection of the two unit disks

In normalized coordinates Q=0, C=1, B=i. The scan makes one turn
on a forward crossing of the closed lens, with its two sides glued.
The input is a real lift in turns, on the chosen contact class.
-/

noncomputable section
namespace SquarePeg.LensPassage
open Set

/-- First reach one and take the last zero before that time. -/
private theorem rise {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (ha : f a = 0) (hb : 1 ≤ f b) :
    ∃ l r : ℝ, a ≤ l ∧ l < r ∧ r ≤ b ∧ f l = 0 ∧ f r = 1 ∧
      ∀ t ∈ Ioo l r, f t ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc hab hf.continuousOn
    (show (1:ℝ) ∈ Icc (f a) (f b) from ⟨ha.trans_le zero_le_one,hb⟩)
  obtain ⟨r,⟨⟨har,hrb⟩,hr⟩,first⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hf (continuous_const (y := 1)))).exists_isLeast
      (s := Icc a b ∩ {t | f t = 1}) ⟨v,hv,ev⟩
  obtain ⟨l,⟨⟨hal,hlr⟩,hl⟩,last⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hf (continuous_const (y := 0)))).exists_isGreatest
      (s := Icc a r ∩ {t | f t = 0}) ⟨a,⟨le_rfl,har⟩,ha⟩
  change f r = 1 at hr
  change f l = 0 at hl
  refine ⟨l,r,hal,hlr.lt_of_ne (by rintro rfl; linarith),hrb,hl,hr,?_⟩
  rintro t ⟨lt,tr⟩
  constructor
  · by_contra! he
    obtain ⟨w,hw,ew⟩ := intermediate_value_Icc tr.le hf.continuousOn
      (show (0:ℝ) ∈ Icc (f t) (f r) from ⟨he,zero_le_one.trans hr.ge⟩)
    exact not_lt_of_ge (last (show w ∈ Icc a r ∩ {z | f z = 0} from
      ⟨⟨hal.trans (lt.le.trans hw.1),hw.2⟩,ew⟩)) (lt.trans_le hw.1)
  · by_contra! he
    obtain ⟨w,hw,ew⟩ := intermediate_value_Icc lt.le hf.continuousOn
      (show (1:ℝ) ∈ Icc (f l) (f t) from ⟨hl.trans_le zero_le_one,he⟩)
    exact not_lt_of_ge (first (show w ∈ Icc a b ∩ {z | f z = 1} from
      ⟨⟨hal.trans hw.1,hw.2.trans (tr.le.trans hrb)⟩,ew⟩)) (hw.2.trans_lt tr)

def u (z : ℂ) : ℝ := 1 - ‖z - 1‖ ^ 2
def v (z : ℂ) : ℝ := 1 - ‖z - Complex.I‖ ^ 2

theorem difference (z : ℂ) : v z - u z = 2 * (z.im - z.re) := by
  simp [u,v,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem common (z : ℂ) (h : u z = v z) :
    z = z.re * (1 + Complex.I) ∧ u z = 2*z.re*(1-z.re) := by
  have him : z.im = z.re := by linarith [difference z]
  constructor
  · apply Complex.ext <;> simp [him]
  · simp [u,Complex.sq_norm,Complex.normSq_apply,him]
    ring

theorem denom {z : ℂ} (hu : 0 ≤ u z) (hv : 0 ≤ v z)
    (hq : z ≠ 0) (ha : z ≠ 1 + Complex.I) : 0 < u z + v z := by
  by_contra! h
  obtain ⟨e,t⟩ := common z (by linarith)
  have zero : 2*z.re*(1-z.re) = 0 := by linarith
  rcases mul_eq_zero.mp zero with eq | eq
  · exact hq (by simpa [show z.re = 0 by linarith] using e)
  · exact ha (by simpa [show z.re = 1 by linarith] using e)

/-- At each nonintegral reading the point must belong to the
selected lens and agree with the fractional coordinate modulo one. -/
def Scan (z : ℝ → ℂ) (E : Set ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, (∃ n : ℤ, f t = n) ∨
    (t ∈ E ∧ 0 ≤ u (z t) ∧ 0 ≤ v (z t) ∧
      ∃ n : ℤ, f t = n + v (z t) / (u (z t) + v (z t)))

private theorem fraction {n : ℤ} {f a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (pos : 0 < a+b) (hf : f ∈ Ioo (0:ℝ) 1) (eq : f = n + b/(a+b)) :
    f * (a+b) = b ∧ 0 < a ∧ 0 < b := by
  have bound : b / (a+b) ≤ 1 := (div_le_one pos).mpr (by linarith)
  have neg : (-1:ℤ) < n := by
    exact_mod_cast (show (-1:ℝ) < (n:ℝ) by linarith [hf.1])
  have lt : n < (1:ℤ) := by
    exact_mod_cast (show (n:ℝ) < 1 by linarith [hf.2,div_nonneg hb pos.le])
  rw [show n = 0 by omega,Int.cast_zero,zero_add] at eq
  have e := (eq_div_iff pos.ne').mp eq
  exact ⟨e,by nlinarith [mul_lt_of_lt_one_left pos hf.2],by
    linarith [mul_pos hf.1 pos]⟩

/-- A positive full turn forces, in order, the B-circle, the open
diagonal and the C-circle. The *same interval* lies in the selected
closed set and has its open part strictly in both disks. -/
theorem crosscut (z : ℝ → ℂ) (hz : Continuous z) {E : Set ℝ} (he : IsClosed E)
    (f : ℝ → ℝ) (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (ha : f a = 0) (hb : 1 ≤ f b) (read : Scan z E f a b)
    (hQ : ∀ t ∈ Icc a b, z t ≠ 0) (hA : ∀ t ∈ Icc a b, z t ≠ 1 + Complex.I) :
    ∃ l w r : ℝ, a ≤ l ∧ l < w ∧ w < r ∧ r ≤ b ∧ Icc l r ⊆ E ∧
      ‖z l - Complex.I‖ = 1 ∧ ‖z l - 1‖ < 1 ∧
      ‖z r - 1‖ = 1 ∧ ‖z r - Complex.I‖ < 1 ∧
      (∀ t ∈ Ioo l r, ‖z t - 1‖ < 1 ∧ ‖z t - Complex.I‖ < 1) ∧
      ∃ d : ℝ, 0 < d ∧ d < 1 ∧ z w = d * (1 + Complex.I) := by
  obtain ⟨l,r,al,lr,rb,fl,fr,inside⟩ := rise hf hab ha hb
  have sub := Icc_subset_Icc al rb
  have hit (t) (ht : t ∈ Ioo l r) : t ∈ E ∧ f t * (u (z t) + v (z t)) = v (z t) ∧
      0 < u (z t) ∧ 0 < v (z t) := by
    have hh := sub (Ioo_subset_Icc_self ht)
    have h := inside t ht
    rcases read t hh with ⟨n,en⟩ | ⟨mt,hu,hv,n,en⟩
    · rw [en] at h
      have hn : (0:ℤ) < n := by exact_mod_cast h.1
      have hn' : n < (1:ℤ) := by exact_mod_cast h.2
      omega
    exact ⟨mt,fraction hu hv (denom hu hv (hQ _ hh) (hA _ hh)) h en⟩
  have cu : Continuous (fun t => u (z t)) :=
    continuous_const.sub ((hz.sub continuous_const).norm.pow 2)
  have cv : Continuous (fun t => v (z t)) :=
    continuous_const.sub ((hz.sub continuous_const).norm.pow 2)
  have endhit : Icc l r ⊆ E ∩ {t | f t * (u (z t) + v (z t)) = v (z t)} ∩
      {t | 0 ≤ u (z t)} ∩ {t | 0 ≤ v (z t)} := by
    rw [← closure_Ioo lr.ne]
    refine closure_minimal ?_ (((he.inter (isClosed_eq (hf.mul (cu.add cv)) cv)).inter
      (isClosed_le continuous_const cu)).inter (isClosed_le continuous_const cv))
    intro t ht
    obtain ⟨e,h,x,y⟩ := hit t ht
    exact ⟨⟨⟨e,h⟩,x.le⟩,y.le⟩
  obtain ⟨⟨⟨_,el⟩,ul⟩,vl⟩ := endhit (left_mem_Icc.mpr lr.le)
  obtain ⟨⟨⟨_,er⟩,ur⟩,vr⟩ := endhit (right_mem_Icc.mpr lr.le)
  change f l * (u (z l) + v (z l)) = v (z l) at el
  change f r * (u (z r) + v (z r)) = v (z r) at er
  rw [fl,zero_mul] at el
  rw [fr,one_mul] at er
  have dl := denom ul vl (hQ _ (sub (left_mem_Icc.mpr lr.le))) (hA _ (sub (left_mem_Icc.mpr lr.le)))
  have dr := denom ur vr (hQ _ (sub (right_mem_Icc.mpr lr.le))) (hA _ (sub (right_mem_Icc.mpr lr.le)))
  obtain ⟨w,hw,fw⟩ := intermediate_value_Icc lr.le hf.continuousOn
    (show (1/2:ℝ) ∈ Icc (f l) (f r) by rw [fl,fr]; constructor <;> norm_num)
  have iw : w ∈ Ioo l r :=
    ⟨hw.1.lt_of_ne (by rintro rfl; linarith),hw.2.lt_of_ne (by rintro rfl; linarith)⟩
  refine ⟨l,w,r,al,iw.1,iw.2,rb,fun _ h => (endhit h).1.1.1,?_,?_,?_,?_,?_,?_⟩
  · unfold v at el
    nlinarith [norm_nonneg (z l - Complex.I)]
  · unfold u v at dl; unfold v at el
    nlinarith
  · unfold u at er
    nlinarith [norm_nonneg (z r - 1)]
  · unfold u v at dr er
    nlinarith
  · intro t ht
    obtain ⟨_,_,x,y⟩ := hit t ht
    unfold u at x; unfold v at y
    constructor <;> nlinarith
  · obtain ⟨_,ev,x,_⟩ := hit w iw
    rw [fw] at ev
    obtain ⟨c,eq⟩ := common (z w) (by linarith)
    exact ⟨(z w).re,by nlinarith,by nlinarith,c⟩

end SquarePeg.LensPassage
