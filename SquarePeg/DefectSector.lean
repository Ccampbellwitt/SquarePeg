import SquarePeg.InvariantFour

/-! At a consecutive collision the displacement lies within 45 degrees
of the chord from the first to the last mark. -/

noncomputable section
namespace SquarePeg.DefectSector
open Set InvariantFour
open scoped unitInterval

def forward (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im
def across (z w : ℂ) : ℝ := z.im * w.re - z.re * w.im
def InSector (c : ℝ) (z w : ℂ) := forward z w ≤ c * |across z w|

theorem collision_bound {w v : ℂ} (nw : w ≠ 0)
    (eq : ‖w‖ ^ 2 = ‖v‖ ^ 2) (hd : forward w v ≤ 0) :
    0 < forward (w-v) w ∧ |across (w-v) w| ≤ forward (w-v) w := by
  have pos := sq_pos_of_pos (norm_pos_iff.mpr nw)
  rw [Complex.sq_norm,Complex.normSq_apply] at pos
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply] at eq
  simp only [forward,across,Complex.sub_re,Complex.sub_im] at hd ⊢
  refine ⟨by linarith only [pos,hd],abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [hd,eq,sq_nonneg (w.re - v.im),sq_nonneg (w.im + v.re)]
  linarith only [hd,eq,sq_nonneg (w.re + v.im),sq_nonneg (w.im - v.re)]

theorem excludes {c : ℝ} {z w : ℂ} (hc : c < 1) (e : InSector c z w)
    (h : 0 < forward z w ∧ |across z w| ≤ forward z w) : False := by
  unfold InSector at e
  rcases (abs_nonneg (across z w)).eq_or_lt with zero|pos
  · rw [← zero,mul_zero] at e
    exact h.1.not_le e
  exact (not_lt_of_ge (h.2.trans e)) (mul_lt_of_lt_one_left pos hc)

def request (c : ℝ) (t : I) : ℂ :=
  ⟨(1+c)*|2*t.val-1|-1,2*t.val-1⟩

theorem request_cont (c : ℝ) : Continuous (request c) := by
  have h : Continuous (fun t => ((request c t).re : ℂ) + ((request c t).im : ℂ) * Complex.I) := by
    simp only [request]
    fun_prop
  simpa only [Complex.re_add_im] using h

theorem request_ne (c : ℝ) (t : I) : request c t ≠ 0 := by
  intro h
  have e : 2*t.val-1 = 0 := congrArg Complex.im h
  have f : (1+c)*|2*t.val-1|-1 = 0 := congrArg Complex.re h
  simp [e] at f

theorem request_bound (c : ℝ) (t : I) :
    (request c t).re ≤ c * |(request c t).im| := by
  have a : |2*t.val-1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1],by linarith [t.2.2]⟩
  simp only [request]
  linarith only [a]

theorem projected {z w v : ℂ} {m : ℝ} (h : z = (m:ℂ) * (v * w)) :
    forward z w = m * ‖w‖^2 * v.re ∧ across z w = m * ‖w‖^2 * v.im := by
  simp only [h,forward,across,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.sq_norm,Complex.normSq_apply]
  constructor <;> ring

theorem forced_ray {z w v : ℂ} {t : I} (nw : w ≠ 0) (nv : v ≠ 0)
    (h : z = (t.val:ℂ)*(z+v*w)) :
    ∃ m : ℝ, 0 ≤ m ∧ z = (m:ℂ)*(v*w) := by
  have nt : t.val < 1 := t.2.2.lt_of_ne (by
    intro e
    have k := mul_ne_zero nv nw
    simp [e,k] at h)
  refine ⟨t.val/(1-t.val),div_nonneg t.2.1 (sub_nonneg.mpr nt.le),?_⟩
  have d : (1:ℂ) - t.val ≠ 0 := by
    exact_mod_cast (sub_pos.mpr nt).ne'
  rw [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,div_mul_eq_mul_div]
  exact (eq_div_iff d).mpr (by linear_combination h)

theorem sector_of_ray {z w : ℂ} {c m : ℝ} {t : I} (mp : 0 ≤ m)
    (h : z = (m:ℂ) * (request c t * w)) : InSector c z w := by
  unfold InSector
  rw [(projected h).1,(projected h).2,abs_mul,abs_of_nonneg (mul_nonneg mp (sq_nonneg _))]
  have e := mul_le_mul_of_nonneg_left (request_bound c t) (mul_nonneg mp (sq_nonneg ‖w‖))
  linarith only [e]

end SquarePeg.DefectSector
end
