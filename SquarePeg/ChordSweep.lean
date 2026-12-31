import SquarePeg.AcuteSweep

/-! Replace the quarter circle of centers by the opposite side AD.
These estimates apply to every point of the interpolation, with
clearance at the center endpoints. -/
noncomputable section
namespace SquarePeg.ChordSweep

open Set AcutePin AcuteSweep
open Complex (I)

variable {B H A W : ℂ} {t s r : ℝ}

def arc (t : ℝ) : ℂ := (1-I)/(1-I*t)
def line (t : ℝ) : ℂ := 1-I*(1-t)
def move (s t : ℝ) : ℂ := (1-s)*arc t + s*line t
def center (B A : ℂ) (s t : ℝ) := B+move s t*(A-B)

theorem factor_ne (t : ℝ) : (1:ℂ)-I*t ≠ 0 := by
  intro e
  have := congrArg Complex.re e
  simp at this

theorem old_iff : H = center B A 0 t ↔ A = strip B H t := by
  have w : ((1+I)/2*(1-I*t))*arc t = 1 := by
    unfold arc
    rw [mul_assoc, mul_div_cancel₀ _ (factor_ne t)]
    linear_combination -Complex.I_sq/2
  have z (H : ℂ) : strip B H t = B+((1+I)/2*(1-I*t))*(H-B) := by
    unfold strip AcutePin.midpoint
    ring
  have m : center B A 0 t = B+arc t*(A-B) := by simp [center,move]
  rw [m,z]
  constructor
  · rintro rfl
    rw [add_sub_cancel_left,← mul_assoc,w,one_mul,add_sub_cancel]
  rintro rfl
  rw [add_sub_cancel_left,← mul_assoc,mul_comm (arc t),w,one_mul,add_sub_cancel]

theorem ends :
    center B A s 0 = dia B A ∧ center B A s 1 = A := by
  have a0 : arc 0 = 1-I := by simp [arc]
  have a1 : arc 1 = 1 := by simpa [arc] using div_self (factor_ne 1)
  simp only [center,move,a0,a1,line,Complex.ofReal_zero,Complex.ofReal_one,dia]
  constructor <;> ring

theorem real_bound (ht : t ∈ Icc (0:ℝ) 1) : 1 ≤ (arc t).re := by
  have f : (arc t).re = (1+t)/(1+t^2) := by
    simp [arc,Complex.div_re,Complex.normSq_apply]
    ring
  rw [f,le_div_iff₀ (by positivity)]
  nlinarith [ht.1,ht.2]

theorem norm_bound (ht : t ∈ Icc (0:ℝ) 1) : ‖arc t‖ ≤ CenterRays.k ∧
    ‖line t‖ ≤ CenterRays.k := by
  have a : ‖1-I‖^2 = 2 := by norm_num [Complex.sq_norm,Complex.normSq_apply]
  have b : ‖1-I*t‖^2 = 1+t^2 := by simp [Complex.sq_norm,Complex.normSq_apply]; ring
  have c : ‖line t‖^2 = 1+(1-t)^2 := by simp [line,Complex.sq_norm,Complex.normSq_apply]; ring
  constructor
  · rw [arc,norm_div]
    refine (div_le_self (norm_nonneg _) (by nlinarith [norm_nonneg (1-I*t)])).trans ?_
    nlinarith [CenterRays.kk,CenterRays.k_pos]
  nlinarith [CenterRays.kk,CenterRays.k_pos,ht.1,ht.2]

theorem region (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    1 ≤ (move s t).re ∧ ‖move s t‖ ≤ CenterRays.k := by
  have ns := sub_nonneg.mpr hs.2
  constructor
  · have hl : (line t).re = 1 := by simp [line]
    simp [move,hl]
    nlinarith [real_bound ht]
  have e : ‖(1:ℂ)-s‖ = 1-s := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg ns]
  obtain ⟨a,b⟩ := norm_bound ht
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
  linarith [mul_le_mul_of_nonneg_left a ns,mul_le_mul_of_nonneg_left b hs.1]

theorem bounds (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (h : H = center B A s t) :
    ‖A-B‖ ≤ ‖H-B‖ ∧ ‖H-B‖ ≤ CenterRays.k*‖A-B‖ ∧
    (A ≠ B → ‖H-A‖ < ‖H-B‖) := by
  have ⟨e,f⟩ := region hs ht
  have m : ‖H-B‖ = ‖move s t‖ * ‖A-B‖ := by
    rw [h,center,add_sub_cancel_left,norm_mul]
  rw [m]
  refine ⟨le_mul_of_one_le_left (norm_nonneg _) (e.trans (Complex.re_le_norm _)),
    mul_le_mul_of_nonneg_right f (norm_nonneg _),fun ne => ?_⟩
  have dist : H-A = (move s t-1)*(A-B) := by rw [h,center]; ring
  rw [dist,norm_mul]
  apply mul_lt_mul_of_pos_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  have q : ‖move s t-1‖^2 < ‖move s t‖^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply]
    linarith
  nlinarith [norm_nonneg (move s t)]

theorem pin_clear (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (pin : ‖W-B‖ ≤ ‖W-A‖) (off : W ≠ B) : W ≠ center B A s t := by
  intro h
  obtain ⟨_,e,f⟩ := bounds hs ht h
  by_cases ne : A = B
  · rw [ne,sub_self,norm_zero,mul_zero] at e
    exact not_le.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr off)) e
  exact not_lt.mpr pin (f ne)

theorem chord (ht : t ∈ Icc (0:ℝ) 1) (h : H = center B A 1 t) :
    ‖A-H‖ = (1-t)*‖A-B‖ ∧ ‖dia B A-H‖ = t*‖A-B‖ ∧
    ‖A-H‖ + ‖dia B A-H‖ = ‖A-B‖ := by
  have m : H = B+(1-I*(1-t))*(A-B) := by simpa [center,move,line] using h
  have e : A-H = I*(1-t)*(A-B) := by rw [m]; ring
  have f : dia B A-H = -(I*t)*(A-B) := by rw [m,dia]; ring
  rw [e,f,norm_mul,norm_mul,norm_mul, norm_neg,norm_mul,Complex.norm_I,one_mul,one_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  exact ⟨rfl,rfl,by ring⟩

/-- The estimate also holds for nonzero exterior offsets at either
end, before restricting to a record. -/
theorem offset (ρ : ℂ → ℝ) (lip : ∀ x y, ρ x - ρ y ≤ ‖y-x‖)
    (ht : t ∈ Icc (0:ℝ) 1) (h : H = center B A 1 t) :
    2*ρ H - ρ A - ρ (dia B A) ≤ ‖A-B‖ := by
  linarith [(chord ht h).2.2,lip H A,lip H (dia B A)]

theorem strict_record (ρ : ℂ → ℝ) (lip : ∀ x y, ρ x - ρ y ≤ ‖y-x‖)
    (ht : t ∈ Icc (0:ℝ) 1) (h : H = center B A 1 t)
    (ha : ρ A ≤ 0) (hd : ρ (dia B A) ≤ 0) (str : r < ρ H) :
    2*r < ‖A-B‖ ∧ r < (1-t)*‖A-B‖ ∧ r < t*‖A-B‖ := by
  obtain ⟨m,n,_⟩ := chord ht h
  refine ⟨by linarith [offset ρ lip ht h],by linarith [lip H A],?_⟩
  linarith [lip H (dia B A)]

end SquarePeg.ChordSweep
end
