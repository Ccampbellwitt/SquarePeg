import SquarePeg.PairedDepthsAverages
/-! A lower supporting affine function at a small positive depth. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
variable {g : ℝ → ℝ}

theorem support_with_slack {δ : ℝ} (eps : 0 < δ) (hg : InCone g) (cg : Continuous g)
    {S : ℝ} (sp : 0 < S) :
    ∃ T ∈ Ioc 0 S, ∃ m : ℝ, 0 ≤ m ∧ m ≤ g T / T + δ ∧
      ∀ z ∈ Icc 0 T, g T - m*(T-z) ≤ g z := by
  let B := (fun z => g z / z) '' Ioc (0:ℝ) S
  have bn : B.Nonempty := ⟨_,S,⟨sp,le_rfl⟩,rfl⟩
  have low : ∀ w ∈ B, 0 ≤ w := by
    rintro _ ⟨z,hz,rfl⟩
    exact div_nonneg (nonnegative_height hg z) hz.1.le
  have bd : BddBelow B := ⟨0,low⟩
  let m := sInf B + δ
  have mp : 0 ≤ m := by unfold m; linarith [le_csInf bn low]
  obtain ⟨w,⟨z,hz,rfl⟩,zm⟩ := exists_lt_of_csInf_lt bn
    (show sInf B < m by unfold m; linarith)
  change g z / z < m at zm
  have neg := (div_lt_iff₀ hz.1).mp zm
  have ct : Continuous (fun t => g t - m*t) := by fun_prop
  obtain ⟨T,ht,best⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr sp.le) ct.continuousOn
  have tp : 0 < T := by
    have l : g T - m*T ≤ g z - m*z := best ⟨hz.1.le,hz.2⟩
    by_contra! n
    have ez : T = 0 := le_antisymm n ht.1
    rw [ez,hg.1 _ le_rfl] at l
    linarith
  refine ⟨T,⟨tp,ht.2⟩,m,mp,?_,?_⟩
  · have e : sInf B ≤ g T/T := csInf_le bd ⟨T,⟨tp,ht.2⟩,rfl⟩
    unfold m
    linarith
  intro u hu
  have l : g T - m*T ≤ g u - m*u := best ⟨hu.1,hu.2.trans ht.2⟩
  linarith

theorem positive_cut (hg : InCone g) (cg : Continuous g)
    {S : ℝ} (sp : 0 < S) :
    ∃ T ∈ Ioc 0 S, ∃ m : ℝ, 0 ≤ m ∧ m ≤ g T / T + 1/50 ∧
      ∀ z ∈ Icc 0 T, g T - m*(T-z) ≤ g z :=
  support_with_slack (by norm_num : (0 : ℝ) < 1/50) hg cg sp

theorem supporting_slope_bound {T h v b m : ℝ} (hp : 0 < h) (tp : 0 < T)
    (bp : 0 ≤ b) (bh : b ≤ h) (vp : 0 ≤ v) (depth : 2*h-b ≤ T)
    (upper : m ≤ v/T + 1/50) :
    m*h^2 / 2 ≤ v*(h+b)/4 + h^2/100 := by
  have l : 2*h^2 ≤ T*(h+b) := by
    linarith [mul_le_mul_of_nonneg_right depth (show 0 ≤ h+b by linarith),
      mul_nonneg bp (sub_nonneg.mpr bh)]
  have u := (le_div_iff₀ tp).mp (show m-1/50 ≤ v/T by linarith)
  apply le_of_mul_le_mul_right _ tp
  linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg h),
    mul_le_mul_of_nonneg_left l vp]

theorem square_floor {h : ℝ} (hp : 0 < h) (z d : ℝ) :
    (24:ℝ)/55*h^2 ≤ 5*z^2 + 2*z*h - 4*(max z 0)^2 + 11*d^2 - 4*d*h + h^2 := by
  rcases le_total z 0 with e|e
  · rw [max_eq_right e]
    linarith [sq_nonneg (5*z+h),sq_nonneg (11*d-2*h)]
  rw [max_eq_left e]
  linarith [sq_nonneg (11*d-2*h),sq_nonneg z,mul_nonneg e hp.le,sq_nonneg h]

theorem full_floor {A B h m v T : ℝ} (hp : 0 < h) (tp : 0 < T)
    (bp : 0 ≤ B) (bh : B ≤ h) (vp : 0 ≤ v) (depth : 2*h-B ≤ T)
    (upper : m ≤ v/T + 1/50) (outward : h-A ≤ v) :
    (19:ℝ)/1100 * h^2 ≤ (A^2+B^2)/2 - (max (A+B-h) 0)^2/4
        + h*v - (1+m)*h^2/2 + (A-B)^2/2 := by
  linarith only [square_floor hp (A+B-h) (A-B),
    supporting_slope_bound hp tp bp bh vp depth upper,
    mul_le_mul_of_nonneg_right outward (show 0 ≤ 3*h-B by linarith)]

end SquarePeg.ArcReturn.PairedDepths
