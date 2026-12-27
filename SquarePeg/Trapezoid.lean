import SquarePeg.RayPatch

/-!
# Expanding the inner base of a short configuration

In curve order A,B,D,C put K = AD + BC and H = AD - BC as
vectors. The two bases AC and BD will be nonnegative multiples of
K. Their midpoints are separated by H/2. The prescribed field
would collapse AC at the far end of the deformation, which short
order forbids. The only exit is an isosceles trapezoid whose
height equals the arithmetic mean of its unequal base lengths.
-/

noncomputable section
namespace SquarePeg.Trapezoid
open Set Real ChartBundle InvariantFour BalancedContinuum BalancedCoverage
  GapSlice MovingDefect RayEscape RayShort Exchange
open scoped unitInterval

variable {γ : ℝ → ℂ} {β η : ℝ} {q : Four} {s : ℝ}

def K (q : Four) : ℂ := firstDiag q + secondDiag q
def H (q : Four) : ℂ := firstDiag q - secondDiag q
def outer (q : Four) := q.2.2 - q.1.1
def inner (q : Four) := q.2.1 - q.1.2
def field (q : Four) := -K q

theorem field_cont : Continuous field := by unfold field K firstDiag secondDiag; fun_prop

theorem outer_ne (D : ChartData γ) (hb : 0 < β) (hs : η < 1/4)
    (h : Short γ β η q) : outer q ≠ 0 := by
  obtain ⟨a,b,d,c,u,v,w,l,e,rfl⟩ := h
  exact sub_ne_zero.mpr (D.inj a c (by linarith) (by linarith)).symm

theorem formulas (e : defect q = (s:ℂ) * field q) :
    2 * outer q = ((1-s:ℝ):ℂ) * K q ∧ 2 * inner q = ((1+s:ℝ):ℂ) * K q := by
  simp only [defect,field,outer,inner,K,firstDiag,secondDiag,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_one] at e ⊢
  constructor
  · linear_combination e
  · linear_combination -e

theorem midpoints (q : Four) :
    q.1.2 + q.2.1 - (q.1.1 + q.2.2) = H q := by
  unfold H firstDiag secondDiag
  ring

theorem geometry (q : Four) :
    (K q).re * (H q).re + (K q).im * (H q).im = imbalance q ∧
    ‖K q‖^2 - ‖H q‖^2 = 4 * dot q := by
  simp only [K,H,imbalance,dot,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.sq_norm,Complex.normSq_apply]
  constructor <;> ring

theorem short_field (n : outer q ≠ 0) (u : s ∈ Icc (0:ℝ) 1)
    (eq : defect q = (s:ℂ) * field q) :
    s < 1 ∧ K q ≠ 0 ∧ inner q ≠ 0 ∧ ‖defect q‖ < ‖K q‖ := by
  obtain ⟨e,f⟩ := formulas eq
  have nz : ((1-s:ℝ):ℂ) * K q ≠ 0 := by
    rw [← e]
    exact mul_ne_zero (by norm_num) n
  have h : s < 1 := u.2.lt_of_ne (by
    intro es
    apply nz
    simp [es])
  have pos : K q ≠ 0 := fun w => nz (by rw [w,mul_zero])
  have hp : 0 < 1+s := by linarith only [u.1]
  have ni : inner q ≠ 0 := by
    intro z
    rw [z,mul_zero] at f
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') pos) f.symm
  refine ⟨h,pos,ni,?_⟩
  rw [eq,field,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg u.1,norm_neg]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr pos) h

theorem free (n : outer q ≠ 0) (u : s ∈ Icc (0:ℝ) 1)
    (eq : defect q = (s:ℂ) * field q) (hd : dot q ≤ 0) : Free q := by
  obtain ⟨_,_,ni,lt⟩ := short_field n u eq
  have t : ‖K q‖ ≤ ‖H q‖ :=
    le_of_sq_le_sq (by linarith only [(geometry q).2,hd]) (norm_nonneg _)
  have k := lt.trans_le t
  refine ⟨?_,(sub_ne_zero.mp ni).symm,?_,sub_ne_zero.mp n⟩
  · intro e
    have he : H q = -defect q := by
      unfold H firstDiag secondDiag defect
      rw [e]
      ring
    rw [he,norm_neg] at k
    exact lt_irrefl _ k
  · intro e
    have he : H q = defect q := by
      unfold H firstDiag secondDiag defect
      rw [e]
      ring
    rw [he] at k
    exact lt_irrefl _ k

def ratio (q : Four) := ‖defect q‖ / ‖K q‖

structure Fits (γ : ℝ → ℂ) (β η : ℝ) (q : Four) : Prop where
  short : Short γ β η q
  slots : q ∈ MovingDefect.slots γ β
  distinct : Free q
  ray : Ray q
  nonzero : K q ≠ 0
  tilt : ratio q ∈ Ico (0:ℝ) 1
  eq : defect q = (ratio q : ℂ) * field q

theorem fits (D : ChartData γ) (hb : 0 < β) (hs : η < 1/4)
    (h : Short γ β η q) (m : q ∈ locus γ β field) : Fits γ β η q := by
  obtain ⟨z,r,s,e⟩ := m
  have n := outer_ne D hb hs h
  obtain ⟨hi,nz,_⟩ := short_field n s.2 e
  have eq : ratio q = (s:ℝ) := by
    rw [ratio,e,field,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg s.2.1,
      norm_neg,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr nz)]
  exact ⟨h,z,free n s.2 e r.2,r,nz,by rw [eq]; exact ⟨s.2.1,hi⟩,by rw [eq]; exact e⟩

theorem ordered (h : Fits γ β η q) :
    ∃ a b d c : ℝ, a < b ∧ b < d ∧ d < c ∧ c-a ≤ η ∧
    (b-a)+(c-d) = β ∧ q = ((γ a,γ b),(γ d,γ c)) := by
  obtain ⟨a,b,d,c,u,v,w,l,e,rfl⟩ := h.short
  exact ⟨a,b,d,c,u.lt_of_ne (fun z => h.distinct.1 (congrArg γ z)),
    v.lt_of_ne (fun z => h.distinct.2.1 (congrArg γ z)),
    w.lt_of_ne (fun z => h.distinct.2.2.1 (congrArg γ z)),l,e,rfl⟩

theorem bases (h : Fits γ β η q) :
    (K q).re*(H q).re + (K q).im*(H q).im = 0 ∧
    2 * outer q = ((1-ratio q:ℝ):ℂ) * K q ∧ 2 * inner q = ((1+ratio q:ℝ):ℂ) * K q ∧
    2 * ‖outer q‖ = (1-ratio q)*‖K q‖ ∧ 2 * ‖inner q‖ = (1+ratio q)*‖K q‖ := by
  obtain ⟨e,f⟩ := formulas h.eq
  have u := congrArg norm e
  have v := congrArg norm f
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (sub_nonneg.mpr h.tilt.2.le)] at u
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (add_nonneg zero_le_one h.tilt.1)] at v
  exact ⟨(geometry q).1.trans h.ray.1,e,f,by simpa using u,by simpa using v⟩

theorem long (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (hb : β ∈ Ioo (0:ℝ) 1) (h : Fits γ β η q) (e : defect q = 0) : dot q < 0 := by
  apply h.ray.2.lt_of_ne
  intro eq
  have z : q ∈ roots γ β := ⟨e,h.slots⟩
  exact hn (square_of_joint_zero (genuine_root D hb z).1 eq h.ray.1)

/-- At the exit the two bases have different lengths. Their sum
is exactly twice the distance between their midpoints. -/
def Target (q : Four) : Prop :=
  dot q = 0 ∧ 0 < ratio q ∧ ‖outer q‖ < ‖inner q‖ ∧
  ‖outer q‖ + ‖inner q‖ = ‖H q‖

theorem target (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (hb : β ∈ Ioo (0:ℝ) 1) (h : Fits γ β η q) (exit : Exit field q) : Target q := by
  have eq : dot q = 0 := by
    rcases exit with bad|g|end'
    · exact (bad h.distinct).elim
    · have im : 2 * dot q = 0 := congrArg Complex.im g
      linarith only [im]
    · have t := (short_field (sub_ne_zero.mpr h.distinct.2.2.2)
        (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
        (q := q) (by simpa using end')).1
      exact (lt_irrefl _ t).elim
  have rp : 0 < ratio q := by
    apply h.tilt.1.lt_of_ne
    intro z
    have d : defect q = 0 := by simpa [← z] using h.eq
    exact (long D hn hb h d).ne eq
  have same : ‖K q‖ = ‖H q‖ := by
    have e := (geometry q).2
    have sq : ‖K q‖^2 = ‖H q‖^2 := by linarith only [e,eq]
    exact le_antisymm (le_of_sq_le_sq sq.le (norm_nonneg _))
      (le_of_sq_le_sq sq.ge (norm_nonneg _))
  obtain ⟨_,_,_,u,v⟩ := bases h
  exact ⟨eq,rp,by linarith only [u,v,mul_pos rp (norm_pos_iff.mpr h.nonzero)],
    by linarith only [u,v,same]⟩

theorem crossing (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (he : 0 < η) (hs : η < 1/4) :
    ∃ ε > (0:ℝ), ε ≤ 1 ∧ ∀ β ∈ Ioo (0:ℝ) ε,
      ∃ S : Set Four, IsCompact S ∧ IsConnected S ∧
        (∀ q ∈ S, Fits γ β η q) ∧
        (∃ q ∈ S, defect q = 0 ∧ dot q < 0) ∧ (∃ q ∈ S, Target q) := by
  obtain ⟨ε,p,m,k⟩ := RayPatch.crossing D hn he hs
  refine ⟨ε,p,m,?_⟩
  intro β hb
  have i : β ∈ Ioo (0:ℝ) 1 := ⟨hb.1,hb.2.trans_le m⟩
  obtain ⟨S,c,t,h,⟨a,ha,ea⟩,b,bm,eb⟩ := k β hb field field_cont
  have f (q) (hq : q ∈ S) := fits D hb.1 hs (h q hq).1 (h q hq).2
  exact ⟨S,c,t,f,⟨a,ha,ea,long D hn i (f a ha) ea⟩,b,bm,target D hn i (f b bm) eb⟩

end SquarePeg.Trapezoid
end
