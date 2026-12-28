import SquarePeg.PairedDepthsShorten

/-! A one-sided replacement. A fixed fraction of the upper integral suffices.
No lower bound on any secant slope is used. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

def RiseBound (f : ℝ → ℝ) : Prop :=
  ∀ u v, u ≤ v → f v - f u ≤ 2/3 * (v-u)

variable {f g F G : ℝ → ℝ} {T x h D A v m u : ℝ}

theorem one_sided_order (rise : RiseBound f)
    {a b t y : ℝ} (ord : a < b)
    (c : armShift f t y (t-a) = 0) (d : armShift f t x (t-b) = 0)
    (e : axisGap f g t y (t-a) = 0) (j : axisGap f g t x (t-b) = 0)
    (south : endGap f g t y (t-a) < 0)
    (north : 0 < endGap f g t x (t-b)) :
    y < x ∧ g x + (b-a) < g y := by
  rw [vertical_at_zero c e] at south
  rw [vertical_at_zero d j] at north
  refine ⟨?_,by linarith⟩
  by_contra! n
  rcases n.eq_or_lt with eq|lt
  · subst y; linarith
  unfold armShift at c d
  unfold axisGap at e j
  rw [sub_sub_cancel] at c d e j
  have r := rise a b ord.le
  have q := rise (y-(t-a)) (x-(t-b)) (by linarith)
  linarith

/-- The signed count of contacts on the wrong side cannot pass a
running maximum of the upper graph. -/
theorem wrong_side_forbidden (hg : InCone g) (hf : InCone f)
    {s r t x : ℝ}
    (dep : t-s = f s - f r) (wrong : g t + (t-s) + f x < 0)
    (record : f r ≤ f s) : False := by
  linarith [nonnegative_height hg t,nonnegative_height hf x]

theorem depth_pair (hf : InCone f) (hg : InCone g) (tp : 0 < T)
    (d : armShift f T x D = 0) (out : 0 ≤ axisGap f g T x D)
    (q : endGap f g T x D = 0) :
    0 < x ∧ 0 < T-x ∧ -(T-x) ≤ D ∧ 3*(T-x)+D ≤ 2*T := by
  have rp := (south_is_real hf hg tp d q.le).2
  have lt := (hf.2 _ rp).2
  have h := exit_height_data hf hg tp d out q
  unfold armShift at d
  obtain ⟨xp,hp,bh,l,_⟩ := h
  exact ⟨xp,hp,by linarith [nonnegative_height hf (T-D),bh],by linarith⟩

theorem slope_charge (hp : 0 < h) (tp : 0 < T) (vp : 0 ≤ v)
    (dh : -h ≤ D) (depth : 3*h+D ≤ 2*T) (upper : m ≤ v/T + 1/250) :
    m*h^2/2 ≤ v*(h/3 + max (-D) 0/6)+h^2/500 := by
  have r : h^2/2 ≤ T*(h/3+max (-D) 0/6) := by
    rcases le_total 0 D with p|p
    · rw [max_eq_right (by linarith : -D ≤ 0)]
      linarith [mul_le_mul_of_nonneg_right (show 3*h ≤ 2*T by linarith) hp.le]
    rw [max_eq_left (by linarith : 0 ≤ -D)]
    linarith [mul_le_mul_of_nonneg_right depth (show 0 ≤ 2*h-D by linarith),
      mul_nonneg (show 0 ≤ -D by linarith) (show 0 ≤ h+D by linarith)]
  have z := (le_div_iff₀ tp).mp (show m-1/250 ≤ v/T by linarith)
  apply le_of_mul_le_mul_right _ tp
  linarith only [mul_le_mul_of_nonneg_left r vp, mul_le_mul_of_nonneg_right z (sq_nonneg h)]

theorem rise_floor (hp : 0 < h) (tp : 0 < T) (vp : 0 ≤ v) (ap : 0 ≤ A)
    (dh : -h ≤ D) (depth : 3*h+D ≤ 2*T) (upper : m ≤ v/T + 1/250)
    (out : h-A ≤ v) :
    h^2/400 ≤ 2*h*A/3 - 4*h^2/27 + h*v - (1+m)*h^2/2 + D^2/2 := by
  have c := slope_charge hp tp vp dh depth upper
  have n : 0 ≤ 2*h/3 - max (-D) 0/6 := by
    have t : max (-D) 0 ≤ h := max_le (by linarith) hp.le
    linarith
  have r := mul_le_mul_of_nonneg_right out n
  have u := mul_nonneg ap (le_max_right (-D) (0:ℝ))
  have k : D^2/2 - h*max (-D) 0/6 ≥ -h^2/72 := by
    rcases le_total 0 D with pos|neg
    · rw [max_eq_right (by linarith : -D ≤ 0)]
      linarith [sq_nonneg h, sq_nonneg D]
    rw [max_eq_left (by linarith : 0 ≤ -D)]
    linarith [sq_nonneg (6*D+h)]
  linarith only [r,c,u,k,sq_nonneg h]

end SquarePeg.ArcReturn.PairedDepths
