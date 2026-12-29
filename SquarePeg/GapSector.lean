import SquarePeg.FoldedRays

/-! # Midpoint signs at a prescribed positive side gap

The paper supplies the degree input to the connected selection theorem.
The last section verifies far contact in the frame of the short base.
-/
noncomputable section
namespace SquarePeg.GapSector
open InvariantFour BalancedContinuum ChordSplit SignedMidpoint Exchange Set
open scoped unitInterval

def second (b : Four) : ℝ := projection (defect b) (secondDiag b)

def reading (t : ℝ) (b : Four) : Prop :=
  signed b + second b = t * (signed b - second b)

theorem second_continuous : Continuous second := by
  unfold second projection defect secondDiag
  fun_prop

theorem coordinates {b : Four} {t : ℝ} (h : reading t b) :
    2 * signed b = (t+1)*(signed b-second b) ∧
    2 * second b = (t-1)*(signed b-second b) := by
  unfold reading at h
  constructor <;> linear_combination h

theorem ordered {b : Four} (h : signed b > second b) :
    ‖oppositeEdge b‖ < ‖ArcBalance.q b‖ := by
  have e : 0 < ‖ArcBalance.q b‖^2 - ‖oppositeEdge b‖^2 := by
    rw [side_identity]; exact sub_pos.mpr h
  nlinarith [norm_nonneg (ArcBalance.q b),norm_nonneg (oppositeEdge b)]

theorem projections {b : Four} {a d : ℝ}
    (h : quarter b)
    (e : defect b = (a:ℂ)*firstDiag b + (d:ℂ)*secondDiag b) :
    signed b = a*‖firstDiag b‖^2 ∧ second b = d*‖firstDiag b‖^2 := by
  unfold signed second
  rcases h with h|h <;> rw [e,h] <;>
    simp [projection,Complex.sq_norm,Complex.normSq_apply] <;>
    constructor <;> ring

theorem sector {b : Four} {r t : ℝ} (h : quarter b) (n : firstDiag b ≠ 0)
    (hr : 0 < r)
    (e : defect b = (↑(r*(t+1)) : ℂ)*firstDiag b + ↑(r*(t-1))*secondDiag b) :
    second b < signed b ∧ reading t b := by
  obtain ⟨h₁,h₂⟩ := projections h e
  unfold reading
  rw [h₁,h₂]
  constructor
  · exact mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos (norm_pos_iff.mpr n))
  · ring

theorem only_collision {b : Four} (lt : second b < signed b)
    (q : quarter b) :
    b.1.1 ≠ b.1.2 ∧ b.1.2 ≠ b.2.1 ∧ b.1.1 ≠ b.2.2 := by
  have f := ordered lt
  have eq : ‖firstDiag b‖ = ‖secondDiag b‖ := by
    rcases q with h|h <;> rw [h] <;> simp
  unfold firstDiag secondDiag at eq
  unfold oppositeEdge ArcBalance.q at f
  constructor
  · intro e
    rw [e,sub_self,norm_zero] at f
    exact (not_lt_of_ge (norm_nonneg _)) f
  constructor
  · intro e
    rw [← e,norm_sub_rev b.1.2 b.2.2] at f
    rw [← e] at eq
    exact (ne_of_lt f) eq.symm
  · intro e
    rw [e,norm_sub_rev b.1.2 b.2.2] at f
    rw [e] at eq
    exact (ne_of_lt f) eq

def target (u : I) : ℝ := 4*(u:ℝ)-2

def signs (T : Set Four) (f : Four → ℝ) : Prop :=
  (∃ x ∈ T, f x < 0) ∧ (∃ x ∈ T, f x = 0) ∧ (∃ x ∈ T, 0 < f x)

theorem signs_of_requests {T : Set Four} (gt : ∀ b ∈ T, second b < signed b)
    (req : ∀ u : I, ∃ b ∈ T, reading (target u) b) :
    signs T signed ∧ signs T second := by
  obtain ⟨x,hx,x₁⟩ := req 0
  obtain ⟨y,hy,y₁⟩ := req 1
  obtain ⟨u,hu,u₁⟩ := req ⟨1/4,by constructor <;> norm_num⟩
  obtain ⟨v,hv,v₁⟩ := req ⟨3/4,by constructor <;> norm_num⟩
  norm_num [reading,target] at x₁ y₁ u₁ v₁
  refine ⟨⟨⟨x,hx,?_⟩,⟨u,hu,?_⟩,⟨y,hy,?_⟩⟩,⟨x,hx,?_⟩,⟨v,hv,?_⟩,⟨y,hy,?_⟩⟩ <;>
    linarith [gt x hx,gt y hy]

theorem same_family {K : Set Four} (ck : IsCompact K)
    (good : ∀ b ∈ K, 0 < separation b ∧ quarter b ∧ second b < signed b)
    (ask : ∀ f : Four → I, Continuous f → ∃ b ∈ K, reading (target (f b)) b) :
    ∃ T ⊆ K, IsCompact T ∧ IsConnected T ∧
      signs T signed ∧ signs T second ∧ ∃ c > (0:ℝ), ∀ b ∈ T,
        c ≤ separation b ∧ quarter b ∧ c ≤ signed b - second b := by
  have ct : Continuous target := by unfold target; fun_prop
  have cg := signed_continuous.sub second_continuous
  obtain ⟨T,sub,cp,cn,force⟩ := ForceComponent.component ck
    (R := fun b u _ => reading (target u) b)
    (fun f _ cf _ => ck.isClosed.inter (isClosed_eq
      (signed_continuous.add second_continuous) ((ct.comp cf).mul cg)))
    (fun f _ cf _ => ask f cf)
  have h := signs_of_requests (T := T) (fun b hb => (good b (sub hb)).2.2)
    (fun u => force (fun _ => u) (fun _ => u) continuous_const continuous_const)
  have cs : Continuous separation := by unfold separation; fun_prop
  obtain ⟨z,hz,hm⟩ := cp.exists_isMinOn cn.nonempty (cs.min cg).continuousOn
  obtain ⟨s,_,g⟩ := good z (sub hz)
  refine ⟨T,sub,cp,cn,h.1,h.2,_,lt_min s (sub_pos.mpr g),fun b hb => ?_⟩
  have l := le_min_iff.mp (show min (separation z) (signed z - second z) ≤ min (separation b) (signed b - second b) from hm hb)
  exact ⟨l.1,(good b (sub hb)).2.1,l.2⟩

theorem expansion (l p q : ℝ) (hl : 0 < l) (e : 0 < p+q) :
    l^2 < (l+p+q)^2 + (p-q)^2 := by
  nlinarith [mul_pos hl e, sq_nonneg (p-q),sq_nonneg (p+q)]

theorem point_formula (w x y z : ℂ) (rot : x-z = Complex.I*(w-y))
    (a : ℂ) (hy : y = w+((1+Complex.I)+a)*(x-w)) :
    z = x+Complex.I*((1+Complex.I)+a)*(x-w) ∧
    x+z-y-w = (Complex.I-1)*a*(x-w) := by
  rw [hy] at rot ⊢
  constructor
  · linear_combination -rot
  · linear_combination -rot + (x-w)*Complex.I_sq

theorem polar_identity (u v d : ℝ) (e : u*v=d^2+(u+v)*d) :
    (u^2+d^2)*(v^2+d^2) = 2*((u+v)*d)^2 := by
  linear_combination (u*v-d^2+(u+v)*d)*e

theorem product_bound {u v d r : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hd : 0 < d)
    (e : u*v=d^2+(u+v)*d) (h₁ : r^2 ≤ u^2+d^2) (h₂ : r^2 ≤ v^2+d^2) :
    Real.sqrt 2*r^2 ≤ 2*((u+v)*d) := by
  have sq : (Real.sqrt 2*r^2)^2 ≤ (2*((u+v)*d))^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith [polar_identity u v d e,
      mul_le_mul h₁ h₂ (sq_nonneg r) (by positivity)]
  exact le_of_sq_le_sq sq (by positivity)

theorem far_radius {u v d r p q : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hd : 0 < d)
    (e : u*v=d^2+(u+v)*d) (h₁ : r^2 ≤ u^2+d^2) (h₂ : r^2 ≤ v^2+d^2)
    (_hp : 0 ≤ p) (hq : 0 ≤ q) (hn : 0 < p+q) :
    ((1+Real.sqrt 2)*r)^2 < (v+p)^2+(d+(u+v)+q)^2 := by
  have k := product_bound hu hv hd e h₁ h₂
  have lb : (2+Real.sqrt 2)*r^2 ≤ (u+v)^2 := by linarith
  have s : ((1+Real.sqrt 2)*r)^2 = (3+2*Real.sqrt 2)*r^2 := by
    rw [mul_pow,add_sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [s]
  have inc : 0 < v*p+(d+(u+v))*q := by
    linarith [mul_pos hv hn,mul_nonneg (by linarith : 0 ≤ d+u) hq]
  linarith only [lb,k,h₂,inc,sq_nonneg p,sq_nonneg q]

theorem angle_bounds {u v d p q : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hd : 0 < d)
    (e : u*v=d^2+(u+v)*d)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : 0 < p+q) :
    let H := d+(u+v)
    let dot := (H+p)*(H+q)-(v+p)*(u+q)
    0 < dot ∧ dot < (v+p)*(H+p)+(H+q)*(u+q) := by
  dsimp only
  constructor
  · linarith [show 0 < (u+v)*(d+(u+v))+(v+d)*p+(u+d)*q by positivity]
  · linarith [mul_pos (add_pos hu hv) hn, sq_nonneg p, sq_nonneg q]

/-- Far-pair alternative, in coordinates centered at the interior probe. -/
theorem pair_obstruction {u v d r p q : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hd : 0 < d)
    (e : u*v=d^2+(u+v)*d) (h₁ : r^2 ≤ u^2+d^2) (h₂ : r^2 ≤ v^2+d^2)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : 0 < p+q) :
    let y : ℂ := ↑(-v-p) + ↑(-(d+(u+v))-q)*Complex.I
    let z : ℂ := ↑(u+q) + ↑(-(d+(u+v))-p)*Complex.I
    ((1+Real.sqrt 2)*r)^2 < ‖y‖^2 ∧ ((1+Real.sqrt 2)*r)^2 < ‖z‖^2 ∧
      0 < projection y z ∧ projection y z < y.re*z.im - y.im*z.re := by
  have a := far_radius hu hv hd e h₁ h₂ hp hq hn
  have b := far_radius hv hu hd (by linarith) h₂ h₁ hq hp (by linarith)
  obtain ⟨c,f⟩ := angle_bounds hu hv hd e hp hq hn
  simp [projection,Complex.sq_norm,Complex.normSq_apply]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem polar_product {u v d a b : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (e : u*v=d^2+(u+v)*d) (ea : a^2 = u^2+d^2) (eb : b^2 = v^2+d^2) :
    2*((u+v)*d) = Real.sqrt 2*a*b := by
  have h : (2*((u+v)*d))^2 = (Real.sqrt 2*a*b)^2 := by
    rw [mul_pow (Real.sqrt 2*a) b,mul_pow (Real.sqrt 2) a,ea,eb,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith [polar_identity u v d e]
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp h

theorem sharp_far {u v d a b p q : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (e : u*v=d^2+(u+v)*d) (ea : a^2 = u^2+d^2) (eb : b^2 = v^2+d^2)
    (hq : 0 ≤ q) (hn : 0 < p+q) :
    (a+Real.sqrt 2*b)^2 < (v+p)^2+(d+(u+v)+q)^2 := by
  have k := polar_product hu hv hd ha hb e ea eb
  rw [add_sq a,mul_pow (Real.sqrt 2),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [k,e,ea,eb,mul_pos hv hn,
    mul_nonneg (by linarith : 0 ≤ d+u) hq,sq_nonneg p,sq_nonneg q]

theorem narrow_cone {y z : ℂ} {m : ℝ} (hm : m^2+2*m ≤ 1)
    (hy : 0 ≤ y.re) (hz : 0 ≤ z.re)
    (ay : |y.im| ≤ m*y.re) (az : |z.im| ≤ m*z.re) :
    |y.re*z.im-y.im*z.re| ≤ projection y z := by
  have yy := mul_le_mul_of_nonneg_right ay hz
  have zz := mul_le_mul_of_nonneg_left az hy
  have yz := mul_le_mul ay az (abs_nonneg _) ((abs_nonneg _).trans ay)
  calc
    _ ≤ |y.re*z.im|+|y.im*z.re| := abs_sub _ _
    _ ≤ projection y z := by
      rw [abs_mul,abs_mul,abs_of_nonneg hy,abs_of_nonneg hz]
      rw [← abs_mul] at yz
      unfold projection
      linarith [neg_le_abs (y.im*z.im),mul_le_mul_of_nonneg_right hm (mul_nonneg hy hz)]

theorem flux_switch {f g : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {a b c : ℝ}
    (lower : f b = T a b) (upper : g a ≤ T a b)
    (advance : g c ≤ g a) : g c ≤ f b :=
  advance.trans (upper.trans_eq lower.symm)

theorem flux_decay {f : ℕ → ℝ} (positive : 0 < f 0)
    (step : ∀ n, f n ≤ f (n+1))
    (small : ∀ e > 0, ∃ n, f n < e) : False := by
  obtain ⟨n,h⟩ := small _ positive
  exact (not_lt_of_ge (monotone_nat_of_le_succ step (Nat.zero_le n))) h

/-! ## Polar boundary of the mod-two continuation -/

theorem recover_pair {y z p q : ℂ}
    (a : Complex.I*(y-p)-(z-q) = 0) (b : (z-q)-(y-p) = 0) :
    y = p ∧ z = q := by
  have t : (Complex.I-1)*(y-p)=0 := by linear_combination a+b
  have n : Complex.I-1 ≠ 0 := by
    intro e
    have h := congrArg Complex.im e
    norm_num at h
  have c := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left n)
  exact ⟨c,by rw [c] at b; simpa [sub_eq_zero] using b⟩

theorem polar_square {s a b : ℝ} (hs : s^2=2) :
    let w : ℂ := a
    let x : ℂ := ↑(-s*b/2)*(1+Complex.I)
    let y : ℂ := -Complex.I*↑(a+s*b)
    let z : ℂ := ↑(s*a+b)*↑(s/2)*(1-Complex.I)
    x-z = Complex.I*(w-y) ∧ x+z-y-w=0 := by
  simp only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_ofNat]
  have h : (s:ℂ)^2 = 2 := by exact_mod_cast hs
  constructor
  · linear_combination (Complex.I-1)*a/2*h - (↑a+↑s*↑b)*Complex.I_sq
  · linear_combination (1-Complex.I)*a/2*h

theorem cutoff_side {a b r d : ℝ} (hr : 0 < r) (ha : r ≤ a)
    (hb : r ≤ b) (hd : a^2+b^2 ≤ d^2) :
    (Real.sqrt 2*r)^2 ≤ d^2 := by
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith [pow_le_pow_left₀ hr.le ha 2,pow_le_pow_left₀ hr.le hb 2]

def shrink (t r a : ℝ) := (1-t)*a+t*r

theorem excess_law {s r t a b y e : ℝ}
    (h : shrink t r y = shrink t r a + s*shrink t r b + (1-t)*e) :
    (1-t)*(y-a-s*b-e) = s*t*r := by
  unfold shrink at h
  linear_combination h

theorem equal_excess {s r t a b y z e : ℝ} (lt : t < 1)
    (h₁ : shrink t r y = shrink t r a + s*shrink t r b + (1-t)*e)
    (h₂ : shrink t r z = shrink t r b + s*shrink t r a + (1-t)*0) :
    (y-a-s*b)-(z-b-s*a)=e := by
  apply mul_left_cancel₀ (sub_pos.mpr lt).ne'
  linear_combination excess_law h₁ - excess_law h₂

theorem strict_excess {s r t a b y : ℝ} (hs : 0 < s) (hr : 0 < r)
    (ht : 0 < t) (lt : t < 1)
    (h : shrink t r y = shrink t r a + s*shrink t r b + (1-t)*0) :
    a + s*b < y := by
  have e := excess_law h
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr lt).le
  linarith [mul_pos (mul_pos hs ht) hr]

end SquarePeg.GapSector
end
