import SquarePeg.NormalSweep

/-! # Inward contacts and a positive-size midpoint crossing

The first sections normalize the base length to one. The last section
uses physical lengths. See docs/inward-passage.md for the degree proofs.
-/
noncomputable section
namespace SquarePeg.InwardPassage
open Set

/-! ## The upper family has A = (u,v) and B = (−tv,tu). -/

theorem ratio (u v t : ℝ) :
    (t*v-(1-u),-t*u-(-v)) = (u+t*v-1,v-t*u) := by
  apply Prod.ext <;> dsimp <;> ring

theorem perp (u v t : ℝ) :
    u*(-t*v)+v*(t*u)=0 ∧ (-t*v)^2+(t*u)^2=t^2*(u^2+v^2) := by
  constructor <;> ring

theorem equal_test {u v t : ℝ} (hn : 0<u^2+v^2) (ht : 0≤t) :
    (-t*v)^2+(t*u)^2=u^2+v^2 ↔ t=1 := by
  rw [(perp u v t).2]
  constructor
  · intro h
    have : t^2=1 := mul_right_cancel₀ hn.ne' (by rw [h,one_mul])
    nlinarith
  · rintro rfl
    ring

theorem solve {u v t a b : ℝ} (ha : a=u+t*v-1) (hb : b=v-t*u) :
    (1+t^2)*u=1+a-t*b ∧ (1+t^2)*v=b+t*(1+a) := by
  subst a; subst b
  constructor <;> ring

theorem recovered {u v t a b : ℝ} (ha : a=u+t*v-1) (hb : b=v-t*u)
    (ht : t=1) :
    NormalSweep.y a b = ⟨1-u,-v⟩ ∧ NormalSweep.z a b = ⟨t*v,-t*u⟩ := by
  subst a; subst b; subst t
  constructor <;> apply Complex.ext <;> simp [NormalSweep.y,NormalSweep.z] <;> ring

theorem clearance {u v t a b : ℝ} (ha : a=u+t*v-1) (hb : b=v-t*u) :
    (1+t^2)*((1-u)^2+v^2) = a^2+(b+t)^2 ∧
    (1+t^2)*((1-t*v)^2+(t*u)^2) = (1-t*b)^2+(t*a)^2 ∧
    (1+t^2)*(u^2+v^2)=(1+a)^2+b^2 := by
  subst a; subst b
  refine ⟨?_,?_,?_⟩ <;> ring

theorem no_adjacent {a b t : ℝ} (hw : 0<a^2+b^2) (hb : 0≤b) (hb' : b<1)
    (ht : 0≤t) (ht' : t≤1) :
    0<a^2+(b+t)^2 ∧ 0<(1-t*b)^2+(t*a)^2 := by
  have h : 0<1-t*b := by nlinarith
  constructor
  · nlinarith [mul_nonneg hb ht, sq_nonneg t]
  · positivity

theorem real_floor {a t : ℝ} (ha : 0<a) :
    (1+t^2)*(min 1 a)^2 ≤ a^2+t^2 ∧
    (1+t^2)*(min 1 a)^2 ≤ 1+(t*a)^2 := by
  by_cases h : a≤1
  · rw [min_eq_right h]
    have e : 0≤1-a^2 := by nlinarith
    constructor <;> nlinarith [mul_nonneg (sq_nonneg t) e]
  · rw [min_eq_left (le_of_not_ge h)]
    have e : 0≤a^2-1 := by nlinarith
    constructor <;> nlinarith [mul_nonneg (sq_nonneg t) e]

theorem centered_rhombus {u v t : ℝ} (ha : (1:ℝ)=u+t*v-1) (hb : (0:ℝ)=v-t*u) :
    (1-u)^2+v^2=1 ∧ (1-t*v)^2+(t*u)^2=1 := by
  obtain ⟨h,k,_⟩ := clearance ha hb
  constructor
  · apply mul_left_cancel₀ (by positivity : 1+t^2≠0)
    rw [h]; ring
  · apply mul_left_cancel₀ (by positivity : 1+t^2≠0)
    rw [k]; ring

theorem real_center {u v t : ℝ} (ha : (1:ℝ)=u+t*v-1) (hb : (0:ℝ)=v-t*u)
    (ht : t=1) : u=1 ∧ v=1 := by
  subst t
  constructor <;> linarith

theorem apex_offsets (a b : ℝ) :
    ‖NormalSweep.y a b-NormalSweep.y 0 0‖^2=(a^2+b^2)/2 ∧
    ‖NormalSweep.z a b-NormalSweep.z 0 0‖^2=(a^2+b^2)/2 := by
  simp [NormalSweep.y,NormalSweep.z,Complex.sq_norm,Complex.normSq_apply]
  constructor <;> ring

theorem sight_products (a b : ℝ) :
    let x := (1-a+b)/2
    let d := (1+a+b)/2
    (-x)*(1-x)+d*d = (a^2+b^2+a+b)/2 ∧
    x*d+d*(1-x)=(1+a+b)/2 := by
  dsimp
  constructor <;> ring

theorem sight_bounds {a b r : ℝ} (he : a^2+b^2=r^2) (hb : 0≤b)
    (hr : 0≤r) (hr' : r<1) :
    0<1+a+b ∧ -r ≤ (a^2+b^2+a+b)/(1+a+b) ∧
      (a^2+b^2+a+b)/(1+a+b)<1 := by
  have h : -r≤a := by nlinarith [sq_nonneg b]
  have hp : 0<1+a+b := by linarith
  refine ⟨hp,(le_div_iff₀ hp).mpr ?_,(div_lt_iff₀ hp).mpr ?_⟩
  · nlinarith [mul_nonneg (show 0≤1+r by linarith) (show 0≤a+b+r by linarith)]
  · nlinarith

theorem sight_end {a b : ℝ} (he : a^2+b^2=1) (hb : 0<b) :
    (a^2+b^2+a+b)/(1+a+b)=1 := by
  have : -1≤a := by nlinarith [sq_nonneg b]
  rw [he,div_self (by linarith : 1+a+b≠0)]

theorem reflected (a b : ℝ) :
    1-(NormalSweep.z a b).re=(NormalSweep.y a (-b)).re ∧
    (NormalSweep.z a b).im=(NormalSweep.y a (-b)).im := by
  simp [NormalSweep.y,NormalSweep.z]
  constructor <;> ring


/-! ## Two folded arcs in a shared coordinate system -/

theorem diagonal_coordinates {X Y Z W : ℂ}
    (h : W-Y=Complex.I*(Z-X)) :
    W.re-Y.re=X.im-Z.im ∧ X.re-Z.re=Y.im-W.im := by
  have r := congrArg Complex.re h
  have s := congrArg Complex.im h
  simp at r s
  constructor <;> linarith

theorem gaps {x y z w R S a : ℝ} (hx : x-z=S) (hw : w-y=R)
    (h : z-y=a*(w-x)) :
    (1+a)*(w-x)=R-S ∧ (1+a)*(x-y)=a*R+S ∧ (1+a)*(w-z)=R+a*S := by
  subst R; subst S
  refine ⟨?_,?_,?_⟩
  · linear_combination -h
  · linear_combination h
  · linear_combination -h

theorem mean_bound {a m M R S u : ℝ} (ha : 0≤a) (hr : R ∈ Icc m M)
    (hs : S ∈ Icc m M) (hu : (1+a)*u=a*R+S) : u ∈ Icc m M := by
  have hp : 0<1+a := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [hu]
    linarith only [mul_le_mul_of_nonneg_left hr.1 ha,hs.1]
  · apply le_of_mul_le_mul_left _ hp
    rw [hu]
    linarith only [mul_le_mul_of_nonneg_left hr.2 ha,hs.2]

theorem all_gaps {x y z w a m M : ℝ} (ha : 0≤a) (hx : x-z ∈ Icc m M)
    (hw : w-y ∈ Icc m M) (h : z-y=a*(w-x)) :
    x-y ∈ Icc m M ∧ w-z ∈ Icc m M := by
  obtain ⟨_,p,q⟩ := gaps (R:=w-y) (S:=x-z) rfl rfl h
  exact ⟨mean_bound ha hw hx p,mean_bound ha hx hw (by linarith only [q])⟩

theorem windows {x y z w m M : ℝ} (xy : x-y ∈ Icc m M)
    (xz : x-z ∈ Icc m M) (wy : w-y ∈ Icc m M) (wz : w-z ∈ Icc m M) :
    let s := max x w
    y ∈ Icc (s-M) (s-m) ∧ z ∈ Icc (s-M) (s-m) ∧
    x ∈ Icc (s-(M-m)) s ∧ w ∈ Icc (s-(M-m)) s := by
  dsimp
  rcases le_total x w with h|h
  · rw [max_eq_right h]
    exact ⟨⟨by linarith [wy.1,wy.2],by linarith [wy.1]⟩,
      ⟨by linarith [wz.2],by linarith [wz.1]⟩,⟨by linarith [wy.2,xy.1],h⟩,
      ⟨by linarith [xy.1,xy.2],le_rfl⟩⟩
  · rw [max_eq_left h]
    exact ⟨⟨by linarith [xy.2],by linarith [xy.1]⟩,
      ⟨by linarith [xz.2],by linarith [xz.1]⟩,
      ⟨by linarith [xy.1,xy.2],le_rfl⟩,⟨by linarith [xy.2,wy.1],h⟩⟩

theorem comparison {q u a : ℝ} (hq : 0<q) (h : u=a*q) :
    (u≤q ↔ a≤1) ∧ (q≤u ↔ 1≤a) ∧ (u=q ↔ a=1) := by
  subst u
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro h1 <;> nlinarith

theorem exact_center {X Y Z W : ℂ} {a : ℝ}
    (ratio_eq : Z-Y=↑a*(W-X)) (width : Y.im-Z.im=X.im-W.im) (hq : W.im<X.im) :
    a=1 ∧ W+Y=Z+X := by
  have h := congrArg Complex.im ratio_eq
  simp at h
  have he : a=1 := by
    apply mul_right_cancel₀ (show X.im-W.im≠0 by linarith)
    linarith
  rw [he,Complex.ofReal_one,one_mul] at ratio_eq
  exact ⟨he, by linear_combination -ratio_eq⟩

theorem square_at_crossing {G : Set ℂ} {X Y Z W : ℂ} {a m : ℝ}
    (hx : X∈G) (hy : Y∈G) (hz : Z∈G) (hw : W∈G)
    (turn : W-Y=Complex.I*(Z-X)) (ratio_eq : Z-Y=↑a*(W-X))
    (hm : 0<m) (side : m≤X.im-W.im) (diag : m≤X.re-Z.re)
    (width : Y.im-Z.im=X.im-W.im) :
    Exchange.HasCenteredSquare G ∧ m≤‖W-X‖ ∧ W+Y=Z+X := by
  have hc := (exact_center ratio_eq width (by linarith)).2
  have hn : Z-X≠0 := by
    intro e
    have := congrArg Complex.re e
    simp at this
    linarith
  have hb := Complex.abs_im_le_norm (W-X)
  rw [Complex.sub_im] at hb
  exact ⟨Exchange.square_of_centered_diagonals hx hy hz hw hn turn hc,
    by linarith [neg_le_abs (W.im-X.im)],hc⟩

theorem square_on_family {K : Type*} [TopologicalSpace K] {S : Set K}
    (conn : IsPreconnected S) {G : Set ℂ} {X Y Z W : K → ℂ} {a : K → ℝ}
    {m : ℝ} (hm : 0<m)
    (marks : ∀ j ∈ S, X j ∈ G ∧ Y j ∈ G ∧ Z j ∈ G ∧ W j ∈ G)
    (shape : ∀ j ∈ S, W j-Y j=Complex.I*(Z j-X j) ∧
      Z j-Y j=↑(a j)*(W j-X j))
    (sep : ∀ j ∈ S, m≤(X j).im-(W j).im ∧ m≤(X j).re-(Z j).re)
    (c : ContinuousOn (fun j => ((Y j).im-(Z j).im)-((X j).im-(W j).im)) S)
    {l r : K} (hl : l ∈ S) (hr : r ∈ S)
    (lo : (Y l).im-(Z l).im≤(X l).im-(W l).im)
    (hi : (X r).im-(W r).im≤(Y r).im-(Z r).im) :
    Exchange.HasCenteredSquare G ∧
    ∃ j ∈ S, a j=1 ∧ W j+Y j=Z j+X j ∧ m≤‖W j-X j‖ := by
  obtain ⟨j,hj,he⟩ := conn.intermediate_value hl hr c
    (show (0:ℝ) ∈ Icc ((Y l).im-(Z l).im-((X l).im-(W l).im))
      ((Y r).im-(Z r).im-((X r).im-(W r).im)) from ⟨by linarith,by linarith⟩)
  have h : (Y j).im-(Z j).im=(X j).im-(W j).im := sub_eq_zero.mp he
  obtain ⟨hx,hy,hz,hw⟩ := marks j hj
  obtain ⟨ht,hq⟩ := shape j hj
  obtain ⟨hp,hd⟩ := sep j hj
  obtain ⟨hs,hb,hc⟩ := square_at_crossing hx hy hz hw ht hq hm hp hd h
  exact ⟨hs,j,hj,(exact_center hq h (by linarith)).1,hc,hb⟩

theorem physical_window {p q m M : ℝ} (hm : 0<m)
    (h : q+p ∈ Icc m M) (k : q-p ∈ Icc m M) :
    q-|p| ≥ m ∧ q+|p| ≤ M ∧ m^2≤p^2+q^2 ∧ p^2+q^2≤M^2 := by
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨k₁,k₂⟩ := k
  have he : m≤q-|p| ∧ q+|p|≤M := by
    rcases le_total 0 p with hp|hp
    · rw [abs_of_nonneg hp]; constructor <;> linarith
    · rw [abs_of_nonpos hp]; constructor <;> linarith
  have hh : (q+p)^2≤M^2 := by nlinarith
  have hk : (q-p)^2≤M^2 := by nlinarith
  refine ⟨he.1,he.2,?_,?_⟩ <;> nlinarith [sq_nonneg p]

theorem center_coordinates {X Y Z W : ℂ} (turn : W-Y=Complex.I*(Z-X))
    (mid : W+Y=Z+X) :
    let p := W.re-X.re
    let q := X.im-W.im
    X.im-Z.im=q+p ∧ Y.im-W.im=q-p ∧ ‖W-X‖^2=p^2+q^2 := by
  obtain ⟨h,k⟩ := diagonal_coordinates turn
  have a := congrArg Complex.re mid
  have b := congrArg Complex.im mid
  simp only [Complex.add_re,Complex.add_im] at a b
  dsimp
  refine ⟨by linarith,by linarith,?_⟩
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem physical_size {X Y Z W : ℂ} {m M : ℝ} (hm : 0<m)
    (turn : W-Y=Complex.I*(Z-X)) (mid : W+Y=Z+X)
    (h : X.im-Z.im ∈ Icc m M) (k : Y.im-W.im ∈ Icc m M) :
    ‖W-X‖ ∈ Icc m M := by
  obtain ⟨a,b,c⟩ := center_coordinates turn mid
  rw [a] at h
  rw [b] at k
  obtain ⟨_,_,l,u⟩ := physical_window hm h k
  rw [← c] at l u
  have hp : 0<M := by linarith [k.1,k.2]
  exact ⟨(sq_le_sq₀ hm.le (norm_nonneg _)).mp l,
    (sq_le_sq₀ (norm_nonneg _) hp.le).mp u⟩

end SquarePeg.InwardPassage
end
