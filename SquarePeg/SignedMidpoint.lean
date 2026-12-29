import SquarePeg.ChordSplit

/-! # Signed bisection with fixed labels

All signs use the same tuple ((Y,Z),(W,X)). Local degree supplying
the adaptive input is a separate paper argument.
-/
noncomputable section
namespace SquarePeg.SignedMidpoint
open InvariantFour BalancedContinuum ChordSplit Exchange Set
open scoped unitInterval

def onCurve (G : Set ℂ) (b : Four) : Prop :=
  b.1.1 ∈ G ∧ b.1.2 ∈ G ∧ b.2.1 ∈ G ∧ b.2.2 ∈ G

def signed (b : Four) := projection (defect b) (firstDiag b)

def quarter (b : Four) : Prop :=
  secondDiag b = Complex.I * firstDiag b ∨
  secondDiag b = -(Complex.I * firstDiag b)

def kite (b : Four) (d : ℝ) : Prop :=
  quarter b ∧ defect b = (d:ℂ) * firstDiag b

variable {G : Set ℂ} {b : Four} {d r : ℝ} {K : Set Four}

theorem projections (h : kite b d) :
    signed b = d * ‖firstDiag b‖^2 ∧
    projection (defect b) (secondDiag b) = 0 := by
  obtain ⟨e,v⟩ := h
  unfold signed
  rw [v]
  constructor
  · simp [projection,Complex.sq_norm,Complex.normSq_apply]
    ring
  · rcases e with e|e <;> rw [e] <;> simp [projection] <;> ring

theorem side_identity (b : Four) :
    ‖ArcBalance.q b‖^2 - ‖oppositeEdge b‖^2 =
      signed b - projection (defect b) (secondDiag b) := by
  simp [signed,projection,firstDiag,secondDiag,defect,ArcBalance.q,
    oppositeEdge,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem sign_by_edges (h : kite b d) :
    ‖ArcBalance.q b‖^2 - ‖oppositeEdge b‖^2 = d * ‖firstDiag b‖^2 := by
  rw [side_identity,(projections h).1,(projections h).2,sub_zero]

theorem axis_ne (hs : 0 < separation b) : firstDiag b ≠ 0 := by
  simp only [separation,lt_min_iff,norm_pos_iff,sub_ne_zero] at hs
  exact sub_ne_zero.mpr (Ne.symm hs.1.2)

theorem square_at_zero (mem : onCurve G b) (n : firstDiag b ≠ 0)
    (h : kite b 0) : HasCenteredSquare G := by
  exact both_bisections mem n h.1 (by simpa [signed] using (projections h).1)
    (projections h).2

theorem signed_continuous : Continuous signed := by
  unfold signed projection firstDiag defect
  fun_prop

theorem exact_crossing (ck : IsPreconnected K)
    (good : ∀ x ∈ K, onCurve G x ∧ 0 < separation x ∧ quarter x ∧
      projection (defect x) (secondDiag x) = 0)
    (lo : ∃ x ∈ K, signed x ≤ 0) (hi : ∃ y ∈ K, 0 ≤ signed y) :
    (∃ x ∈ K, signed x = 0 ∧ projection (defect x) (secondDiag x) = 0) ∧
      HasCenteredSquare G := by
  obtain ⟨x,hx,n⟩ := lo
  obtain ⟨y,hy,p⟩ := hi
  obtain ⟨z,hz,e⟩ := ck.intermediate_value hx hy signed_continuous.continuousOn
    (show (0:ℝ) ∈ Icc (signed x) (signed y) from ⟨n,p⟩)
  obtain ⟨m,s,u,v⟩ := good z hz
  exact ⟨⟨z,hz,e,v⟩,both_bisections m (axis_ne s) u e v⟩

theorem monotone_obstruction (h : kite b d) (le : d ≤ 0)
    (f : ℂ →ₗ[ℝ] ℝ) (yz : f b.1.1 < f b.1.2)
    (zw : f b.1.2 ≤ f b.2.1) (wx : f b.2.1 ≤ f b.2.2) : False := by
  have eq : defect b = d • firstDiag b := by
    rw [h.2,Complex.real_smul]
  have v := congrArg f eq
  simp only [defect,firstDiag,map_sub,map_add,map_smul,smul_eq_mul] at v
  have m := mul_nonpos_of_nonpos_of_nonneg le (sub_nonneg.mpr (yz.le.trans zw))
  linarith

theorem circle_zero (h : kite b d) (n : firstDiag b ≠ 0) (o : ℂ)
    (yz : ‖b.1.1-o‖^2 = ‖b.1.2-o‖^2)
    (yw : ‖b.1.1-o‖^2 = ‖b.2.1-o‖^2)
    (yx : ‖b.1.1-o‖^2 = ‖b.2.2-o‖^2) : d = 0 := by
  have eq : ‖firstDiag b‖^2 = ‖secondDiag b‖^2 := by
    rcases h.1 with e|e <;> simp [e,norm_mul]
  have p : projection (defect b) (b.1.1 + b.2.1 - 2*o) = 0 := by
    rw [h.2]
    have t : projection (firstDiag b) (b.1.1 + b.2.1 - 2*o) = 0 := by
      simp [firstDiag,projection,Complex.sq_norm,Complex.normSq_apply] at yw ⊢
      linarith
    simp [projection] at t ⊢
    linear_combination d * t
  have z : ‖defect b‖^2 = 0 := by
    simp [projection,defect,firstDiag,secondDiag,Complex.sq_norm,Complex.normSq_apply]
      at eq yz yw yx p ⊢
    linarith
  have aux := norm_eq_zero.mp (sq_eq_zero_iff.mp z)
  rw [h.2] at aux
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp aux).resolve_right n)

def offset (r : ℝ) (u : I) : ℝ := r * (2*(u:ℝ)-1)

/-- The input is a coincidence statement for variable signed requests.
Separate constant requests do not suffice. -/
def adaptive (K : Set Four) (r : ℝ) : Prop :=
  ∀ f : Four → I, Continuous f → ∃ b ∈ K, kite b (offset r (f b))

theorem closed_kites {X : Type*} [TopologicalSpace X]
    {g : X → Four} {f : X → ℝ} (cg : Continuous g) (cf : Continuous f) :
    IsClosed {x | kite (g x) (f x)} := by
  have c₁ : Continuous (fun x => firstDiag (g x)) := by unfold firstDiag; fun_prop
  have c₂ : Continuous (fun x => secondDiag (g x)) := by unfold secondDiag; fun_prop
  have c₃ : Continuous (fun x => defect (g x)) := by unfold defect; fun_prop
  exact ((isClosed_eq c₂ (continuous_const.mul c₁)).union
    (isClosed_eq c₂ (continuous_const.mul c₁).neg)).inter
    (isClosed_eq c₃ ((Complex.continuous_ofReal.comp cf).mul c₁))

theorem select_crossing (ck : IsCompact K) (h : adaptive K r) :
    ∃ T ⊆ K, IsCompact T ∧ IsConnected T ∧
      (∀ b ∈ T, ∃ u : I, kite b (offset r u)) ∧ adaptive T r := by
  let L := {b ∈ K | ∃ u : I, kite b (offset r u)}
  have co : Continuous (offset r) := by unfold offset; fun_prop
  have cl : IsCompact L := by
    let P := {p ∈ K ×ˢ (univ : Set I) | kite p.1 (offset r p.2)}
    have cp : IsCompact P := (ck.prod isCompact_univ).inter_right
      (closed_kites continuous_fst (co.comp continuous_snd))
    have e : Prod.fst '' P = L := by
      ext b
      constructor
      · rintro ⟨⟨b,u⟩,⟨⟨hb,_⟩,hu⟩,rfl⟩
        exact ⟨hb,u,hu⟩
      · rintro ⟨hb,u,hu⟩
        exact ⟨(b,u),⟨⟨hb,mem_univ _⟩,hu⟩,rfl⟩
    rw [← e]
    exact cp.image continuous_fst
  obtain ⟨T,sub,ct,kt,force⟩ := ForceComponent.component cl
    (R := fun b u _ => kite b (offset r u))
    (fun f _ cf _ => cl.isClosed.inter (closed_kites continuous_id (co.comp cf)))
    (by
      intro f _ cf _
      obtain ⟨x,hx,e⟩ := h f cf
      exact ⟨x,⟨hx,f x,e⟩,e⟩)
  exact ⟨T,fun _ hb => (sub hb).1,ct,kt,fun _ hb => (sub hb).2,
    fun f cf => force f f cf cf⟩

theorem protected_crossing (ck : IsCompact K) (hr : 0 < r) (h : adaptive K r)
    (good : ∀ x ∈ K, onCurve G x ∧ 0 < separation x) :
    ∃ T ⊆ K, IsCompact T ∧ IsConnected T ∧
      (∃ δ > (0:ℝ), ∀ x ∈ T, δ ≤ separation x ∧ onCurve G x ∧ quarter x ∧
        projection (defect x) (secondDiag x) = 0) ∧
      (∃ x ∈ T, signed x < 0) ∧ (∃ y ∈ T, 0 < signed y) ∧
      (∃ z ∈ T, signed z = 0 ∧ projection (defect z) (secondDiag z) = 0) ∧
        HasCenteredSquare G := by
  obtain ⟨T,sub,ct,kt,all,hf⟩ := select_crossing ck h
  have ok : ∀ x ∈ T, onCurve G x ∧ 0 < separation x ∧ quarter x ∧
      projection (defect x) (secondDiag x) = 0 := by
    intro x hx
    obtain ⟨u,hu⟩ := all x hx
    exact ⟨(good x (sub hx)).1,(good x (sub hx)).2,hu.1,(projections hu).2⟩
  obtain ⟨x,hx,e⟩ := hf (fun _ => 0) continuous_const
  obtain ⟨y,hy,f⟩ := hf (fun _ => 1) continuous_const
  have lo : signed x < 0 := by
    rw [(projections e).1]
    exact mul_neg_of_neg_of_pos (by simpa [offset] using hr)
      (sq_pos_of_pos (norm_pos_iff.mpr (axis_ne (ok x hx).2.1)))
  have hi : 0 < signed y := by
    rw [(projections f).1]
    exact mul_pos (by simpa [offset] using hr)
      (sq_pos_of_pos (norm_pos_iff.mpr (axis_ne (ok y hy).2.1)))
  have cs : Continuous separation := by unfold separation; fun_prop
  obtain ⟨z,hz,hm⟩ := ct.exists_isMinOn kt.nonempty cs.continuousOn
  refine ⟨T,sub,ct,kt,⟨separation z,(ok z hz).2.1,?_⟩,⟨x,hx,lo⟩,⟨y,hy,hi⟩,
    exact_crossing kt.isPreconnected ok ⟨x,hx,lo.le⟩ ⟨y,hy,hi.le⟩⟩
  exact fun w hw => ⟨hm hw,(ok w hw).1,(ok w hw).2.2⟩

/-! ## Excluding a square on a quadrant boundary in an elliptic shell -/

def mass (e x y : ℝ) := (1+e)*x^2 + (1-e)*y^2

theorem shell_estimates {e x y a b η : ℝ}
    (w : |mass e (x+a) (y+b) - 1| < η)
    (v : |mass e (x-a) (y-b) - 1| < η)
    (u : |mass e (x-b) (y+a) - 1| < η)
    (z : |mass e (x+b) (y-a) - 1| < η) :
    1-η < mass e x y + (a^2+b^2) ∧
    |e*(a^2-b^2)| < η ∧
    2 * (((1+e)*x)^2+((1-e)*y)^2) * (a^2+b^2) < η^2 := by
  simp only [abs_lt,mass] at w v u z ⊢
  refine ⟨by linarith,⟨by linarith,by linarith⟩,?_⟩
  let p := (1+e)*x*a+(1-e)*y*b
  let q := -(1+e)*x*b+(1-e)*y*a
  have hp : 0 < (η-2*p)*(η+2*p) := by unfold p; apply mul_pos <;> linarith
  have hq : 0 < (η-2*q)*(η+2*q) := by unfold q; apply mul_pos <;> linarith
  unfold p at hp
  unfold q at hq
  linarith only [hp,hq]

theorem shell_bound {e x y a b c η : ℝ} (he : 0 < e) (lt : e < 1)
    (hn : 0 < η) (cut : η*(1+2*e-e^2) ≤ e*(1-e))
    (cx : x^2 ≤ c) (cy : y^2 ≤ c) (ce : c = x^2 ∨ c = y^2)
    (ca : c ≤ a^2) (cb : c ≤ b^2) (cm : c = a^2 ∨ c = b^2)
    (avg : 1-η < mass e x y + (a^2+b^2))
    (dif : |e*(a^2-b^2)| < η)
    (rad : 2 * (((1+e)*x)^2+((1-e)*y)^2) * (a^2+b^2) < η^2) :
    False := by
  have hc : 0 ≤ c := (sq_nonneg x).trans cx
  have h₁ : 0 < 1-e := by linarith
  have h₂ : 0 < 1+e := by linarith
  have nx : (1-e)^2*c ≤ ((1+e)*x)^2 + ((1-e)*y)^2 := by
    have sub : c ≤ x^2+y^2 := by rcases ce with h|h <;> nlinarith
    have aux := mul_le_mul_of_nonneg_left sub (sq_nonneg (1-e))
    linarith only [aux,mul_nonneg he.le (sq_nonneg x)]
  have len : 2*c ≤ a^2+b^2 := by linarith
  have hprod := mul_le_mul nx len (by positivity) (by positivity)
  have bd : 2*(1-e)*c < η := by
    by_contra! bad
    have s := pow_le_pow_left₀ hn.le bad 2
    linarith only [s,hprod,rad]
  have M : mass e x y ≤ 2*c := by
    unfold mass
    linarith only [mul_le_mul_of_nonneg_left cx h₂.le,mul_le_mul_of_nonneg_left cy h₁.le]
  rw [abs_lt] at dif
  have R : e*(a^2+b^2) < 2*e*c+η := by
    rcases cm with h|h <;> rw [h] <;> linarith only [dif]
  have comb : e*(1-η) < 4*e*c + η := by
    linarith only [R,mul_lt_mul_of_pos_left avg he,mul_le_mul_of_nonneg_left M he.le]
  linarith only [mul_lt_mul_of_pos_left comb h₁,mul_lt_mul_of_pos_left bd he,cut]

/-- The inequalities on c express that the largest squared coordinate
of the center equals the smaller squared coordinate of the half diagonal. -/
theorem no_shell_face {e x y a b c η : ℝ} (he : 0 < e) (lt : e < 1)
    (hn : 0 < η) (cut : η*(1+2*e-e^2) ≤ e*(1-e))
    (cx : x^2 ≤ c) (cy : y^2 ≤ c) (ce : c = x^2 ∨ c = y^2)
    (ca : c ≤ a^2) (cb : c ≤ b^2) (cm : c = a^2 ∨ c = b^2)
    (w : |mass e (x+a) (y+b) - 1| < η)
    (v : |mass e (x-a) (y-b) - 1| < η)
    (u : |mass e (x-b) (y+a) - 1| < η)
    (z : |mass e (x+b) (y-a) - 1| < η) : False := by
  obtain ⟨h,j,k⟩ := shell_estimates w v u z
  exact shell_bound he lt hn cut cx cy ce ca cb cm h j k

/-- An ordered two-ray placement would put its common tip beyond
Z on YZ and behind W on WX. The intersection parameter has the wrong sign. -/
theorem no_two_ray_tip {l t u : ℝ} (hl : l ≤ 0) (ht : 1 ≤ t)
    (x : -1 + t*(l+1) = 1 + u*(l-1)) (y : -t = u) : False := by
  subst u
  have v : t*l = 1 := by linarith
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ t) hl))
    (by linarith : 0 < t*l)

/-- In the frame Y=(-1,0), Z=(d,-t), W=(1,0), X=(d,t), this
is the sight-line product at Z, uniformly in the signed offset. -/
theorem acute_view (d t : ℝ) (ht : 0 < t) :
    0 < (d-d)*(-1-d)+(t-(-t))*(0-(-t)) := by
  nlinarith [sq_pos_of_pos ht]

end SquarePeg.SignedMidpoint
end
