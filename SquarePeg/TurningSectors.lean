import SquarePeg.NearestWinding
import SquarePeg.JumpWeight
import SquarePeg.ClipPotential

/-! Signed indices of marked fibers and conservation on a cylinder.
The scalar tests may have arbitrary compact sets of zeros. -/

noncomputable section
namespace SquarePeg.TurningSectors
open Set Real LocalDegree NearestWinding
open scoped unitInterval

variable {B X : Type*} [MetricSpace B] [MetricSpace X]

/-- An integral number of turns on a closed side gives a continuous
integer there. Values elsewhere are unused. -/
private theorem on_side {g : X → ℝ} (c : Continuous g) {T : Set X}
    (e : ∀ x ∈ T, Circle.exp (g x * (2*π)) = 1) :
    ∃ n : X → ℤ, ContinuousOn n T ∧ ∀ x ∈ T, g x = n x := by
  classical
  choose a ha using fun x : T => Circle.exp_eq_one.mp (e x x.property)
  let n := fun x => if h : x ∈ T then a ⟨x,h⟩ else 0
  have eq (x) (hx : x ∈ T) : g x = n x := by
    apply mul_right_cancel₀ two_pi_pos.ne'
    simpa only [n,dif_pos hx] using ha ⟨x,hx⟩
  refine ⟨n,continuousOn_iff_continuous_restrict.mpr ?_,eq⟩
  apply Int.isClosedEmbedding_coe_real.toIsEmbedding.continuous_iff.mpr
  exact (c.comp (continuous_subtype_val (p := fun x => x ∈ T))).congr
    fun x => eq x x.property

/-- The phase lifts on the top because its jump there vanishes.
Lift the quotient by that phase vertically, then restore the top lift. -/
theorem cylinder {f : B × I → ℝ} (cf : Continuous f)
    {j : Zeros f → ℤ} (cj : Continuous j)
    (top : ∀ z : Zeros f, z.val.2 = 0 → j z = 0) :
    ∃ P : Potential f, ∀ z, P.jump z = j z := by
  have closed : IsClosed {x | f x = 0} := isClosed_eq cf continuous_const
  obtain ⟨w,hw⟩ := ContinuousMap.exists_restrict_eq closed
    (⟨fun z => (j z : ℝ), Int.isClosedEmbedding_coe_real.continuous.comp cj⟩ :
      C({x | f x = 0},ℝ))
  have ew (z : Zeros f) : w z = (j z : ℝ) := DFunLike.congr_fun hw z
  let F := phase f w
  have glue (x) (e : f x = 0) : 1 = Circle.exp (-(w x * (2*π))) := by
    rw [show w x = (j ⟨x,e⟩ : ℝ) from ew ⟨x,e⟩,Circle.exp_neg,
      Circle.exp_int_mul_two_pi,inv_one]
  have c : Continuous F := continuous_if_le cf continuous_const continuousOn_const
    (Circle.exp.continuous.comp (w.continuous.mul continuous_const).neg).continuousOn glue
  let u : B → B × I := fun b => (b,0)
  have cu : Continuous u := continuous_id.prodMk continuous_const
  let k := fun b => if f (u b) ≤ 0 then 0 else -w (u b)
  have ck : Continuous k := by
    apply continuous_if_le (cf.comp cu) continuous_const continuousOn_const
      (w.continuous.comp cu).neg.continuousOn
    intro b hb
    let z : Zeros f := ⟨u b,hb⟩
    have h : w (u b) = (j z : ℝ) := ew z
    change (0:ℝ) = -w (u b)
    rw [h,top z rfl,Int.cast_zero,neg_zero]
  have ek (b) : Circle.exp (k b * (2*π)) = F (u b) := by
    dsimp only [k,F,phase]
    split <;> simp
  let G : B × I → Circle := fun x => F x / F (u x.1)
  have cg : Continuous G := c.div' (c.comp (cu.comp continuous_fst))
  obtain ⟨h,H⟩ := height_exists G cg (by intro b; simp [G,u])
  let l := fun x : B × I => h x + k x.1
  have cl : Continuous l := H.cont.add (ck.comp continuous_fst)
  have el (x) : Circle.exp (l x * (2*π)) = phase f w x := by
    unfold l
    rw [add_mul,Circle.exp_add,H.reads,ek]
    simp [G,F]
  obtain ⟨a,ca,ea⟩ := on_side (T := {x | f x ≤ 0}) cl (fun x hx =>
    (el x).trans (if_pos hx))
  obtain ⟨b,cb,eb⟩ := on_side (T := {x | 0 ≤ f x}) (cl.add w.continuous) (by
    intro x hx
    simp only [Pi.add_apply,add_mul,Circle.exp_add,el]
    have hneg : phase f w x = Circle.exp (-(w x * (2*π))) := by
      unfold phase
      split
      · exact glue x (le_antisymm (by assumption) hx)
      rfl
    rw [hneg,Circle.exp_neg,inv_mul_cancel])
  refine ⟨⟨fun x => -a x,fun x => -b x,ca.neg,cb.neg⟩,?_⟩
  intro z
  have he := eb z z.property.ge
  change l z + w z = (b z : ℝ) at he
  rw [ea z z.property.le,ew] at he
  change -a z - -b z = j z
  suffices ht : ((-a z - -b z : ℤ) : ℝ) = (j z : ℝ) by exact_mod_cast ht
  rw [Int.cast_sub,Int.cast_neg,Int.cast_neg]
  linarith

/-- Interval degree in increasing path order. The clopen selection is
encoded in the integer jump on the zero locus. -/
def test {f : X → ℝ} (cf : Continuous f) {j : Zeros f → ℤ} (cj : Continuous j)
    {p : I → X} (cp : Continuous p) : Test (f ∘ p) where
  cont := cf.comp cp
  lifts := convex_liftable (convex_Icc (0:ℝ) 1) 0
  j z := j ⟨p z,z.property⟩
  cj := by
    let a : Zeros (f ∘ p) → Zeros f := fun z => ⟨p z,z.property⟩
    have ca : Continuous a := (cp.comp continuous_subtype_val).subtype_mk _
    exact cj.comp ca
  p := 0
  q := 1

def degree {f : X → ℝ} (cf : Continuous f) {j : Zeros f → ℤ} (cj : Continuous j)
    {p : I → X} (cp : Continuous p) : ℤ :=
  (test cf cj cp).weight.val univ

theorem degree_eq {f : X → ℝ} (cf : Continuous f) {j : Zeros f → ℤ}
    (cj : Continuous j) {p : I → X} (cp : Continuous p)
    (P : Potential f) (e : ∀ z, P.jump z = j z) :
    degree cf cj cp = P.index (p 0) (p 1) :=
  (test cf cj cp).total (P.pull p cp) (fun z => e ⟨p z,z.property⟩)

/-- Constant multiplicity recovers the signed change of side, including
an interval of tangencies. -/
theorem degree_constant {f : X → ℝ} (cf : Continuous f) {j : Zeros f → ℤ}
    (cj : Continuous j) {p : I → X} (cp : Continuous p) (m : ℤ)
    (same : ∀ t, ∀ h : f (p t) = 0, j ⟨p t,h⟩ = m) :
    degree cf cj cp = (if f (p 1) ≤ 0 then 0 else m) -
      (if f (p 0) ≤ 0 then 0 else m) := by
  let P : Potential (f ∘ p) :=
    ⟨fun _ => 0,fun _ => -m,continuousOn_const,continuousOn_const⟩
  have e (z : Zeros (f ∘ p)) : P.jump z = (test cf cj cp).j z := by
    change (0:ℤ) - -m = j ⟨p z,z.property⟩
    rw [same]
    simp
  unfold degree
  rw [(test cf cj cp).total P e]
  change (if f (p 0) ≤ 0 then (0:ℤ) else -m) -
    (if f (p 1) ≤ 0 then 0 else -m) = _
  split <;> split <;> omega

def fiber (b : B) (t : I) := (b,t)

theorem fiber_cont (b : B) : Continuous (fiber b) := continuous_const.prodMk continuous_id

/-- The signed multiplicity is continuous even over disconnected bases.
Only the charged zeros must miss the two endpoint faces. -/
theorem fiber_degree {f : B × I → ℝ} (cf : Continuous f)
    {j : Zeros f → ℤ} (cj : Continuous j)
    (ends : ∀ z : Zeros f, z.val.2 = 0 ∨ z.val.2 = 1 → j z = 0) :
    Continuous (fun b => degree cf cj (fiber_cont b)) := by
  obtain ⟨P,e⟩ := cylinder cf cj (fun z h => ends z (.inl h))
  have c (t : I) (ht : t = 0 ∨ t = 1) :
      Continuous (fun b : B => P.value (b,t)) := by
    let p : B → B × I := fun b => (b,t)
    have cp : Continuous p := continuous_id.prodMk continuous_const
    apply (P.pull p cp).continuous_value (cf.comp cp)
    intro z
    exact (e ⟨p z,z.property⟩).trans (ends _ ht)
  apply ((c 0 (.inl rfl)).sub (c 1 (.inr rfl))).congr
  intro b
  exact (degree_eq cf cj (fiber_cont b) P e).symm

/-- For a clopen part of the marked roots, use its indicator, preserving
the signs of the crossings instead of counting the projected roots. -/
theorem marked_degree {f : B × I → ℝ} (cf : Continuous f)
    {U : Set (Zeros f)} (cl : IsClopen U)
    (ends : ∀ z ∈ U, z.val.2 ≠ 0 ∧ z.val.2 ≠ 1) :
    Continuous (fun b => degree cf
      (cl.continuous_indicator (continuous_const (y := (1:ℤ)))) (fiber_cont b)) := by
  apply fiber_degree
  intro z hz
  apply indicator_of_notMem
  intro h
  exact hz.elim (ends z h).1 (ends z h).2

/-- A finite chain may follow any curved lower boundary. Insert arbitrary
extra edges to include clear connecting pieces between isolators. -/
theorem closed_row {f : B × I → ℝ} (cf : Continuous f)
    {j : Zeros f → ℤ} (cj : Continuous j)
    (top : ∀ z : Zeros f, z.val.2 = 0 → j z = 0)
    (n : ℕ) (v : ℕ → B × I) (p : ℕ → I → B × I)
    (cp : ∀ i, Continuous (p i)) (start : ∀ i < n, p i 0 = v i)
    (stop : ∀ i < n, p i 1 = v (i+1)) (close : v n = v 0) :
    ∑ i ∈ Finset.range n, degree cf cj (cp i) = 0 := by
  obtain ⟨P,e⟩ := cylinder cf cj top
  calc
    _ = ∑ i ∈ Finset.range n, (P.value (v i) - P.value (v (i+1))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [degree_eq cf cj (cp i) P e, start i h, stop i h]
      rfl
    _ = 0 := by rw [Finset.sum_range_sub',close,sub_self]

/-- Moving a row, including deforming one gap cutoff to another, preserves
its degree provided no charged hit passes through either end. -/
theorem move_cutoff {f : X → ℝ} (cf : Continuous f)
    {j : Zeros f → ℤ} (cj : Continuous j)
    {g : I × I → X} (cg : Continuous g)
    (ends : ∀ x, ∀ e : f (g x) = 0, x.2 = 0 ∨ x.2 = 1 → j ⟨g x,e⟩ = 0) :
    degree cf cj (cg.comp (fiber_cont (0:I))) =
      degree cf cj (cg.comp (fiber_cont (1:I))) := by
  let a : Zeros (f ∘ g) → Zeros f := fun z => ⟨g z,z.property⟩
  have ca : Continuous a := (cg.comp continuous_subtype_val).subtype_mk _
  have c := fiber_degree (cf.comp cg) (cj.comp ca)
    (fun z hz => ends z z.property hz)
  exact isPreconnected_univ.constant c.continuousOn
    (mem_univ (0:I)) (mem_univ (1:I))

/-- One finite sum of signed terms. The multiplicity need be constant
only at the zeros in each isolator, never on the whole annulus. -/
theorem row_balance {f : B × I → ℝ} (cf : Continuous f)
    {j : Zeros f → ℤ} (cj : Continuous j)
    (top : ∀ z : Zeros f, z.val.2 = 0 → j z = 0)
    (n : ℕ) (v : ℕ → B × I) (p : ℕ → I → B × I)
    (cp : ∀ i, Continuous (p i)) (start : ∀ i < n, p i 0 = v i)
    (stop : ∀ i < n, p i 1 = v (i+1)) (close : v n = v 0)
    (m : ℕ → ℤ) (same : ∀ i < n, ∀ t, ∀ h : f (p i t) = 0, j ⟨p i t,h⟩ = m i) :
    ∑ i ∈ Finset.range n, ((if f (v (i+1)) ≤ 0 then 0 else m i) -
      (if f (v i) ≤ 0 then 0 else m i)) = 0 := by
  refine Eq.trans ?_ (closed_row cf cj top n v p cp start stop close)
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [degree_constant cf cj (cp i) (m i) (same i h), start i h, stop i h]

/-- Build the product jump from two annular readings on the probe zero
set. Top hits are allowed provided the diagonal reads zero. -/
theorem probe_conservation {f : B × I → ℝ} (cf : Continuous f)
    {F G : X × I → Circle} {h k : X × I → ℝ}
    (D : Height F h) (S : Height G k)
    {a b : Zeros f → X × I} (ca : Continuous a) (cb : Continuous b)
    (da : ∀ z, F (a z) = 1) (sb : ∀ z, G (b z) = 1)
    (top : ∀ z : Zeros f, z.val.2 = 0 → h (a z) = 0) :
    ∃ j : Zeros f → ℤ, ∃ cj : Continuous j,
      (∀ z, (j z : ℝ) = h (a z) * (h (a z) - k (b z))) ∧
      ∀ (n : ℕ) (v : ℕ → B × I) (p : ℕ → I → B × I)
        (cp : ∀ i, Continuous (p i)), (∀ i < n, p i 0 = v i) →
        (∀ i < n, p i 1 = v (i+1)) → v n = v 0 →
        ∑ i ∈ Finset.range n, degree cf cj (cp i) = 0 := by
  choose d ed using fun z => D.integer (a z) (da z)
  choose s es using fun z => S.integer (b z) (sb z)
  let j := fun z => d z * (d z - s z)
  have eq (z) : (j z : ℝ) = h (a z) * (h (a z) - k (b z)) := by
    rw [ed,es]
    simp only [j,Int.cast_mul,Int.cast_sub]
  have cj : Continuous j := by
    apply Int.isClosedEmbedding_coe_real.toIsEmbedding.continuous_iff.mpr
    exact ((D.cont.comp ca).mul ((D.cont.comp ca).sub (S.cont.comp cb))).congr
      fun z => (eq z).symm
  refine ⟨j,cj,eq,closed_row cf cj ?_⟩
  intro z hz
  have h0 : (j z : ℝ) = 0 := by rw [eq,top z hz,zero_mul]
  exact_mod_cast h0

/-- Finite-scale estimates at the 45 degree threshold. Here p and v are
the coordinates of the nearest mark. e bounds penetration at the endpoints. -/
theorem acute_penetration {p v a b e y : ℝ}
    (small : 3*e < p+v) (upper : p-v-e ≤ b-a)
    (lower : v+y ≤ e) (turn : 2*y = b-a ∨ y = b-a)
    (margin : 2*e < p) : False := by
  rcases turn with h | h <;> linarith

theorem right_penetration {p v a b e : ℝ}
    (upper : p-v-e ≤ b-a) (lower : v-a ≤ e) :
    p-e ≤ v+b-a ∧ p+v-2*e ≤ (p+a+b)-(v+b-a) := by
  constructor <;> linarith

theorem radial_clearance {p a b : ℝ} (v : 0 ≤ p) (x : 0 ≤ a)
    (y : 0 ≤ b) (side : a^2+b^2 = 1) :
    (p+a)^2+b^2 < (p+a+b)^2+(b-a)^2 ∧
    (p+b)^2+a^2 < (p+a+b)^2+(b-a)^2 ∧
    p^2 < (p+a+b)^2+(b-a)^2 := by
  refine ⟨?_,?_,?_⟩ <;> nlinarith [mul_nonneg v x,mul_nonneg v y]

/-- In radial order r < t < u the detour forced by winding is too long.
The two observations are the acute base vertex and the fourth corner. -/
theorem axis_detour {r t u s a b : ℝ}
    (span : u-r ≤ s)
    (left : a < (1 + Real.sqrt 2)*(t-r))
    (right : b < (1 + Real.sqrt 2)*(u-t))
    (detour : (1 + Real.sqrt 2)*s ≤ a+b) : False := by
  have pos : 0 < 1 + Real.sqrt 2 := by positivity
  linarith only [left,right,detour,mul_le_mul_of_nonneg_left span pos.le]

/-- If an observer is on the open ray opposite the angle bisector,
both endpoint distances increase. Use vectors based at the vertex. -/
theorem away_ray {u v : ℂ} (back : u.re*v.re + u.im*v.im < 0) :
    ‖u‖^2 < ‖u-v‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  nlinarith [sq_nonneg v.re,sq_nonneg v.im]

/-- The four radii of a square cannot have successive gaps that
strictly dominate the corresponding lengths divided by 1 + √2. -/
theorem axis_square {r t u v s a b c : ℝ} (side : 0 < s)
    (ab : a < (1 + Real.sqrt 2)*(t-r))
    (bc : b < (1 + Real.sqrt 2)*(u-t))
    (cd : c < (1 + Real.sqrt 2)*(v-u))
    (order : (v-r ≤ Real.sqrt 2*s ∧ (2+Real.sqrt 2)*s ≤ a+b+c) ∨
      (v-r ≤ s ∧ 3*s ≤ a+b+c)) : False := by
  have pos : 0 < 1 + Real.sqrt 2 := by positivity
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rcases order with ⟨gap,length⟩ | ⟨gap,length⟩
  · have h2 : Real.sqrt 2 ^ 2 * s = 2*s := by rw [h]
    linarith only [ab,bc,cd,length,mul_le_mul_of_nonneg_left gap pos.le,
      h2]
  · have lt : Real.sqrt 2 < 2 := by nlinarith
    linarith only [ab,bc,cd,length,mul_le_mul_of_nonneg_left gap pos.le,
      mul_lt_mul_of_pos_right lt side]

end SquarePeg.TurningSectors
