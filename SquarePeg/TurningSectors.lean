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

/-- The phase lifts on the top because its jump there vanishes.
Lift the quotient by that phase vertically, then restore the top lift. -/
theorem cylinder {f : B × I → ℝ} (cf : Continuous f)
    {j : Zeros f → ℤ} (cj : Continuous j)
    (top : ∀ z : Zeros f, z.val.2 = 0 → j z = 0) :
    ∃ P : Potential f, ∀ z, P.jump z = j z := by
  apply realize_by cf cj
  intro w ew F c e
  let u : B → B × I := fun b => (b,0)
  have cu : Continuous u := continuous_id.prodMk continuous_const
  let k := fun b => if f (u b) ≤ 0 then 0 else 2*π*w (u b)
  have ck : Continuous k := by
    apply continuous_if_le (cf.comp cu) continuous_const continuousOn_const
      (continuous_const.mul (w.continuous.comp cu)).continuousOn
    intro b hb
    let z : Zeros f := ⟨u b,hb⟩
    have h : w (u b) = (j z : ℝ) := ew z
    change (0:ℝ) = 2*π*w (u b)
    rw [h,top z rfl,Int.cast_zero,mul_zero]
  have ek (b) : Circle.exp (k b) = F (u b) := by
    rw [e]
    unfold k
    split <;> simp
  let G : B × I → Circle := fun x => F x / F (u x.1)
  have cg : Continuous G := c.div' (c.comp (cu.comp continuous_fst))
  obtain ⟨h,H⟩ := height_exists G cg (by intro b; simp [G,u])
  refine ⟨fun x => h x * (2*π) + k x.1,
    (H.cont.mul continuous_const).add (ck.comp continuous_fst),?_⟩
  intro x
  rw [Circle.exp_add,H.reads,ek]
  simp [G]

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

end SquarePeg.TurningSectors
