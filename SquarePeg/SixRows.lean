import SquarePeg.OrderedAxes

/-! Paired unit circle contacts on the three open arcs DX, XB and BC.
Coordinates are normalized to P = 0, C = 1, D = 1+i and B = i. -/
noncomputable section
namespace SquarePeg.Six
open Set
open scoped unitInterval

def power (z U : ℂ) := ‖z - U‖ ^ 2 - 1

theorem power_cont {A : Type*} [TopologicalSpace A] {Z : A → ℂ} (cz : Continuous Z) (U : ℂ) :
    Continuous (fun p => power (Z p) U) := by
  unfold power
  fun_prop

theorem power_coords (z U : ℂ) :
    power z U = (z.re - U.re)^2 + (z.im - U.im)^2 - 1 := by
  rw [power, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

theorem power_sum_zero_DX (z : ℂ) :
    power z (1+Complex.I) + power z 0 = 0 ↔ z.re^2 + z.im^2 = z.re + z.im := by
  simp [power_coords]
  constructor <;> intro h <;> linarith

theorem power_sum_zero_XB (z : ℂ) :
    power z 1 + power z Complex.I = 0 ↔ z.re^2 + z.im^2 = z.re + z.im := by
  simp [power_coords]
  constructor <;> intro h <;> linarith

theorem power_startDX :
    power (1+Complex.I) (1+Complex.I) < 0 ∧ 0 < power (1+Complex.I) 0 := by
  norm_num [power_coords]

theorem power_endDX {x : ℝ} (hx : x ∈ Ioo 0 1) :
    0 < power (x : ℂ) (1+Complex.I) ∧ power (x : ℂ) 0 < 0 := by
  simp [power_coords]
  constructor <;> (try simp only [abs_lt]) <;> (try constructor) <;> nlinarith [hx.1,hx.2]

theorem power_sumDX {x : ℝ} (hx : x ∈ Ioo 0 1) :
    power (x : ℂ) (1+Complex.I) + power (x : ℂ) 0 < 0 := by
  simp [power_coords]
  nlinarith [hx.1,hx.2]

theorem power_startXB {x : ℝ} (hx : x ∈ Ioo 0 1) :
    power (x : ℂ) 1 < 0 ∧ 0 < power (x : ℂ) Complex.I := by
  simp [power_coords]
  constructor <;> (try simp only [abs_lt]) <;> (try constructor) <;> nlinarith [hx.1,hx.2]

theorem power_sumXB {x : ℝ} (hx : x ∈ Ioo 0 1) :
    power (x : ℂ) 1 + power (x : ℂ) Complex.I < 0 := by
  simp [power_coords]
  nlinarith [hx.1,hx.2]

theorem power_endXB : 0 < power Complex.I 1 ∧ power Complex.I Complex.I < 0 := by
  norm_num [power_coords]

theorem power_startBC : power Complex.I Complex.I < 0 ∧ 0 < power Complex.I 1 :=
  power_endXB.symm

theorem power_endBC : 0 < power 1 Complex.I ∧ power 1 1 < 0 := by
  norm_num [power_coords]

private theorem zero_or_one (a : ℝ) (h : a^2 = a) : a = 0 ∨ a = 1 := by
  have hh : a * (a - 1) = 0 := by linarith
  exact (mul_eq_zero.mp hh).imp_right sub_eq_zero.mp

theorem power_nzDX {z : ℂ} (avoid : z ≠ Complex.I ∧ z ≠ 1) :
    power z (1+Complex.I) ≠ 0 ∨ power z 0 ≠ 0 := by
  by_contra! h
  simp [power_coords] at h
  have eq : z.im = 1 - z.re := by linarith
  rcases zero_or_one z.re (by rw [eq] at h; linarith) with a|a
  · exact avoid.1 (Complex.ext (by simp [a]) (by simp [eq,a]))
  · exact avoid.2 (Complex.ext (by simp [a]) (by simp [eq,a]))

theorem power_nzXB {z : ℂ} (avoid : z ≠ 0 ∧ z ≠ 1+Complex.I) :
    power z 1 ≠ 0 ∨ power z Complex.I ≠ 0 := by
  by_contra! h
  simp [power_coords] at h
  have eq : z.im = z.re := by linarith
  rcases zero_or_one z.re (by rw [eq] at h; linarith) with a|a
  · exact avoid.1 (Complex.ext (by simp [a]) (by simp [eq,a]))
  · exact avoid.2 (Complex.ext (by simp [a]) (by simp [eq,a]))

theorem power_nzBC {z : ℂ} (avoid : z ≠ 0 ∧ z ≠ 1+Complex.I) :
    power z Complex.I ≠ 0 ∨ power z 1 ≠ 0 :=
  (power_nzXB avoid).symm

variable {T : Type*}

def Row (Z : T × I → ℂ) (U V : ℂ) (S : Set (T × I × I)) : Prop :=
  (∀ p ∈ S, 0 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < 1) ∧
  ((∀ p ∈ S, ‖Z (p.1,p.2.1)-V‖ = 1 ∧ ‖Z (p.1,p.2.1)-U‖ < 1 ∧
    ‖Z (p.1,p.2.2)-U‖ = 1 ∧ ‖Z (p.1,p.2.2)-V‖ < 1) ∨
   (∀ p ∈ S, ‖Z (p.1,p.2.1)-U‖ = 1 ∧ 1 < ‖Z (p.1,p.2.1)-V‖ ∧
    ‖Z (p.1,p.2.2)-V‖ = 1 ∧ 1 < ‖Z (p.1,p.2.2)-U‖))

variable {Z : T × I → ℂ} {U V : ℂ} {S : Set (T × I × I)}

theorem Row.distinct (row : Row Z U V S) (p) (hp : p ∈ S) :
    Z (p.1,p.2.1) ≠ Z (p.1,p.2.2) := by
  intro eq
  rcases row.2 with h|h <;> obtain ⟨a,b,c,d⟩ := h p hp <;> rw [eq] at b <;> linarith

theorem Row.unit (row : Row Z U V S) (p) (hp : p ∈ S) :
    (‖Z (p.1,p.2.1)-U‖ = 1 ∧ ‖Z (p.1,p.2.2)-V‖ = 1) ∨
    (‖Z (p.1,p.2.1)-V‖ = 1 ∧ ‖Z (p.1,p.2.2)-U‖ = 1) := by
  rcases row.2 with h|h
  · exact Or.inr ⟨(h p hp).1,(h p hp).2.2.1⟩
  · exact Or.inl ⟨(h p hp).1,(h p hp).2.2.1⟩


theorem power_eq_zero (z U : ℂ) : power z U = 0 ↔ ‖z - U‖ = 1 := by
  unfold power
  constructor <;> intro h <;> nlinarith [norm_nonneg (z - U)]

theorem power_neg (z U : ℂ) : power z U < 0 ↔ ‖z - U‖ < 1 := by
  unfold power
  constructor <;> intro h <;> nlinarith [norm_nonneg (z - U)]

theorem power_pos (z U : ℂ) : 0 < power z U ↔ 1 < ‖z - U‖ := by
  unfold power
  constructor <;> intro h <;> nlinarith [norm_nonneg (z - U)]

variable [MetricSpace T] [CompactSpace T] [ConnectedSpace T]

theorem row_of_power (cz : Continuous Z)
    (start : ∀ t, power (Z (t,0)) U < 0 ∧ 0 < power (Z (t,0)) V)
    (finish : ∀ t, 0 < power (Z (t,1)) U ∧ power (Z (t,1)) V < 0)
    (avoid : ∀ z, power (Z z) U ≠ 0 ∨ power (Z z) V ≠ 0) :
    ∃ S : Set (T × I × I), IsCompact S ∧ IsConnected S ∧ Prod.fst '' S = univ ∧
      Row Z U V S := by
  simpa only [Row, power_eq_zero, power_neg, power_pos] using
    ExtraCircle.ordered_axes (power_cont cz U) (power_cont cz V) start finish avoid

theorem rowDX (cz : Continuous Z) {x : T → ℝ} (hx : ∀ t, x t ∈ Ioo 0 1)
    (start : ∀ t, Z (t,0) = 1 + Complex.I) (finish : ∀ t, Z (t,1) = (x t : ℂ))
    (avoid : ∀ z, Z z ≠ Complex.I ∧ Z z ≠ 1) :
    ∃ S : Set (T × I × I), IsCompact S ∧ IsConnected S ∧ Prod.fst '' S = univ ∧
      Row Z (1 + Complex.I) 0 S := by
  apply row_of_power cz _ _ (fun z => power_nzDX (avoid z))
  · intro t
    rw [start t]
    exact power_startDX
  · intro t
    rw [finish t]
    exact power_endDX (hx t)

theorem rowXB (cz : Continuous Z) {x : T → ℝ} (hx : ∀ t, x t ∈ Ioo 0 1)
    (start : ∀ t, Z (t,0) = (x t : ℂ)) (finish : ∀ t, Z (t,1) = Complex.I)
    (avoid : ∀ z, Z z ≠ 0 ∧ Z z ≠ 1 + Complex.I) :
    ∃ S : Set (T × I × I), IsCompact S ∧ IsConnected S ∧ Prod.fst '' S = univ ∧
      Row Z 1 Complex.I S := by
  apply row_of_power cz _ _ (fun z => power_nzXB (avoid z))
  · intro t
    rw [start t]
    exact power_startXB (hx t)
  · intro t
    rw [finish t]
    exact power_endXB

theorem rowBC (cz : Continuous Z)
    (start : ∀ t, Z (t,0) = Complex.I) (finish : ∀ t, Z (t,1) = 1)
    (avoid : ∀ z, Z z ≠ 0 ∧ Z z ≠ 1 + Complex.I) :
    ∃ S : Set (T × I × I), IsCompact S ∧ IsConnected S ∧ Prod.fst '' S = univ ∧
      Row Z Complex.I 1 S := by
  apply row_of_power cz _ _ (fun z => power_nzBC (avoid z))
  · intro t
    rw [start t]
    exact power_startBC
  · intro t
    rw [finish t]
    exact power_endBC

end SquarePeg.Six
