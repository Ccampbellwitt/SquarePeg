import SquarePeg.SpiralSupportWall

/-! # Lifted angle and forced change in radius
The degree, interior lift and loop windings are separate geometric inputs.
Angles are measured in degrees. -/
noncomputable section
namespace SquarePeg.LiftedRise
open Set Real

def K : ℝ := 1 + Real.sqrt 2

theorem K_pos : 0 < K := by unfold K; positivity

theorem K_sq : K^2 = 2*K+1 := by
  unfold K
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem common_lift {X : Type*} [TopologicalSpace X] {S : Set X}
    (conn : IsPreconnected S) {u : X → ℝ} (cu : ContinuousOn u S)
    {p : X} (hp : p ∈ S) (start : u p = 0)
    (period : ∀ x ∈ S, u x = 0 ∨ 360 ≤ |u x|) :
    ∀ x ∈ S, u x = 0 := by
  intro x hx
  rcases period x hx with he | he
  · exact he
  have a : |u p| = 0 := by simp [start]
  obtain ⟨y,hy,e⟩ := conn.intermediate_value hp hx cu.abs
    (show (180 : ℝ) ∈ Icc |u p| |u x| from ⟨by linarith, by linarith⟩)
  change |u y| = 180 at e
  rcases period y hy with h | h
  · simp [h] at e
  · linarith

theorem lift_drop {b q t : ℝ} (cut : t ≤ 180)
    (h : q = b-315+t) : q ≤ b-135 := by linarith

theorem minimum_exit {b q m t : ℝ} (base : b ≤ m+135)
    (inside : m < q) (cut : t ≤ 180) (h : q = b-315+t) : False := by
  linarith [lift_drop cut h]

theorem no_collision {b q t : ℝ}
    (near : |q-b| < 135) (cut : t ≤ 180) (h : q = b-315+t) : False := by
  rw [abs_lt] at near
  linarith [lift_drop cut h]

theorem predicted {A B C Q : ℂ}
    (tri : C-A = Complex.I*(B-A)) (corner : Q = B+(C-A)) :
    2*A = (1-Complex.I)*B + (1+Complex.I)*C ∧
    2*Q = (1+Complex.I)*B + (1-Complex.I)*C := by
  have hi : Complex.I^2 = -1 := Complex.I_sq
  constructor
  · linear_combination -(1+Complex.I)*tri + (A-B)*hi
  · linear_combination 2*corner + (1+Complex.I)*tri - (A-B)*hi

theorem negative_quarter {A B C Q : ℂ} {s : ℝ}
    (tri : C-A = Complex.I*(B-A)) (corner : Q = B+(C-A))
    (face : C = -Complex.I*s*B) :
    2*A = (1+s:ℂ)*(1-Complex.I)*B ∧ 2*Q = (1-s:ℂ)*(1+Complex.I)*B := by
  obtain ⟨a,q⟩ := predicted tri corner
  have hi : Complex.I^2 = -1 := Complex.I_sq
  rw [face] at a q
  constructor
  · linear_combination a - (s:ℂ)*B*hi
  · linear_combination q + (s:ℂ)*B*hi

theorem face_norms {A B C Q : ℂ} {s : ℝ} (ps : 0 < s)
    (tri : C-A = Complex.I*(B-A)) (corner : Q = B+(C-A))
    (face : C = -Complex.I*s*B) :
    Real.sqrt 2 * ‖A‖ = (1+s)*‖B‖ ∧ Real.sqrt 2 * ‖Q‖ = |1-s| *‖B‖ := by
  obtain ⟨a,q⟩ := negative_quarter tri corner face
  have minus : ‖(1:ℂ)-Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def]; simp [Complex.normSq_apply]; norm_num
  have plus : ‖(1:ℂ)+Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def]; simp [Complex.normSq_apply]; norm_num
  have h := congrArg (fun z : ℂ => ‖z‖) a
  have j := congrArg (fun z : ℂ => ‖z‖) q
  simp only [norm_mul, Complex.norm_ofNat, minus, plus] at h j
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < 1+s)] at h
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at j
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  constructor
  · linear_combination (Real.sqrt 2/2)*h + ((1+s)*‖B‖/2)*sq
  · linear_combination (Real.sqrt 2/2)*j + (|1-s| *‖B‖/2)*sq

theorem small_face {b c a x : ℝ} (e : Real.sqrt 2*a = b+c)
    (hit : Real.sqrt 2*x < b-c) : K*c < a ∨ K*x < a := by
  by_cases h : K*c < a
  · exact Or.inl h
  right
  have p := mul_lt_mul_of_pos_left hit K_pos
  have l := le_of_not_gt h
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold K at *
  apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg 2)
  linarith [congrArg (fun z : ℝ => Real.sqrt 2*z) e, congrArg (fun z : ℝ => z*a) sq]

theorem large_face {b c a x : ℝ} (e : Real.sqrt 2*a = b+c)
    (hit : Real.sqrt 2*x < c-b) : (K*b < c ∨ K*x < c) ∧ (K*b < a ∨ K*x < a) := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have eq : (Real.sqrt 2)^2 * b = 2*b := by rw [sq]
  have p := mul_lt_mul_of_pos_left hit K_pos
  have nn := Real.sqrt_nonneg 2
  unfold K at *
  by_cases h : (1+Real.sqrt 2)*b < c
  · refine ⟨Or.inl h,Or.inl ?_⟩
    apply lt_of_mul_lt_mul_left _ nn
    linarith
  have l := le_of_not_gt h
  refine ⟨Or.inr ?_,Or.inr ?_⟩
  · apply lt_of_mul_lt_mul_left _ nn
    linarith
  · apply lt_of_mul_lt_mul_left _ nn
    linarith [mul_le_mul_of_nonneg_left l nn]

theorem rise_either_arc {b c a x q : ℝ} (size : Real.sqrt 2*a = b+c)
    (other : Real.sqrt 2*q = |b-c|) (inside : x < q) :
    ((K*c < a ∨ K*x < a) ∨ (K*b < c ∨ K*x < c)) ∧
    ((K*c < a ∨ K*x < a) ∨ K*b < a) := by
  have e := mul_lt_mul_of_pos_left inside (Real.sqrt_pos_of_pos (show (0:ℝ) < 2 by norm_num))
  rw [other] at e
  rcases le_total c b with h|h
  · rw [abs_of_nonneg (by linarith : 0 ≤ b-c)] at e
    exact ⟨Or.inl (small_face size e),Or.inl (small_face size e)⟩
  rw [abs_of_nonpos (by linarith : b-c ≤ 0)] at e
  obtain ⟨u,v⟩ := large_face size (show Real.sqrt 2*x < c-b by linarith)
  exact ⟨Or.inr u,by tauto⟩

theorem pivot_exit {A B C Q : ℂ} (tri : C-A = Complex.I*(B-A))
    (corner : Q = B+(C-A)) (pivot : A = 0) :
    C = Complex.I*B ∧ Q = (1+Complex.I)*B ∧ ‖C‖ = ‖B‖ := by
  subst A
  simp only [sub_zero] at tri corner
  rw [corner,tri]
  simp [add_mul]

theorem forced_rise {A B C Q X : ℂ} {s : ℝ} (ps : 0 < s)
    (tri : C-A = Complex.I*(B-A)) (corner : Q = B+(C-A))
    (face : C = -Complex.I*s*B) (hit : ‖X‖ < ‖Q‖) :
    ((K*‖C‖ < ‖A‖ ∨ K*‖X‖ < ‖A‖) ∨ (K*‖B‖ < ‖C‖ ∨ K*‖X‖ < ‖C‖)) ∧
    ((K*‖C‖ < ‖A‖ ∨ K*‖X‖ < ‖A‖) ∨ K*‖B‖ < ‖A‖) := by
  obtain ⟨ha,hq⟩ := face_norms ps tri corner face
  have hc : ‖C‖ = s*‖B‖ := by
    rw [face,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos ps]
  apply rise_either_arc _ _ hit
  · rw [ha,hc,add_mul,one_mul]
  · rw [hq,hc,show ‖B‖-s*‖B‖ = (1-s)*‖B‖ by ring,abs_mul,abs_of_nonneg (norm_nonneg B)]

theorem positive_quarter {A B C Q : ℂ} {s : ℝ}
    (tri : C-A = Complex.I*(B-A)) (corner : Q = B+(C-A))
    (face : C = Complex.I*s*B) :
    2*A = (1-s:ℂ)*(1-Complex.I)*B ∧ 2*Q = (1+s:ℂ)*(1+Complex.I)*B := by
  have w : C = -Complex.I*↑(-s)*B := by rw [face,Complex.ofReal_neg]; ring
  simpa using negative_quarter tri corner w

theorem quarter_excess {s r : ℝ} (h : s = 1+Real.sqrt 2*r) (hr : 0 < r) :
    1 < s ∧ (s ≤ K → r ≤ 1) := by
  have p := Real.sqrt_pos_of_pos (show (0:ℝ) < 2 by norm_num)
  refine ⟨by nlinarith,?_⟩
  unfold K
  intro e
  apply le_of_mul_le_mul_left _ p
  linarith

theorem quarter_deficit {s r : ℝ} (h : s = 1-Real.sqrt 2*r) (hr : 0 < r) :
    s < 1 := by nlinarith [Real.sqrt_pos_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem level_before_cut {X : Type*} [TopologicalSpace X] {S : Set X}
    (conn : IsPreconnected S) (f : X → ℝ) (cf : ContinuousOn f S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) {u : ℝ}
    (lo : f x ≤ u) (hi : u < f y) : ∃ z ∈ S, f z = u :=
  conn.intermediate_value hx hy cf ⟨lo,hi.le⟩

theorem two_levels {X : Type*} [TopologicalSpace X] {S : Set X}
    (conn : IsPreconnected S) (f : X → ℝ) (cf : ContinuousOn f S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) {n : ℝ}
    (lo : f x ≤ 135+360*n) (hi : 315+360*n < f y) :
    (∃ z ∈ S, f z = 135+360*n) ∧ (∃ z ∈ S, f z = 315+360*n) := by
  exact ⟨level_before_cut conn f cf hx hy lo (by linarith),
    level_before_cut conn f cf hx hy (by linarith) hi⟩

theorem perpendicular_rise {A B C Q X : ℂ} {s : ℝ}
    (ps : 0 < s) (pb : 0 < ‖B‖)
    (tri : C-A = Complex.I*(B-A)) (corner : Q = B+(C-A))
    (face : C = -Complex.I*s*B) (hit : ‖X‖ < ‖Q‖) :
    ‖X‖ < ‖A‖ := by
  obtain ⟨ha,hq⟩ := face_norms ps tri corner face
  have gap : |1-s| < 1+s := by rw [abs_lt]; constructor <;> linarith
  apply hit.trans
  apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg 2)
  rw [ha,hq]
  exact mul_lt_mul_of_pos_right gap pb

theorem rise_step (r : ℕ → ℝ) (n : ℕ) (gain : r 0 < r n) :
    ∃ k < n, r k < r (k+1) := by
  induction n with
  | zero => exact False.elim (lt_irrefl _ gain)
  | succ n ih =>
    by_cases h : r n < r (n+1)
    · exact ⟨n, Nat.lt_succ_self n, h⟩
    obtain ⟨k, l, u⟩ := ih (lt_of_lt_of_le gain (le_of_not_gt h))
    exact ⟨k, Nat.lt_succ_of_lt l, u⟩

theorem high_start {b q m x : ℝ}
    (inside : m < q) (turn : (q = b-315 ∧ x = b+45) ∨ (q = b-135 ∧ x = b+225)) :
    m+315 < x := by
  rcases turn with ⟨u,v⟩ | ⟨u,v⟩ <;> linarith

end SquarePeg.LiftedRise
