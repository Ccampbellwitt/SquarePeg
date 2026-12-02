import SquarePeg.FilteredBarcode

namespace SquarePeg

/-! Abstract algebra and scalar estimates for the endpoint-exchange quotient.
No Floer compactness, transversality, or Jordan-curve noncollapse is asserted. -/

/-- Block-square cancellation implies the quotient differential squares to zero. -/
theorem quotient_differential_sq {C : Type*} [AddCommGroup C]
    (U V : C →+ C) (x : C)
    (h1 : U (U x) + V (V x) = 0)
    (h2 : U (V x) + V (U x) = 0) :
    U (U x + V x) + V (U x + V x) = 0 := by
  simp only [map_add]
  calc
    U (U x) + U (V x) + (V (U x) + V (V x)) =
        (U (U x) + V (V x)) + (U (V x) + V (U x)) := by abel
    _ = 0 := by rw [h1, h2, add_zero]

/-- The connecting map of the double-cover extension is induced by V. -/
theorem quotient_connecting_lift {C : Type*} [AddCommGroup C]
    (U V : C →+ C) (x : C)
    (hcycle : U x + V x = 0) (hchar : V x + V x = 0) :
    (U x, V x) = (V x, V x) := by
  have he : U x = V x := by
    calc
      U x = U x + (V x + V x) := by rw [hchar, add_zero]
      _ = (U x + V x) + V x := by abel
      _ = V x := by rw [hcycle, zero_add]
  rw [he]

/-- A change of lift changes the connecting operator by a boundary on cycles. -/
theorem quotient_relabel_cycle {C : Type*} [AddCommGroup C]
    (D V S : C →+ C) (x : C) (hx : D x = 0) :
    V x + D (S x) + S (D x) = V x + D (S x) := by
  rw [hx, map_zero, add_zero]

/-- The signed version of the homotopy elimination identity.
In characteristic two subtraction is addition. -/
theorem quotient_homotopy_elimination {C : Type*} [AddCommGroup C]
    (D V P h : C →+ C)
    (hh : ∀ x, D (h x) + h (D x) = x - P x)
    (hV : ∀ x, D (V x) = V (D x))
    (hDP : ∀ x, D (P x) = 0)
    (hPD : ∀ x, P (D x) = 0)
    (x : C) :
    D (h (V x) + P (V (h x))) +
        (h (V (D x)) + P (V (h (D x)))) = V x - P (V (P x)) := by
  have hfirst : D (h (V x)) + h (V (D x)) = V x - P (V x) := by
    rw [← hV x]
    exact hh (V x)
  have hz : P (V (D (h x))) = 0 := by
    rw [← hV (h x), hPD]
  have hsecond : P (V (h (D x))) = P (V x) - P (V (P x)) := by
    calc
      P (V (h (D x))) = P (V (D (h x))) + P (V (h (D x))) := by
        rw [hz, zero_add]
      _ = P (V (D (h x) + h (D x))) := by rw [map_add, map_add]
      _ = P (V x) - P (V (P x)) := by rw [hh, map_sub, map_sub]
  calc
    _ = (D (h (V x)) + h (V (D x))) + P (V (h (D x))) := by
      rw [map_add, hDP, add_zero]
      abel
    _ = V x - P (V (P x)) := by rw [hfirst, hsecond]; abel

/-- The triangular coordinate change is an involution in characteristic two. -/
theorem quotient_shear_involution {C : Type*} [AddCommGroup C]
    (K : C →+ C) (x y : C) (hc : K x + K x = 0) :
    (x, (y + K x) + K x) = (x, y) := by
  rw [add_assoc, hc, add_zero]

/-- The labels of a closed walk are unchanged by a vertex gauge change. -/
theorem quotient_triangle_gauge {C : Type*} [AddCommGroup C]
    (a b c s t u : C) (hs : s+s=0) (ht : t+t=0) (hu : u+u=0) :
    (a+s+t)+(b+t+u)+(c+u+s)=a+b+c := by
  calc
    _ = (a+b+c)+(s+s)+(t+t)+(u+u) := by abel
    _ = a+b+c := by rw [hs, ht, hu]; simp

theorem quotient_gap_lower (q1 q2 e : ℝ) (h : q1 ≤ q2-e) :
    e ≤ q2-q1 := by linarith

theorem quotient_gap_depth (q1 q2 beta : ℝ)
    (h : q2 ≤ q1+beta) : q2-q1 ≤ beta := by linarith

theorem quotient_fill_residual (s beta e x v b : ℝ)
    (hx : x ≤ s+beta) (hv : v ≤ x-e) (hb : b ≤ s) (hbe : beta ≤ e) :
    max b v ≤ s := by
  exact max_le hb (by linarith)

theorem quotient_fill_upper (s g e beta q1 q2 : ℝ)
    (h1 : q1 ≤ s) (hg : q2=q1+g) (hb : beta ≤ e) :
    q2 ≤ s+g ∧ q2-e+beta ≤ s+g := by
  exact ⟨by linarith, by linarith⟩

theorem quotient_depth_exact (beta g : ℝ)
    (hl : g ≤ beta) (hu : beta ≤ g) : beta=g := le_antisymm hu hl

theorem quotient_length_budget (LC LQ q1 q2 : ℝ)
    (h : LC=LQ+LQ+(q2-q1)) : LC=2*LQ+(q2-q1) := by linarith

theorem quotient_shear_shift (beta e x y : ℝ)
    (h : y ≤ x+beta-e) :
    y ≤ x+max 0 (beta-e) := by
  linarith only [h, le_max_right 0 (beta-e)]

theorem quotient_depth_error (beta g b delta : ℝ)
    (h1 : b ≤ max beta g+2*delta)
    (h2 : max beta g ≤ b+2*delta) :
    |b-max beta g| ≤ 2*delta := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem quotient_monodromy_window (q1 q2 source target : ℝ)
    (hs : q1 ≤ source ∧ source ≤ q2)
    (ht : q1 ≤ target ∧ target ≤ q2)
    (hd : target ≤ source) :
    0 ≤ source-target ∧ source-target ≤ q2-q1 := by
  exact ⟨by linarith, by linarith [hs.2, ht.1]⟩

theorem quotient_period_cancel (A : ℝ) :
    A-(A/(2*Real.pi))*(2*Real.pi)=0 := by
  field_simp [ne_of_gt Real.pi_pos] <;> ring

theorem quotient_boundary_period_cancel (A : ℝ) :
    2*A-(A/Real.pi)*(2*Real.pi)=0 := by
  field_simp [ne_of_gt Real.pi_pos] <;> ring

theorem quotient_reeb_limit (A eps : ℝ) (he : 0 ≤ eps) :
    A/2-Real.pi*eps/4 ≤ A/2 := by
  have h := mul_nonneg Real.pi_pos.le he
  linarith

theorem quotient_collar_energy (eps delta : ℝ)
    (he : 0 ≤ eps) (hd : eps ≤ delta) :
    0 ≤ Real.pi*(delta-eps)/4 ∧ Real.pi*(delta-eps)/4 ≤ Real.pi*delta/4 := by
  constructor
  · exact div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hd)) (by norm_num)
  · have h := mul_nonneg Real.pi_pos.le he
    linarith

/-- A positive integer multiplicity has at least one area unit of defect. -/
theorem quotient_defect_quantum (A : ℝ) (n : ℕ)
    (hA : 0 < A) (hn : 0 < n) : A ≤ A*(n:ℝ) := by
  have hnat : 1 ≤ n := by omega
  have hreal : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnat
  simpa using mul_le_mul_of_nonneg_left hreal hA.le

theorem quotient_defect_exclusion (A d : ℝ) (n : ℕ)
    (hA : 0 < A) (hd : d=A*(n:ℝ)) (hsmall : d < A) : n=0 := by
  by_contra hn
  have hp : 0 < n := by omega
  have h := quotient_defect_quantum A n hA hp
  linarith

theorem quotient_defect_budget (A E action : ℝ) (n : ℕ)
    (hA : 0 < A) (hE : E ≤ action)
    (hid : E=action+A*(n:ℝ)) : n=0 := by
  apply quotient_defect_exclusion A (E-action) n hA
  · linarith only [hid]
  · linarith

theorem quotient_break_angle_gap (theta dm dp : ℝ) (km kp : ℤ)
    (hm : dm=-theta+(km:ℝ)*Real.pi)
    (hp : dp=-theta+(kp:ℝ)*Real.pi)
    (hk : km < kp) : Real.pi ≤ dp-dm := by
  have hi : km+1 ≤ kp := by omega
  have hr : (km:ℝ)+1 ≤ (kp:ℝ) := by exact_mod_cast hi
  have hh := mul_le_mul_of_nonneg_right hr Real.pi_pos.le
  linarith only [hm, hp, hh]

theorem quotient_neck_separation (mu h P mismatch : ℝ)
    (hh : 0 < h) (hm : mu ≤ mismatch) (hd : mismatch ≤ 11*P/h) :
    mu*h/11 ≤ P := by
  have ht : mu*h ≤ 11*P := (le_div_iff₀ hh).1 (le_trans hm hd)
  linarith

theorem quotient_square_neck_separation (h P mismatch : ℝ)
    (hh : 0 < h) (hm : Real.pi/2 ≤ mismatch)
    (hd : mismatch ≤ 11*P/h) : Real.pi*h/22 ≤ P := by
  have ht := quotient_neck_separation (Real.pi/2) h P mismatch hh hm hd
  linarith

end SquarePeg
