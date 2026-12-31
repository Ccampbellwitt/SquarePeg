import Mathlib

/-!
Elementary inequalities for a common marker/acute pair on an
outward half-circle.  These are conditional scalar statements;
they do not construct the actual geometric pair or prove contact.
-/

namespace SquarePeg

private theorem halfplane_between_of_sq_le {x y : ℝ}
    (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) :
    -y ≤ x ∧ x ≤ y := by
  constructor
  · by_contra! hneg
    have hp : 0 < (-x-y)*(-x+y) := mul_pos (by linarith) (by linarith)
    nlinarith
  · by_contra! hpos
    have hp : 0 < (x-y)*(x+y) := mul_pos (by linarith) (by linarith)
    nlinarith

/-- The normalized outward half-plane limits the difference of the
two rotating acute-to-marker coordinates. -/
theorem outward_marker_diff_sq {a b u v : ℝ}
    (hab : a+b=1)
    (hnorm : u^2+v^2=a^2+b^2)
    (hhalf : 1≤u+v) :
    (u-v)^2≤(b-a)^2 := by
  have hsq : 1 ≤ (u+v)^2 := by
    have hp : 0 ≤ (u+v-1)*(u+v+1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have habsq : (a+b)^2=1 := by simp [hab]
  nlinarith

/-- Both acute-label choices have leg-dot sign matching b-a,
with possible zero at the complementary orientation. -/
theorem outward_marker_dot_bounds {a b u v : ℝ}
    (hab : a+b=1)
    (hnorm : u^2+v^2=a^2+b^2)
    (hhalf : 1≤u+v) :
    (a≤b → 0≤b*v-a*u ∧ 0≤b*u-a*v) ∧
    (b≤a → b*v-a*u≤0 ∧ b*u-a*v≤0) := by
  have hd := outward_marker_diff_sq hab hnorm hhalf
  have hBV : 2*(b*v-a*u)=(b-a)*(u+v)-(a+b)*(u-v) := by ring
  have hBU : 2*(b*u-a*v)=(b-a)*(u+v)+(a+b)*(u-v) := by ring
  rw [hab, one_mul] at hBV hBU
  constructor
  · intro h
    have hdiff := halfplane_between_of_sq_le (sub_nonneg.mpr h) hd
    have hp : 0≤(b-a)*(u+v-1) :=
      mul_nonneg (sub_nonneg.mpr h) (by linarith)
    constructor <;> nlinarith [hdiff.1, hdiff.2, hp, hBV, hBU]
  · intro h
    have hd' : (u-v)^2≤(a-b)^2 := by nlinarith
    have hdiff := halfplane_between_of_sq_le (sub_nonneg.mpr h) hd'
    have hp : (b-a)*(u+v-1)≤0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by linarith)
    constructor <;> nlinarith [hdiff.1, hdiff.2, hp, hBV, hBU]

/-- At the midpoint, the half-plane bound forces the unique pair of
rotated coordinates. -/
theorem outward_marker_midpoint {a b u v : ℝ}
    (hab : a+b=1)
    (hnorm : u^2+v^2=a^2+b^2)
    (hhalf : 1≤u+v)
    (heq : a=b) : u=a ∧ v=a := by
  have hd := outward_marker_diff_sq hab hnorm hhalf
  have hUV : u=v := by
    have hsq : (u-v)^2≤0 := by simpa [heq] using hd
    have hz : (u-v)*(u-v)=0 := by
      nlinarith [sq_nonneg (u-v)]
    rcases mul_eq_zero.mp hz with h | h <;> linarith
  have hnorm2 : u^2=a^2 := by
    rw [←heq, ←hUV] at hnorm
    linarith
  have hplus : 0<u+a := by linarith
  have hprod : (u-a)*(u+a)=0 := by nlinarith
  have hu : u=a := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact sub_eq_zero.mp h
    · linarith
  exact ⟨hu, by linarith⟩

/-- Under positive complementary fractions, zero leg dot in the B
comparison forces the swapped coordinates (the quarter-turn case). -/
theorem outward_marker_dot_B_zero {a b u v : ℝ}
    (ha : 0<a) (hb : 0<b)
    (hab : a+b=1)
    (hnorm : u^2+v^2=a^2+b^2)
    (hhalf : 1≤u+v)
    (hz : b*v-a*u=0) : u=b ∧ v=a := by
  have habsq : (a+b)^2=1 := by simp [hab]
  have hnormlt : u^2+v^2<1 := by
    nlinarith [mul_pos ha hb]
  have hu : 0<u := by
    by_contra! h
    have hv : 1≤v := by linarith
    have hp : 0≤(v-1)*(v+1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg u]
  have hv : 0<v := by
    by_contra! h
    have hu' : 1≤u := by linarith
    have hp : 0≤(u-1)*(u+1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg v]
  have hD : (b*u+a*v)^2=(a^2+b^2)^2 := by
    calc
      (b*u+a*v)^2 = (b*u+a*v)^2+(b*v-a*u)^2 := by simp [hz]
      _ = (a^2+b^2)*(u^2+v^2) := by ring
      _ = (a^2+b^2)^2 := by rw [hnorm]; ring
  have hplus : 0<b*u+a*v+(a^2+b^2) := by positivity
  have hprod : (b*u+a*v-(a^2+b^2))*(b*u+a*v+(a^2+b^2))=0 := by
    nlinarith only [hD]
  have hdot : b*u+a*v=a^2+b^2 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact sub_eq_zero.mp h
    · linarith
  have hdist : (u-b)^2+(v-a)^2=0 := by nlinarith
  have hu0 : (u-b)*(u-b)=0 := by
    nlinarith [sq_nonneg (u-b), sq_nonneg (v-a)]
  have hv0 : (v-a)*(v-a)=0 := by
    nlinarith [sq_nonneg (u-b), sq_nonneg (v-a)]
  have hu' : u-b=0 := by
    rcases mul_eq_zero.mp hu0 with h | h <;> exact h
  have hv' : v-a=0 := by
    rcases mul_eq_zero.mp hv0 with h | h <;> exact h
  exact ⟨sub_eq_zero.mp hu', sub_eq_zero.mp hv'⟩

/-- The corresponding zero-dot case when the I acute vertex is C. -/
theorem outward_marker_dot_C_zero {a b u v : ℝ}
    (ha : 0<a) (hb : 0<b)
    (hab : a+b=1)
    (hnorm : u^2+v^2=a^2+b^2)
    (hhalf : 1≤u+v)
    (hz : b*u-a*v=0) : u=a ∧ v=b := by
  have hnorm' : v^2+u^2=a^2+b^2 := by linarith
  have hhalf' : 1≤v+u := by linarith
  obtain ⟨hv, hu⟩ :=
    outward_marker_dot_B_zero ha hb hab hnorm' hhalf' hz
  exact ⟨hu,hv⟩

/-- Physical length comparison, without equal-side normalization:
projection onto the outward normal bounds the E side. -/
theorem outward_marker_size_sq {sI sE a b x y : ℝ}
    (hsE : 0≤sE)
    (hhalf : sE≤x+y)
    (hnorm : x^2+y^2=sI^2*(a^2+b^2)) :
    sE^2≤2*sI^2*(a^2+b^2) := by
  have hp : 0≤(x+y-sE)*(x+y+sE) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (x-y)]

end SquarePeg
