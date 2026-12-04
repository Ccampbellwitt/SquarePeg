import SquarePeg.SignedCompletionConformal

open scoped BigOperators

namespace SquarePeg

/-! Exact planar algebra and finite-sum support for weighted continuation,
radial exclusion, and oriented three-vertex square area budgets.
Topology, relative degree, and polygonal graph hypotheses are documented
in the accompanying research note, not mechanized here. -/

def contactDet (x y : ℝ × ℝ) : ℝ := x.1*y.2-x.2*y.1

noncomputable def contactC (a b : ℝ × ℝ) : ℝ × ℝ :=
  ((a.1+b.1-b.2+a.2)/2, (a.2+b.2+b.1-a.1)/2)

noncomputable def contactD (a b : ℝ × ℝ) : ℝ × ℝ :=
  ((a.1+b.1+b.2-a.2)/2, (a.2+b.2-b.1+a.1)/2)

theorem contact_swap_c (a b : ℝ × ℝ) : contactC b a = contactD a b := by
  apply Prod.ext <;> simp [contactC, contactD] <;> ring

theorem contact_swap_d (a b : ℝ × ℝ) : contactD b a = contactC a b := by
  apply Prod.ext <;> simp [contactC, contactD] <;> ring

/-- The unitary transformation preserves the sum of shoelace edge terms. -/
theorem contact_edge_area (a b a' b' : ℝ × ℝ) :
    contactDet a a' + contactDet b b' =
      contactDet (contactC a b) (contactC a' b') +
      contactDet (contactD a b) (contactD a' b') := by
  simp only [contactDet, contactC, contactD]
  ring

/-- Sum over an arbitrary finite collection of directed edges. For cyclic
vertex traces this gives their full signed polygonal shoelace identity. -/
theorem contact_finite_area {ι : Type*} (s : Finset ι)
    (a b a' b' : ι → ℝ × ℝ) :
    (∑ i ∈ s, contactDet (a i) (a' i)) +
      (∑ i ∈ s, contactDet (b i) (b' i)) =
    (∑ i ∈ s, contactDet (contactC (a i) (b i)) (contactC (a' i) (b' i))) +
      (∑ i ∈ s, contactDet (contactD (a i) (b i)) (contactD (a' i) (b' i))) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact contact_edge_area (a i) (b i) (a' i) (b' i)

theorem contact_radial_norm (r s : ℝ) :
    ((s-r)/2)^2+((s+r)/2)^2=(r^2+s^2)/2 := by ring

theorem contact_radial_dot (r s : ℝ) :
    ((s-r)/2)^2-((s+r)/2)^2= -r*s := by ring

theorem contact_radial_min (r s R : ℝ)
    (hR : 0 ≤ R) (hr : R ≤ r) (hs : R ≤ s)
    (he : r^2+s^2=2*R^2) : r=R ∧ s=R := by
  have h₁ : 0 ≤ (r-R)*(r+R) := mul_nonneg (sub_nonneg.mpr hr) (by linarith)
  have h₂ : 0 ≤ (s-R)*(s+R) := mul_nonneg (sub_nonneg.mpr hs) (by linarith)
  constructor
  · by_contra hn
    have hp : R < r := lt_of_le_of_ne hr (Ne.symm hn)
    have h₃ : 0 < (r-R)*(r+R) := mul_pos (sub_pos.mpr hp) (by linarith)
    nlinarith only [he,h₂,h₃]
  · by_contra hn
    have hp : R < s := lt_of_le_of_ne hs (Ne.symm hn)
    have h₃ : 0 < (s-R)*(s+R) := mul_pos (sub_pos.mpr hp) (by linarith)
    nlinarith only [he,h₁,h₃]

theorem contact_radial_max (r s L : ℝ)
    (hr₀ : 0 ≤ r) (hs₀ : 0 ≤ s) (hr : r ≤ L) (hs : s ≤ L)
    (he : r^2+s^2=2*L^2) : r=L ∧ s=L := by
  have h₁ : 0 ≤ (L-r)*(L+r) := mul_nonneg (sub_nonneg.mpr hr) (by linarith)
  have h₂ : 0 ≤ (L-s)*(L+s) := mul_nonneg (sub_nonneg.mpr hs) (by linarith)
  constructor
  · by_contra hn
    have hp : r < L := lt_of_le_of_ne hr hn
    have h₃ : 0 < (L-r)*(L+r) := mul_pos (sub_pos.mpr hp) (by linarith)
    nlinarith only [he,h₂,h₃]
  · by_contra hn
    have hp : s < L := lt_of_le_of_ne hs hn
    have h₃ : 0 < (L-s)*(L+s) := mul_pos (sub_pos.mpr hp) (by linarith)
    nlinarith only [he,h₁,h₃]

theorem contact_clearance_gap (u v m D : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huD : u ≤ D) (hvD : v ≤ D)
    (hm : m^2 ≤ u^2+v^2) : m^2 ≤ 2*D^2 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr huD) (show 0 ≤ D+u by linarith)
  have h₂ := mul_nonneg (sub_nonneg.mpr hvD) (show 0 ≤ D+v by linarith)
  nlinarith only [hm,h₁,h₂]

theorem contact_weight_exclusion (U V w : ℝ)
    (h : w*U < V) : w*U ≠ V := ne_of_lt h

theorem contact_weight_ratio (U V w : ℝ)
    (hw : 0 ≤ w) (hv : 0 ≤ V) (h : U=w*V) (hsmall : w ≤ 1) :
    0 ≤ U ∧ U ≤ V := by
  constructor
  · rw [h]; exact mul_nonneg hw hv
  · rw [h]
    have hh := mul_nonneg (sub_nonneg.mpr hsmall) hv
    nlinarith only [hh]

theorem contact_reversal_lift_impossible (a b : ℝ) (k : ℤ)
    (h₁ : b-a=2*(k:ℝ)+1) (h₂ : a-b=2*(k:ℝ)+1) : False := by
  have h : (2*(k:ℝ)+1)=0 := by linarith
  have hi : 2*k+1=0 := by exact_mod_cast h
  omega

theorem contact_two_distinct_axes (u v : ℝ)
    (h₁ : u=0) (h₂ : v=0) (hn : u ≠ 0 ∨ v ≠ 0) : False := by
  rcases hn with h | h
  · exact h h₁
  · exact h h₂

theorem contact_degree_minor_a (x y : ℝ) :
    contactDet (x,y) (-y-x,x-y) = x^2+y^2 := by
  unfold contactDet
  ring

theorem contact_degree_minor_b (x y : ℝ) :
    contactDet (-y-x,x-y) (y,-x) = x^2+y^2 := by
  unfold contactDet
  ring

theorem contact_degree_minor_c (x y : ℝ) :
    contactDet (y,-x) (x,y) = x^2+y^2 := by
  unfold contactDet
  ring

theorem contact_degree_minor_pos (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < x^2+y^2 := by
  rcases h with hx | hy
  · have h₁ := sq_pos_of_ne_zero hx
    have h₂ := sq_nonneg y
    linarith
  · have h₁ := sq_nonneg x
    have h₂ := sq_pos_of_ne_zero hy
    linarith

theorem contact_signed_count (k : ℤ) (h : k+1=0) : k = -1 := by omega

theorem contact_signed_area_quantization (A ia ib ic id ka kb kc : ℝ)
    (h : ia+ib=ic+id) (ha : ia=ka*A) (hb : ib=kb*A) (hc : ic=kc*A) :
    id=(ka+kb-kc)*A := by
  rw [ha,hb,hc] at h
  linarith [show (ka+kb-kc)*A=ka*A+kb*A-kc*A by ring]

theorem contact_global_area (A ia ib ic id : ℝ)
    (h : ia+ib=ic+id) (ha : ia= -A) (hb : ib= -A) (hc : ic= -A) :
    id= -A := by linarith

theorem contact_close_common_arc (a b c d e : ℝ) (h : a+b=c+d) :
    (a+e)+(b+e)=(c+e)+(d+e) := by linarith

theorem contact_strict_area_not_integer (A B : ℝ) (k : ℤ)
    (hA : 0 < A) (hB : 0 < B) (hlt : B < A) (he : B=(k:ℝ)*A) :
    False := by
  by_cases hk : k ≤ 0
  · have hk' : (k:ℝ) ≤ 0 := by exact_mod_cast hk
    have h := mul_nonpos_of_nonpos_of_nonneg hk' (le_of_lt hA)
    linarith
  · have hk₁ : 1 ≤ k := by omega
    have hk' : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk₁
    have h := mul_nonneg (sub_nonneg.mpr hk') (le_of_lt hA)
    nlinarith only [he,hlt,h]

theorem contact_swept_jacobian
    (u₁ u₂ w₁ w₂ v₁ v₂ t s : ℝ) :
    contactDet (u₁+s*v₁,u₂+s*v₂) (w₁+t*v₁,w₂+t*v₂) =
      contactDet (u₁,u₂) (w₁,w₂) +
      t*contactDet (u₁,u₂) (v₁,v₂) +
      s*contactDet (v₁,v₂) (w₁,w₂) := by
  unfold contactDet
  ring

theorem contact_adjacent_corner_inner (l k : ℝ)
    (hl : 0 < l) (hk : 0 < k) : 0 < l*k := mul_pos hl hk

theorem contact_adjacent_corner_outer (l k : ℝ)
    (hl : 0 < l) : 0 < l*(k-1) ↔ 1 < k := by
  constructor
  · intro h
    by_contra hn
    have h₁ : k-1 ≤ 0 := by linarith
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hl) h₁
    linarith
  · intro h
    exact mul_pos hl (sub_pos.mpr h)

theorem contact_opposite_corner_outer (l k : ℝ)
    (hl : 0 < l) : 0 < l*(k-1)/2 ↔ 1 < k := by
  constructor
  · intro h
    exact (contact_adjacent_corner_outer l k hl).1 (by linarith)
  · intro h
    have hh := (contact_adjacent_corner_outer l k hl).2 h
    linarith

theorem contact_corner_parity (n : ℤ) : (2*n)%2=0 := by omega

theorem contact_three_degree_parity (a b c : ℤ)
    (ha : a%2=1) (hb : b%2=1) (hc : c%2=1) :
    (a+b-c)%2=1 := by omega

theorem contact_collar_compensation (A core excess collar : ℝ)
    (h : A ≤ core+excess) (hc : core ≤ A-collar) :
    collar ≤ excess := by linarith

theorem contact_multiplicity_area (A M D P : ℝ)
    (h : A ≤ M*P*D^2/4) : 4*A ≤ M*P*D^2 := by linarith

end SquarePeg
