import SquarePeg.Geometry
import Mathlib

/-!
# The two-ray lemma

No nondegenerate square has all four vertices on the union of two closed rays from a common
point `O` in non-parallel directions. The common point may itself be a vertex.

Proof: three vertices of a square are never collinear, so each ray holds exactly two
vertices. Two adjacent vertices on each ray would make opposite sides parallel to both
directions. Two opposite vertices on each ray would put the centre (the common midpoint of
the diagonals) on both rays, hence at `O`, which forces two opposite vertices to equal `O`.

The proof works in `ℂ` through `Point.toComplex`. The public statements
(`not_square_on_two_rays`, `not_three_vertices_on_line`) are phrased with `Point` and the
`vertex0 … vertex3` parametrization of `Geometry.lean`.

This is a statement about one square; it concerns curves only through corner models.
-/

open Complex ComplexConjugate

namespace SquarePeg

/-- The point `P` as a complex number. -/
def Point.toComplex (P : Point) : ℂ := ⟨P.x, P.y⟩

namespace TwoRays

/-- If `s • e = s' • f` with `e, f` non-parallel, then `s' = 0`. -/
lemma coeff_eq_zero_of_nonparallel {e f : ℂ} (hef : (conj e * f).im ≠ 0) {s s' : ℝ}
    (h : (s : ℂ) * e = s' * f) : s' = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero] at h1 h2
  have hef' : e.re * f.im - e.im * f.re ≠ 0 := by
    intro h0; apply hef; simp only [mul_im, conj_re, conj_im]; linarith
  have : s' * (e.re * f.im - e.im * f.re) = 0 := by linear_combination e.im * h1 - e.re * h2
  exact (mul_eq_zero.1 this).resolve_right hef'

lemma ne_zero_left_of_nonparallel {e f : ℂ} (hef : (conj e * f).im ≠ 0) : e ≠ 0 := by
  rintro rfl; simp at hef

lemma ne_zero_right_of_nonparallel {e f : ℂ} (hef : (conj e * f).im ≠ 0) : f ≠ 0 := by
  rintro rfl; simp at hef

lemma nonparallel_symm {e f : ℂ} (hef : (conj e * f).im ≠ 0) : (conj f * e).im ≠ 0 := by
  intro h; apply hef; simp only [mul_im, conj_re, conj_im] at h ⊢; linarith

/-- Two chords of a line in direction `e` cannot be quarter turns of each other. -/
lemma line_no_perp_chords {O e w z₁ z₂ z₃ z₄ : ℂ} (he : e ≠ 0)
    (e₁ : z₁ - z₂ = w) (e₂ : z₃ - z₄ = I * w) {t₁ t₂ t₃ t₄ : ℝ}
    (h₁ : z₁ = O + t₁ * e) (h₂ : z₂ = O + t₂ * e) (h₃ : z₃ = O + t₃ * e)
    (h₄ : z₄ = O + t₄ * e) : w = 0 := by
  subst h₁ h₂ h₃ h₄
  have hw : w = ((t₁ - t₂ : ℝ) : ℂ) * e := by rw [← e₁]; push_cast; ring
  have hIw : I * w = ((t₃ - t₄ : ℝ) : ℂ) * e := by rw [← e₂]; push_cast; ring
  rw [hw] at hIw ⊢
  have : (I * ((t₁ - t₂ : ℝ) : ℂ) - ((t₃ - t₄ : ℝ) : ℂ)) * e = 0 := by
    linear_combination hIw
  have h0 := (mul_eq_zero.1 this).resolve_right he
  have := congrArg Complex.im h0
  simp at this
  have ht : (t₁ : ℂ) = t₂ := by exact_mod_cast sub_eq_zero.1 this
  simp [ht]

/-- Adjacent pairs: if `z₁ - z₂ = z₃ - z₄` with `z₁, z₂` on the line in direction `e` and
`z₃, z₄` on the line in direction `f`, non-parallel, then `z₃ = z₄`. -/
lemma adjacent_pairs {O e f z₁ z₂ z₃ z₄ : ℂ} (hef : (conj e * f).im ≠ 0)
    (h : z₁ - z₂ = z₃ - z₄) (hne : z₃ ≠ z₄) {t₁ t₂ t₃ t₄ : ℝ}
    (h₁ : z₁ = O + t₁ * e) (h₂ : z₂ = O + t₂ * e) (h₃ : z₃ = O + t₃ * f)
    (h₄ : z₄ = O + t₄ * f) : False := by
  subst h₁ h₂ h₃ h₄
  have key : ((t₁ - t₂ : ℝ) : ℂ) * e = ((t₃ - t₄ : ℝ) : ℂ) * f := by
    push_cast; linear_combination h
  have := coeff_eq_zero_of_nonparallel hef key
  apply hne
  rw [sub_eq_zero.1 this]

/-- Opposite pairs: if `z₁ + z₂ = z₃ + z₄` with `z₁, z₂` on the ray in direction `e` and
`z₃, z₄` on the ray in direction `f`, non-parallel, then `z₁ = z₂ = O`. -/
lemma opposite_pairs {O e f z₁ z₂ z₃ z₄ : ℂ} (hef : (conj e * f).im ≠ 0)
    (h : z₁ + z₂ = z₃ + z₄) (hne : z₁ ≠ z₂) {t₁ t₂ t₃ t₄ : ℝ}
    (h₁ : z₁ = O + t₁ * e) (h₂ : z₂ = O + t₂ * e) (h₃ : z₃ = O + t₃ * f)
    (h₄ : z₄ = O + t₄ * f) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) : False := by
  subst h₁ h₂ h₃ h₄
  have key : ((t₃ + t₄ : ℝ) : ℂ) * f = ((t₁ + t₂ : ℝ) : ℂ) * e := by
    push_cast; linear_combination -h
  have := coeff_eq_zero_of_nonparallel (nonparallel_symm hef) key
  have e1 : t₁ = 0 := by linarith
  have e2 : t₂ = 0 := by linarith
  apply hne
  rw [e1, e2]

/-- The closed ray from `O` in direction `e`. -/
def ray (O e : ℂ) : Set ℂ := {z | ∃ t : ℝ, 0 ≤ t ∧ z = O + t * e}

lemma one_add_I_ne_zero : (1 + I : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma I_sub_one_ne_zero : (I - 1 : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

-- The 16-way case split below tries each closing lemma by unification, which is slow.
set_option maxHeartbeats 1000000 in
/-- Two-ray lemma for the square `z, z + w, z + w + I w, z + I w` with `w ≠ 0`. -/
theorem not_square_on_two_rays_complex {O e f : ℂ} (hef : (conj e * f).im ≠ 0) {z w : ℂ}
    (hw : w ≠ 0) (ha : z ∈ ray O e ∪ ray O f) (hb : z + w ∈ ray O e ∪ ray O f)
    (hc : z + w + I * w ∈ ray O e ∪ ray O f) (hd : z + I * w ∈ ray O e ∪ ray O f) :
    False := by
  have hfe := nonparallel_symm hef
  have he := ne_zero_left_of_nonparallel hef
  have hf := ne_zero_right_of_nonparallel hef
  set a := z with ha_def
  set b := z + w with hb_def
  set c := z + w + I * w with hc_def
  set d := z + I * w with hd_def
  have F1 : b - a = w := by rw [hb_def]; ring
  have F2 : c - b = I * w := by rw [hc_def, hb_def]; ring
  have F3 : d - a = I * w := by rw [hd_def]; ring
  have F4 : c - d = w := by rw [hc_def, hd_def]; ring
  have E1 : b - a = c - d := F1.trans F4.symm
  have E2 : d - a = c - b := F3.trans F2.symm
  have E3 : a + c = b + d := by rw [hc_def, hb_def, hd_def]; ring
  have hIw : I * w ≠ 0 := mul_ne_zero I_ne_zero hw
  have hba : b ≠ a := fun h => hw (by rw [← F1, h, sub_self])
  have hab := hba.symm
  have hca : c ≠ a := fun h => mul_ne_zero one_add_I_ne_zero hw
    (by rw [show (1 + I) * w = c - a by rw [hc_def]; ring, h, sub_self])
  have hac := hca.symm
  have hda : d ≠ a := fun h => hIw (by rw [← F3, h, sub_self])
  have had := hda.symm
  have hcb : c ≠ b := fun h => hIw (by rw [← F2, h, sub_self])
  have hbc := hcb.symm
  have hdb : d ≠ b := fun h => mul_ne_zero I_sub_one_ne_zero hw
    (by rw [show (I - 1) * w = d - b by rw [hd_def, hb_def]; ring, h, sub_self])
  have hbd := hdb.symm
  have hcd : c ≠ d := fun h => hw (by rw [← F4, h, sub_self])
  have hdc := hcd.symm
  clear_value a b c d
  rcases ha with ⟨ta, hta, ha⟩ | ⟨ta, hta, ha⟩ <;>
  rcases hb with ⟨tb, htb, hb⟩ | ⟨tb, htb, hb⟩ <;>
  rcases hc with ⟨tc, htc, hc⟩ | ⟨tc, htc, hc⟩ <;>
  rcases hd with ⟨td, htd, hd⟩ | ⟨td, htd, hd⟩ <;>
  first
  -- three vertices on one ray
  | exact hw (line_no_perp_chords he F1 F2 ‹_› ‹_› ‹_› ‹_›)
  | exact hw (line_no_perp_chords he F1 F3 ‹_› ‹_› ‹_› ‹_›)
  | exact hw (line_no_perp_chords he F4 F3 ‹_› ‹_› ‹_› ‹_›)
  | exact hw (line_no_perp_chords he F4 F2 ‹_› ‹_› ‹_› ‹_›)
  | exact hw (line_no_perp_chords hf F1 F2 ‹_› ‹_› ‹_› ‹_›)
  | exact hw (line_no_perp_chords hf F1 F3 ‹_› ‹_› ‹_› ‹_›)
  | exact hw (line_no_perp_chords hf F4 F3 ‹_› ‹_› ‹_› ‹_›)
  | exact hw (line_no_perp_chords hf F4 F2 ‹_› ‹_› ‹_› ‹_›)
  -- two adjacent vertices on each ray
  | exact adjacent_pairs hef E1 ‹_› ‹_› ‹_› ‹_› ‹_›
  | exact adjacent_pairs hfe E1 ‹_› ‹_› ‹_› ‹_› ‹_›
  | exact adjacent_pairs hef E2 ‹_› ‹_› ‹_› ‹_› ‹_›
  | exact adjacent_pairs hfe E2 ‹_› ‹_› ‹_› ‹_› ‹_›
  -- two opposite vertices on each ray
  | exact opposite_pairs hef E3 ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  | exact opposite_pairs hfe E3 ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›

end TwoRays

/-- `P` lies on the closed ray from `O` in direction `(e₁, e₂)`. -/
def OnRay (O : Point) (e₁ e₂ : ℝ) (P : Point) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ P.x = O.x + t * e₁ ∧ P.y = O.y + t * e₂

lemma onRay_iff (O : Point) (e₁ e₂ : ℝ) (P : Point) :
    OnRay O e₁ e₂ P ↔ P.toComplex ∈ TwoRays.ray O.toComplex ⟨e₁, e₂⟩ := by
  simp only [OnRay, TwoRays.ray, Set.mem_setOf_eq, Point.toComplex, Complex.ext_iff,
    add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]

lemma toComplex_vertex0 (a b u v : ℝ) :
    (vertex0 a b u v).toComplex = (⟨a, b⟩ : ℂ) := rfl

lemma toComplex_vertex1 (a b u v : ℝ) :
    (vertex1 a b u v).toComplex = (⟨a, b⟩ : ℂ) + ⟨u, v⟩ := by
  apply Complex.ext <;> simp [Point.toComplex, vertex1]

lemma toComplex_vertex2 (a b u v : ℝ) :
    (vertex2 a b u v).toComplex = (⟨a, b⟩ : ℂ) + ⟨u, v⟩ + I * ⟨u, v⟩ := by
  apply Complex.ext <;> simp [Point.toComplex, vertex2] <;> ring

lemma toComplex_vertex3 (a b u v : ℝ) :
    (vertex3 a b u v).toComplex = (⟨a, b⟩ : ℂ) + I * ⟨u, v⟩ := by
  apply Complex.ext <;> simp [Point.toComplex, vertex3] <;> ring

/-- **Two-ray lemma.** Let two closed rays start at `O` in non-parallel directions
`(e₁, e₂)` and `(f₁, f₂)` (that is, `e₁ f₂ - e₂ f₁ ≠ 0`). No nondegenerate square has all
four vertices on their union. -/
theorem not_square_on_two_rays (O : Point) (e₁ e₂ f₁ f₂ : ℝ) (hef : e₁ * f₂ - e₂ * f₁ ≠ 0)
    (a b u v : ℝ) (hnz : u ≠ 0 ∨ v ≠ 0)
    (h0 : OnRay O e₁ e₂ (vertex0 a b u v) ∨ OnRay O f₁ f₂ (vertex0 a b u v))
    (h1 : OnRay O e₁ e₂ (vertex1 a b u v) ∨ OnRay O f₁ f₂ (vertex1 a b u v))
    (h2 : OnRay O e₁ e₂ (vertex2 a b u v) ∨ OnRay O f₁ f₂ (vertex2 a b u v))
    (h3 : OnRay O e₁ e₂ (vertex3 a b u v) ∨ OnRay O f₁ f₂ (vertex3 a b u v)) : False := by
  have hef' : (conj (⟨e₁, e₂⟩ : ℂ) * ⟨f₁, f₂⟩).im ≠ 0 := by
    simp only [mul_im, conj_re, conj_im]; intro h; apply hef; linarith
  have hw : (⟨u, v⟩ : ℂ) ≠ 0 := by
    intro h; rcases hnz with h' | h'
    · exact h' (by simpa using congrArg Complex.re h)
    · exact h' (by simpa using congrArg Complex.im h)
  simp only [onRay_iff, toComplex_vertex0, toComplex_vertex1, toComplex_vertex2,
    toComplex_vertex3, ← Set.mem_union] at h0 h1 h2 h3
  exact TwoRays.not_square_on_two_rays_complex hef' hw h0 h1 h2 h3

/-- **No three vertices of a square on a line.** The line through `O` in direction
`(e₁, e₂) ≠ 0` contains no three of the vertices `vertex0, vertex1, vertex2` of a
nondegenerate square. (Parameters `t` may be negative here.) -/
theorem not_three_vertices_on_line (O : Point) (e₁ e₂ : ℝ) (he : e₁ ≠ 0 ∨ e₂ ≠ 0)
    (a b u v : ℝ) (hnz : u ≠ 0 ∨ v ≠ 0) (t₀ t₁ t₂ : ℝ)
    (h0 : (vertex0 a b u v).toComplex = O.toComplex + t₀ * ⟨e₁, e₂⟩)
    (h1 : (vertex1 a b u v).toComplex = O.toComplex + t₁ * ⟨e₁, e₂⟩)
    (h2 : (vertex2 a b u v).toComplex = O.toComplex + t₂ * ⟨e₁, e₂⟩) : False := by
  have he' : (⟨e₁, e₂⟩ : ℂ) ≠ 0 := by
    intro h; rcases he with h' | h'
    · exact h' (by simpa using congrArg Complex.re h)
    · exact h' (by simpa using congrArg Complex.im h)
  have hw : (⟨u, v⟩ : ℂ) ≠ 0 := by
    intro h; rcases hnz with h' | h'
    · exact h' (by simpa using congrArg Complex.re h)
    · exact h' (by simpa using congrArg Complex.im h)
  rw [toComplex_vertex0] at h0
  rw [toComplex_vertex1] at h1
  rw [toComplex_vertex2] at h2
  exact hw (TwoRays.line_no_perp_chords he' (by ring) (by ring) h1 h0 h2 h1)

end SquarePeg


namespace SquarePeg

/-- Opposite diagonal pairs cannot simultaneously have near-collinear
apex vectors and nonnegative ray dot products, even with error 1/8. -/
theorem approx_ray_opposite_exclusion (x y : ℝ)
    (h02 : |y-x| ≤ 1/8) (h13 : |1-x-y| ≤ 1/8)
    (hdot : -(1/8:ℝ) ≤ x^2+y^2-x-y) : False := by
  obtain ⟨ha,hb⟩ := abs_le.mp h02
  obtain ⟨hc,hd⟩ := abs_le.mp h13
  have hx1 : 0 ≤ x-1/2+1/8 := by linarith
  have hx2 : 0 ≤ 1/8-(x-1/2) := by linarith
  have hy1 : 0 ≤ y-1/2+1/8 := by linarith
  have hy2 : 0 ≤ 1/8-(y-1/2) := by linarith
  have hx : (x-1/2)^2 ≤ 1/64 := by nlinarith only [mul_nonneg hx1 hx2]
  have hy : (y-1/2)^2 ≤ 1/64 := by nlinarith only [mul_nonneg hy1 hy2]
  nlinarith only [hx,hy,hdot]

/-- A unit square cannot be assigned to two rays with determinant
errors at most 1/8 and the indicated dot-product error. The six
determinants are those of the square's corner vectors relative to
the apex (x,y). The Bool labels encode the two ray assignments. -/
theorem approx_two_ray_coloring_impossible (x y : ℝ)
    (c0 c1 c2 c3 : Bool)
    (h01 : c0=c1 → |y| ≤ 1/8)
    (h02 : c0=c2 → |y-x| ≤ 1/8)
    (h03 : c0=c3 → |-x| ≤ 1/8)
    (h12 : c1=c2 → |1-x| ≤ 1/8)
    (h13 : c1=c3 → |1-x-y| ≤ 1/8)
    (h23 : c2=c3 → |1-y| ≤ 1/8)
    (hdot : c0=c2 → -(1/8:ℝ) ≤ x^2+y^2-x-y) : False := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;>
    first
    | linarith only [(abs_le.mp (h01 rfl)).2,(abs_le.mp (h23 rfl)).2]
    | linarith only [(abs_le.mp (h03 rfl)).1,(abs_le.mp (h12 rfl)).2]
    | linarith only [(abs_le.mp (h01 rfl)).2,(abs_le.mp (h12 rfl)).2,
        (abs_le.mp (h02 rfl)).1]
    | linarith only [(abs_le.mp (h01 rfl)).2,(abs_le.mp (h03 rfl)).1,
        (abs_le.mp (h13 rfl)).2]
    | linarith only [(abs_le.mp (h03 rfl)).1,(abs_le.mp (h23 rfl)).2,
        (abs_le.mp (h02 rfl)).2]
    | linarith only [(abs_le.mp (h12 rfl)).2,(abs_le.mp (h23 rfl)).2,
        (abs_le.mp (h13 rfl)).1]
    | exact approx_ray_opposite_exclusion x y (h02 rfl) (h13 rfl) (hdot rfl)

/-- Product perturbation in bounded coordinates. -/
theorem ray_product_error (a b c d B e : ℝ)
    (hB : 0 ≤ B) (he : 0 ≤ e)
    (ha : |a| ≤ B) (hd : |d| ≤ B)
    (hac : |a-c| ≤ e) (hbd : |b-d| ≤ e) :
    |a*b-c*d| ≤ 2*B*e := by
  have h1 : |a*(b-d)| ≤ B*e := by
    rw [abs_mul]
    exact mul_le_mul ha hbd (abs_nonneg _) hB
  have h2 : |(a-c)*d| ≤ e*B := by
    rw [abs_mul]
    exact mul_le_mul hac hd (abs_nonneg _) he
  rw [show a*b-c*d=a*(b-d)+(a-c)*d by ring]
  linarith only [abs_add (a*(b-d)) ((a-c)*d),h1,h2]

/-- Determinant and dot product error for a pair of approximated vectors. -/
theorem ray_pair_error (a b c d A C D E B e : ℝ)
    (hB : 0 ≤ B) (he : 0 ≤ e)
    (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hD : |D| ≤ B) (hE : |E| ≤ B)
    (haA : |a-A| ≤ e) (hbC : |b-C| ≤ e)
    (hcD : |c-D| ≤ e) (hdE : |d-E| ≤ e) :
    |(a*d-b*c)-(A*E-C*D)| ≤ 4*B*e ∧
    |(a*c+b*d)-(A*D+C*E)| ≤ 4*B*e := by
  have h1 := ray_product_error a d A E B e hB he ha hE haA hdE
  have h2 := ray_product_error b c C D B e hB he hb hD hbC hcD
  have h3 := ray_product_error a c A D B e hB he ha hD haA hcD
  have h4 := ray_product_error b d C E B e hB he hb hE hbC hdE
  constructor
  · rw [show (a*d-b*c)-(A*E-C*D)=(a*d-A*E)-(b*c-C*D) by ring]
    linarith only [abs_sub (a*d-A*E) (b*c-C*D),h1,h2]
  · rw [show (a*c+b*d)-(A*D+C*E)=(a*c-A*D)+(b*d-C*E) by ring]
    linarith only [abs_add (a*c-A*D) (b*d-C*E),h3,h4]

/-- On the same ray, determinant is zero and dot product is nonnegative. -/
theorem ray_same_direction_pair (a b t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (t*a)*(s*b)-(t*b)*(s*a)=0 ∧
    0 ≤ (t*a)*(s*a)+(t*b)*(s*b) := by
  constructor
  · ring
  · have hh := mul_nonneg (mul_nonneg ht hs) (show 0 ≤ a^2+b^2 by positivity)
    nlinarith only [hh]

end SquarePeg
