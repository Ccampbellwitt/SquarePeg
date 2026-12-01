import Mathlib

namespace SquarePeg

/-! Scalar supporting estimates for conformal signed-area control.
The analytic hypotheses are supplied by the paper-level argument. -/

theorem signedArea_center_translation (x y dx dy px py : ℝ) :
    (x*dy-y*dx)/2 =
      ((x-px)*dy-(y-py)*dx)/2 + (px*dy-py*dx)/2 := by
  ring

theorem signedArea_cauchy_bound (B L h w E : ℝ)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hw : 0 ≤ w)
    (hb : B ≤ w*L/2) (he : L^2 ≤ h*E) :
    B^2 ≤ h*w^2*E/4 := by
  have hwl : 0 ≤ w*L/2 := by positivity
  have hs : 0 ≤ (w*L/2-B)*(w*L/2+B) :=
    mul_nonneg (sub_nonneg.mpr hb) (add_nonneg hwl hB)
  have ht := mul_nonneg (sq_nonneg w) (sub_nonneg.mpr he)
  nlinarith only [hs, ht]

theorem signedArea_collar_energy_factor (h E R : ℝ)
    (hh : h < 1) (he : (1-h)*R ≤ E) :
    R ≤ E/(1-h) := by
  apply (le_div_iff₀ (sub_pos.mpr hh)).2
  simpa [mul_comm] using he

theorem signedArea_markov_factor (m c K : ℝ)
    (hc : 0 < c) (h : c^2*m ≤ K) :
    m ≤ K/c^2 := by
  apply (le_div_iff₀ (pow_pos hc 2)).2
  simpa [mul_comm] using h

theorem signedArea_normalized_exception_bound (h w E c m : ℝ)
    (hh : 0 < h) (hh' : h < 1) (hc : 0 < c)
    (hm : m*(4*c^2*(1-h)) ≤ h*w^2*E) :
    m/h ≤ w^2*E/(4*c^2*(1-h)) := by
  have hd : 0 < 4*c^2*(1-h) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hc 2)) (sub_pos.mpr hh')
  apply (div_le_div_iff₀ hh hd).2
  simpa [mul_assoc, mul_left_comm, mul_comm] using hm

theorem signedArea_two_radial_errors (A u v area tail shift : ℝ)
    (hA : |A| ≤ area) (hu : |u| ≤ tail+shift)
    (hv : |v| ≤ tail+shift) :
    |A+u-v| ≤ area+2*tail+2*shift := by
  have h₁ := abs_sub (A+u) v
  have h₂ := abs_add A u
  linarith

theorem signedArea_seam_error (I J C : ℝ)
    (hI : |I| ≤ C) (hJ : |J| ≤ C) :
    |I-J| ≤ 2*C := by
  have h := abs_sub I J
  linarith

theorem signedArea_uniform_cauchy_budget (a b c eps : ℝ)
    (ha : a ≤ eps/3) (hb : b ≤ eps/3) (hc : c ≤ eps/3) :
    a+b+c ≤ eps := by
  linarith

end SquarePeg


namespace SquarePeg

/-- A new crosscut joining equal primitive values has small net
action, with only the original bridge and sector area as errors. -/
theorem crosscut_equal_action_budget (U V J J0 E area eps : ℝ)
    (h : J=V-U+J0+E) (hm : U=V)
    (h0 : |J0| ≤ eps) (he : |E| ≤ area) :
    |J| ≤ eps+area := by
  obtain ⟨hl,hu⟩ := abs_le.mp h0
  obtain ⟨el,eu⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith only [h,hm,hl,el],
    by linarith only [h,hm,hu,eu]⟩

/-- A signed excursion missing from the other side forces
a lower bound on every connecting crosscut's action. -/
theorem crosscut_missing_action_budget (U V J J0 E c area eps : ℝ)
    (h : J=V-U+J0+E) (hu : c/2 ≤ U) (hv : V ≤ c/4)
    (h0 : |J0| ≤ eps) (he : |E| ≤ area)
    (hsmall : eps+area ≤ c/8) (hc : 0 < c) :
    c/8 ≤ |J| := by
  have hj : J ≤ -(c/8) := by
    linarith only [h,hu,hv,(abs_le.mp h0).2,(abs_le.mp he).2,hsmall]
  have hn : J < 0 := by linarith only [hj,hc]
  rw [abs_of_neg hn]
  linarith only [hj]

/-- A net signed-area lower bound in a small disk forces a
reciprocal-radius lower bound on confined crosscut length. -/
theorem crosscut_missing_action_length (r L J c : ℝ)
    (hr : 0 < r) (hJ : c/8 ≤ |J|)
    (h : |J| ≤ r*L/2) :
    c/(4*r) ≤ L := by
  apply (div_le_iff₀ (show 0 < 4*r by positivity)).2
  linarith only [hJ,h]

/-- If a primitive increment is large, at least one of its
two endpoints has a large displacement from the base value. -/
theorem crosscut_excursion_from_oscillation (a b c : ℝ)
    (h : c ≤ |b-a|) :
    c/2 ≤ |a| ∨ c/2 ≤ |b| := by
  by_contra hn
  push_neg at hn
  have htri : |b-a| ≤ |b|+|a| := abs_sub _ _
  linarith only [h,htri,hn.1,hn.2]

end SquarePeg


namespace SquarePeg

/-- Two hereditary finite-union ideals describe the exceptional
sets in two different coordinates. If the interval cannot be split
into one small set of each kind, their common good set is not small
for either ideal. This is the set-theoretic content of the
non-log-singular welding gate argument. -/
theorem common_gate_non_small_of_no_split {α : Type*}
    (Small₁ Small₂ : Set α → Prop)
    (hmono₁ : ∀ {A B : Set α}, A ⊆ B → Small₁ B → Small₁ A)
    (hmono₂ : ∀ {A B : Set α}, A ⊆ B → Small₂ B → Small₂ A)
    (hunion₁ : ∀ {A B : Set α}, Small₁ A → Small₁ B → Small₁ (A ∪ B))
    (hunion₂ : ∀ {A B : Set α}, Small₂ A → Small₂ B → Small₂ (A ∪ B))
    (hno : ∀ A : Set α, ¬ (Small₁ A ∧ Small₂ Aᶜ))
    (E F : Set α) (hE : Small₁ E) (hF : Small₂ F) :
    ¬ Small₁ (E ∪ F)ᶜ ∧ ¬ Small₂ (E ∪ F)ᶜ := by
  classical
  constructor
  · intro hG
    have hs : (E ∪ (E ∪ F)ᶜ)ᶜ ⊆ F := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_union] at hx
      by_contra hn
      exact hx (Or.inr (by
        intro hh
        exact hh.elim (fun he => hx (Or.inl he)) hn))
    exact hno (E ∪ (E ∪ F)ᶜ)
      ⟨hunion₁ hE hG, hmono₂ hs hF⟩
  · intro hG
    have hs : Eᶜ ⊆ F ∪ (E ∪ F)ᶜ := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_union] at hx ⊢
      by_cases hf : x ∈ F
      · exact Or.inl hf
      · exact Or.inr (fun hh => hh.elim hx hf)
    exact hno E ⟨hE, hmono₂ hs (hunion₂ hF hG)⟩

/-- A one-way preservation of small sets makes the complement
of the common good set small in the target coordinate. -/
theorem common_gate_target_exception_small {α : Type*}
    (Small₁ Small₂ : Set α → Prop)
    (hpres : ∀ A : Set α, Small₁ A → Small₂ A)
    (hunion : ∀ {A B : Set α}, Small₂ A → Small₂ B → Small₂ (A ∪ B))
    (E F : Set α) (hE : Small₁ E) (hF : Small₂ F) :
    Small₂ (E ∪ F) :=
  hunion (hpres E hE) hF

end SquarePeg


namespace SquarePeg

/-- A boundary excursion screened by a short crosscut has
a point separated from the crosscut by nearly the excursion size. -/
theorem narrow_crosscut_escape_distance (d L e dist : ℝ)
    (hd : 0 < d) (hL : L ≤ d/4) (he : e ≤ d/4)
    (h : d ≤ dist+L+e) :
    d/2 ≤ dist := by linarith only [hL,he,h]

/-- At the first crossing of a crosscut, a carrot-path bound
forces the excursion to be no larger than a fixed multiple
of the crosscut length. -/
theorem narrow_crosscut_carrot_bound (d L travel clearance C : ℝ)
    (hC : 0 ≤ C)
    (htravel : travel ≤ C*clearance)
    (hclear : clearance ≤ L/2)
    (hgeom : d ≤ travel+L) :
    d ≤ (C/2+1)*L := by
  have h := mul_le_mul_of_nonneg_left hclear hC
  nlinarith only [h,htravel,hgeom]

/-- The product estimate for squared-chord imbalance becomes
a squared crosscut-length estimate under a carrot bound. -/
theorem narrow_crosscut_imbalance_bound (D d q L C : ℝ)
    (hq : 0 ≤ q) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hqd : q ≤ L) (hd : d ≤ (C/2+1)*L)
    (hD : |D| ≤ 2*d*q) :
    |D| ≤ (C+2)*L^2 := by
  have h1 := mul_le_mul_of_nonneg_right hd hq
  have hcoef : 0 ≤ (C/2+1)*L := by positivity
  have h2 := mul_le_mul_of_nonneg_left hqd hcoef
  nlinarith only [hD,h1,h2]

/-- The exit-length to clearance ratio diverges if the
crosscut length is negligible relative to the excursion. -/
theorem narrow_crosscut_escape_ratio (d L travel clearance : ℝ)
    (hd : 0 < d) (hL : 0 < L) (hc : 0 < clearance)
    (ht : d/2 ≤ travel) (hclear : clearance ≤ L/2) :
    d/L ≤ travel/clearance := by
  apply (div_le_div_iff₀ hL hc).2
  have h1 := mul_le_mul_of_nonneg_left hclear (le_of_lt hd)
  have h2 := mul_le_mul_of_nonneg_right ht (le_of_lt hL)
  nlinarith only [h1,h2]

end SquarePeg


namespace SquarePeg

/-- Distance interpolation stays strictly between successive
phase levels whenever both distances are positive. -/
theorem ordered_phase_distance_ratio (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    0 < a/(a+b) ∧ a/(a+b) < 1 := by
  have h : 0 < a+b := add_pos ha hb
  constructor
  · exact div_pos ha h
  · apply (div_lt_iff₀ h).2
    linarith only [hb]

/-- Two strip values differ by at most the index difference
plus a single mesh interval. The indices here are real so
the lemma also applies to scaled or nonintegral labels. -/
theorem ordered_phase_strip_difference (x y i j h : ℝ)
    (hh : 0 ≤ h) (hij : i ≤ j)
    (hx₀ : i*h ≤ x) (hx₁ : x ≤ (i+1)*h)
    (hy₀ : j*h ≤ y) (hy₁ : y ≤ (j+1)*h) :
    |x-y| ≤ (j-i+1)*h := by
  have hm := mul_le_mul_of_nonneg_right hij hh
  apply abs_le.mpr
  constructor <;> nlinarith only [hx₀,hx₁,hy₀,hy₁,hm]

/-- The count of separating cuts controls phase oscillation,
up to one mesh interval, after normalizing the labels. -/
theorem ordered_phase_count_budget (d count N : ℝ)
    (hN : 0 < N) (h : d ≤ (count+1)/N) :
    d*N-1 ≤ count := by
  have he := (le_div_iff₀ hN).1 h
  linarith only [he]

/-- If phase oscillation persists while the mesh tends to
zero, a positive proportion of the cuts must meet a path. -/
theorem ordered_phase_positive_fraction
    (d c count N : ℝ) (hN : 0 < N)
    (hd : c ≤ d) (h : d ≤ (count+1)/N)
    (hsmall : 2 ≤ c*N) :
    c/2 ≤ count/N := by
  apply (le_div_iff₀ hN).2
  have h₁ := (le_div_iff₀ hN).1 h
  have h₂ := mul_le_mul_of_nonneg_right hd (le_of_lt hN)
  nlinarith only [h₁,h₂,hsmall]

end SquarePeg
