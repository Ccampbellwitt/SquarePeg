import SquarePeg.RadialPhaseBands

/-!
# Matching actual parameters between two radially ordered groups

All radii in this file are squared and normalized. A witness includes the
two actual parameters and two reference radii. Matching a parameter
automatically matches its phase, even with repeated visits to a radius.
Existence and connectedness of the two sign sets are hypotheses here.
-/

noncomputable section
namespace SquarePeg.RadialPhase
open Real Set

variable {X Y : Type*}

/-- A witness of two angular equations and the radial sum equation. -/
structure Hit (X Y : Type*) where
  first : X
  second : Y
  m : ℝ
  n : ℝ

def Hit.phase (F : X → ℝ) (E : Y → ℝ) (z : Hit X Y) : ℝ :=
  E z.second - F z.first

def Hit.error (z : Hit X Y) : ℝ := |z.n - z.m|

/-- A pair of opposite determinant tests, each covering the first path.
The order of the two tests can be reversed when interchanging the paths. -/
structure Corridor (S : Set X) (T : Set Y) (d F : X → ℝ) (p E : Y → ℝ)
    (l r : ℝ) (A B : Set (Hit X Y)) : Prop where
  coverA : ∀ x ∈ S, ∃ z ∈ A, z.first = x
  coverB : ∀ x ∈ S, ∃ z ∈ B, z.first = x
  geometry : ∀ z ∈ A ∪ B, z.second ∈ T ∧ z.m ∈ Icc l r ∧ z.n ∈ Icc l r ∧
    d z.first + p z.second = z.m + z.n
  connectedA : IsConnected (Hit.phase F E '' A)
  connectedB : IsConnected (Hit.phase F E '' B)
  signA : ∀ z ∈ A, sin (Hit.phase F E z) ≤ z.error
  signB : ∀ z ∈ B, -sin (Hit.phase F E z) ≤ z.error

/-- The two one-sided estimates can use different witnesses. -/
structure Passage (S : Set X) (T : Set Y) (d F : X → ℝ) (p E : Y → ℝ)
    (l r : ℝ) (k : ℤ) : Prop where
  lower : ∀ x ∈ S, ∃ y ∈ T, ∃ m ∈ Icc l r, ∃ n ∈ Icc l r,
    d x + p y = m + n ∧ (k : ℝ) * π - 2 * |n-m| ≤ E y - F x
  upper : ∀ x ∈ S, ∃ y ∈ T, ∃ m ∈ Icc l r, ∃ n ∈ Icc l r,
    d x + p y = m + n ∧ E y - F x ≤ (k : ℝ) * π + 2 * |n-m|

variable {S : Set X} {T : Set Y} {d F : X → ℝ} {p E : Y → ℝ}
    {l r : ℝ} {A B : Set (Hit X Y)}

/-- The integer is common to all source parameters. No phase on a
whole radial fiber has to be single-valued. -/
theorem Corridor.passage (h : Corridor S T d F p E l r A B) (hw : r - l < 1) :
    ∃ k : ℤ, Passage S T d F p E l r k := by
  have he (z : Hit X Y) (hz : z ∈ A ∪ B) : z.error ∈ Ico (0 : ℝ) 1 := by
    obtain ⟨-,⟨hm,hm'⟩,⟨hn,hn'⟩,-⟩ := h.geometry z hz
    exact ⟨abs_nonneg _,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  obtain ⟨L,U,hUL,hl,hu⟩ :=
    opposite_sine_bands h.connectedA h.connectedB he h.signA h.signB
  have hu' : (U : ℝ) * π ≤ (L : ℝ) * π :=
    mul_le_mul_of_nonneg_right (Int.cast_le.mpr hUL) pi_pos.le
  refine ⟨L, ?_, ?_⟩
  · intro x hx
    have hg : ∃ z ∈ A ∪ B, z.first = x ∧
        (L : ℝ) * π - 2 * z.error ≤ Hit.phase F E z := by
      rcases hl with hl|hl
      · obtain ⟨z,hz,hx'⟩ := h.coverA x hx
        exact ⟨z,.inl hz,hx',hl z hz⟩
      · obtain ⟨z,hz,hx'⟩ := h.coverB x hx
        exact ⟨z,.inr hz,hx',hl z hz⟩
    obtain ⟨z,hz,rfl,hz'⟩ := hg
    obtain ⟨hy,hm,hn,hp⟩ := h.geometry z hz
    exact ⟨z.second,hy,z.m,hm,z.n,hn,hp,hz'⟩
  · intro x hx
    have hg : ∃ z ∈ A ∪ B, z.first = x ∧
        Hit.phase F E z ≤ (U : ℝ) * π + 2 * z.error := by
      rcases hu with hu|hu
      · obtain ⟨z,hz,hx'⟩ := h.coverA x hx
        exact ⟨z,.inl hz,hx',hu z hz⟩
      · obtain ⟨z,hz,hx'⟩ := h.coverB x hx
        exact ⟨z,.inr hz,hx',hu z hz⟩
    obtain ⟨z,hz,rfl,hz'⟩ := hg
    obtain ⟨hy,hm,hn,hp⟩ := h.geometry z hz
    exact ⟨z.second,hy,z.m,hm,z.n,hn,hp,hz'.trans (add_le_add_right hu' _)⟩

/-- A transfer between components of a single path, with potentially
different choices of the next parameter for its two bounds. -/
structure Step (S V : Set X) (d F : X → ℝ) (a b : ℝ) (k : ℤ) : Prop where
  lower : ∀ x ∈ S, ∃ y ∈ V, d y - d x ∈ Icc a b ∧
    (k : ℝ) * π - 2 * (d y - d x) ≤ F y - F x
  upper : ∀ x ∈ S, ∃ y ∈ V, d y - d x ∈ Icc a b ∧
    F y - F x ≤ (k : ℝ) * π + 2 * (d y - d x)

theorem ordered_error {l₁ r₁ l₂ r₂ m n u v : ℝ}
    (ho : r₁ ≤ l₂) (hm : m ∈ Icc l₁ r₁) (hn : n ∈ Icc l₁ r₁)
    (hu : u ∈ Icc l₂ r₂) (hv : v ∈ Icc l₂ r₂) :
    u+v-(m+n) ∈ Icc (2*(l₂-r₁)) (2*(r₂-l₁)) ∧
      |n-m| + |v-u| ≤ u+v-(m+n) := by
  have h₁ : |n-m| ≤ 2*r₁-(m+n) := abs_le.mpr ⟨by linarith [hm.2],by linarith [hn.2]⟩
  have h₂ : |v-u| ≤ (u+v)-2*l₂ := abs_le.mpr ⟨by linarith [hv.1],by linarith [hu.1]⟩
  exact ⟨⟨by linarith [hm.2,hn.2,hu.1,hv.1],by linarith [hm.1,hn.1,hu.2,hv.2]⟩,
    by linarith⟩

variable {V : Set X} {l₁ r₁ l₂ r₂ : ℝ} {i j : ℤ}

/-- Match the very same middle parameter. The sum of angular errors
is paid for by the increase in squared radius, regardless of the gap. -/
theorem Passage.match_pair (h : Passage S T d F p E l₁ r₁ i)
    (h' : Passage T V p E d F l₂ r₂ j) (ho : r₁ ≤ l₂) :
    Step S V d F (2*(l₂-r₁)) (2*(r₂-l₁)) (i+j) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,m,hm,n,hn,hp,hf⟩ := h.lower x hx
    obtain ⟨z,hz,u,hu,v,hv,hp',hf'⟩ := h'.lower y hy
    obtain ⟨hw,he⟩ := ordered_error ho hm hn hu hv
    have ht : d z - d x = u+v-(m+n) := by linarith
    refine ⟨z,hz,ht.symm ▸ hw,?_⟩
    push_cast
    linarith
  · intro x hx
    obtain ⟨y,hy,m,hm,n,hn,hp,hf⟩ := h.upper x hx
    obtain ⟨z,hz,u,hu,v,hv,hp',hf'⟩ := h'.upper y hy
    obtain ⟨hw,he⟩ := ordered_error ho hm hn hu hv
    have ht : d z - d x = u+v-(m+n) := by linarith
    refine ⟨z,hz,ht.symm ▸ hw,?_⟩
    push_cast
    linarith

end SquarePeg.RadialPhase
