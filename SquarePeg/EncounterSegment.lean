import SquarePeg.EncounterSpin

/-!
# A strict segment level, including endpoint tangencies

The vector used here has the direction of (Z-P)/(Z-Q) without
division. P and Q in this file denote the two missing points.
-/
noncomputable section
namespace SquarePeg.Encounter
open Set
open scoped ComplexConjugate

def cross (P Q Z : ℂ) := (Z-P) * conj (Z-Q)

def Inside (P Q Z : ℂ) := ∃ t ∈ Ioo (0:ℝ) 1, Z = P + (t:ℂ)*(Q-P)

variable {P Q Z : ℂ}

theorem inside_of_half (a : Z ≠ P) (b : Z ≠ Q) {n : ℤ}
    (h : Spin (cross P Q Z) (1/2+n)) : Inside P Q Z := by
  let u := ‖cross P Q Z‖
  let v := Complex.normSq (Z-Q)
  have hu : 0 < u := norm_pos_iff.mpr
    (mul_ne_zero (sub_ne_zero.mpr a) ((map_ne_zero _).2 (sub_ne_zero.mpr b)))
  have hv : 0 < v := Complex.normSq_pos.mpr (sub_ne_zero.mpr b)
  have k : (Z-P)*(v:ℂ) = -(u:ℂ)*(Z-Q) := by
    calc
      _ = cross P Q Z * (Z-Q) := by
        unfold v cross
        rw [← Complex.mul_conj]
        ring
      _ = _ := congrArg (fun x => x*(Z-Q)) h.half
  refine ⟨u/(u+v),⟨by positivity,(div_lt_one (by positivity : 0 < u+v)).mpr (by linarith)⟩,?_⟩
  rw [Complex.ofReal_div,Complex.ofReal_add]
  have ne : (u:ℂ)+v ≠ 0 := by exact_mod_cast (show 0 < u+v by positivity).ne'
  field_simp
  linear_combination k

/-- Strictness of the lifted angle levels is enough to keep the
witness away from both endpoints of the parameter interval. -/
theorem strict_hit {a b x y : ℝ} (ab : a ≤ b)
    {γ : ℝ → ℂ} {φ : ℝ → ℝ} (c : ContinuousOn φ (Icc a b))
    (valid : ∀ t ∈ Icc a b, γ t ≠ P ∧ γ t ≠ Q ∧ Spin (cross P Q (γ t)) (φ t))
    (lo : φ a = x) (hi : φ b = y) {n : ℤ}
    (level : (x < 1/2+n ∧ 1/2+(n:ℝ) < y) ∨ (y < 1/2+n ∧ 1/2+(n:ℝ) < x)) :
    ∃ t ∈ Ioo a b, φ t = 1/2+n ∧ Inside P Q (γ t) := by
  have ia := left_mem_Icc.mpr ab
  have ib := right_mem_Icc.mpr ab
  subst x y
  have e : ∃ t ∈ Icc a b, φ t = 1/2+(n:ℝ) := by
    rcases level with h|h
    · exact isPreconnected_Icc.intermediate_value ia ib c ⟨h.1.le,h.2.le⟩
    exact isPreconnected_Icc.intermediate_value ib ia c ⟨h.1.le,h.2.le⟩
  obtain ⟨t,ht,et⟩ := e
  obtain ⟨m,k,h⟩ := valid t ht
  rw [et] at h
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,et,inside_of_half m k h⟩
  · rintro rfl
    rcases level with d|d <;> linarith
  · rintro rfl
    rcases level with d|d <;> linarith

end SquarePeg.Encounter
