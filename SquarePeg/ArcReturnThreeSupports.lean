import SquarePeg.ArcReturnQuadrantTheorem

/-! Positive winding itself puts every positive point strictly inside
a supporting quadrant. The final geometric condition concerns Γ only. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}

def SupportsQuarter (G : Set ℂ) (X : ℂ) :=
  ∃ e : ℂ, e ≠ 0 ∧ ∀ T ∈ G, 0 ≤ (e*(T-X)).re ∧ 0 ≤ (e*(T-X)).im

theorem direction_hit (c : Continuous γ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) {Q : ℂ} (q : 0 < ρ Q) (b : Circle) :
    ∃ w, bearing (Q-γ w) = b := by
  have off : Q ∉ range γ := fun h => q.ne' ((bd _).mpr h)
  by_cases hit : b = bearing (Q-γ 1)
  · exact ⟨1,hit.symm⟩
  obtain ⟨t,ht,et⟩ := rot_reaches _ _ hit
  have ct : Continuous (turn γ 1 Q) :=
    turn_c c continuous_const continuous_const continuous_id (fun _ => off)
  have l : turn γ 1 Q 0 = 0 := by simp [turn,Mirror.change_const]
  have r : turn γ 1 Q 1 = 2*π := pos Q q _
  obtain ⟨s,_,es⟩ := intermediate_value_Icc zero_le_one ct.continuousOn
    (show 2*π*t ∈ Icc (turn γ 1 Q 0) (turn γ 1 Q 1) by
      rw [l,r]; exact ⟨(mul_pos two_pi_pos ht.1).le,
        (mul_lt_of_lt_one_right two_pi_pos ht.2).le⟩)
  have h := turn_exp (z := 1) c off s
  rw [es] at h
  refine ⟨rot 1 s,?_⟩
  unfold rot at et
  rwa [h,mul_div_cancel] at et

theorem strict_quadrant (c : Continuous γ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) {X : ℂ}
    (a : SupportsQuarter (range γ) X) : Quadrant γ ρ X := by
  obtain ⟨e,ne,side⟩ := a
  refine ⟨e,ne,side,?_⟩
  intro Q h
  let d := (1+Complex.I)/e
  have p : 0 < ‖d‖ := norm_pos_iff.mpr (div_ne_zero (by
    intro eq
    have z := congrArg Complex.re eq
    simp at z) ne)
  obtain ⟨w,eq⟩ := direction_hit c pos bd h (bearing d)
  have wp : 0 < ‖Q-γ w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun v =>
    h.ne' ((bd _).mpr ⟨w,v.symm⟩)))
  have u := Exchange.radial (Q-γ w)
  rw [eq] at u
  have j : e*d = 1+Complex.I := mul_div_cancel₀ _ ne
  have k : (‖d‖:ℂ)*(e*(Q-γ w)) = (‖Q-γ w‖:ℂ)*(1+Complex.I) := by
    rw [← j]
    linear_combination -(‖d‖:ℂ)*e*u + (‖Q-γ w‖:ℂ)*e*(Exchange.radial d)
  have r := congrArg Complex.re k
  have i := congrArg Complex.im k
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,Complex.add_re,
    Complex.add_im,zero_add,add_zero,zero_mul,sub_zero,mul_one] at r i
  have r1 : 0 < (e*(Q-γ w)).re := pos_of_mul_pos_right (by rw [Complex.mul_re,r]; exact wp) p.le
  have i1 : 0 < (e*(Q-γ w)).im := pos_of_mul_pos_right (by rw [Complex.mul_im,i]; exact wp) p.le
  have s := side _ (mem_range_self w)
  rw [show e*(Q-X) = e*(Q-γ w) + e*(γ w-X) by ring,Complex.add_re,Complex.add_im]
  exact ⟨add_pos_of_pos_of_nonneg r1 s.1,add_pos_of_pos_of_nonneg i1 s.2⟩

theorem square_of_three_supports (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2)))
    {X Y Z : ℂ} (x : X ∈ range γ) (y : Y ∈ range γ) (z : Z ∈ range γ)
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z)
    (a : SupportsQuarter (range γ) X) (b : SupportsQuarter (range γ) Y)
    (d : SupportsQuarter (range γ) Z) :
    Exchange.HasCenteredSquare (range γ) :=
  square_three_supports c inj cr pos bd wrap x y z xy xz yz
    (strict_quadrant c pos bd a) (strict_quadrant c pos bd b) (strict_quadrant c pos bd d)

end SquarePeg.ArcReturn
