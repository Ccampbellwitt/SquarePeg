import SquarePeg.ArcReturnRingBound

/-! The angular separator and the 225 degree radius inequality. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence RelativePhase
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O U V : ℂ} {r θ : ℝ}

theorem angular_carrier (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ)) (wrap : Essential ∅ (test γ ρ (1/2)))
    (o : 0 < ρ O) (lo : 0 < θ) (hi : θ < 2*π) :
    ∃ C, PhaseSet γ ρ C ∧ (∀ p ∈ C, bearing (O-γ p.2) / bearing (O-γ p.1) = Circle.exp θ) ∧
      AllSectors γ ρ C := by
  have off : O ∉ range γ := fun e => o.ne' ((bd _).mpr e)
  let L := fun p : ℝ × Circle => turn γ p.2 O p.1 - θ
  have cl : Continuous L := (turn_c c continuous_snd continuous_const continuous_fst
    (fun _ => off)).sub continuous_const
  have a (z : Circle) : L (0,z) < 0 := by simp [L,turn,Mirror.change_const,lo]
  have b (z : Circle) : 0 < L (1,z) := sub_pos.mpr ((pos O o z).symm ▸ hi)
  obtain ⟨C,k,h⟩ := front c inj cr bd miss wrap cl a b
  refine ⟨C,k,?_,k.sectors c inj cr bd miss⟩
  intro p hp
  obtain ⟨v,_,eq,g⟩ := h p hp
  have t : turn γ p.1 O v = θ := sub_eq_zero.mp g
  rw [eq,← turn_exp c off,t]

theorem diagonal_rotation :
    (↑(√2) : ℂ)*Complex.I*(Circle.exp (π + π/4):ℂ) = 1-Complex.I := by
  have d : (↑(√2) : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]
  rw [Circle.exp_add,Circle.coe_mul,Circle.coe_exp,Complex.exp_pi_mul_I,Circle.coe_exp,
    Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,cos_pi_div_four,
    sin_pi_div_four,Complex.ofReal_div,Complex.ofReal_ofNat]
  linear_combination -(Complex.I + Complex.I^2)/2 * d - Complex.I_sq

theorem diagonal_radius (h : bearing (O-V) / bearing (O-U) = Circle.exp (π + π/4)) :
    ‖O-third U V‖ = √2*‖O-U‖ + ‖O-V‖ := by
  have a := Exchange.radial (O-U)
  have b := Exchange.radial (O-V)
  have e : O-third U V = (↑(√2*‖O-U‖ + ‖O-V‖):ℂ) * Complex.I * (bearing (O-V):ℂ) := by
    rw [Complex.ofReal_add,Complex.ofReal_mul,third]
    rw [(div_eq_iff_eq_mul).mp h,Circle.coe_mul] at b ⊢
    linear_combination (Complex.I-1)*a - Complex.I*b -
      (↑‖O-U‖:ℂ)*(bearing (O-U):ℂ)*diagonal_rotation
  rw [e,norm_mul,norm_mul,Complex.norm_I,Circle.norm_coe,mul_one,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem square_of_annulus (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) → Essential ∅ (test γ ρ (1/2)))
    (o : 0 < ρ O) (rp : 0 < r) (clear : ∀ z, r ≤ ‖O - γ z‖)
    (cap : ∀ z, ‖O - γ z‖ ≤ (1+√2)*r) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨C,k,h,_⟩ := angular_carrier c inj cr pos bd miss (wrap miss) o
    (show 0 < π + π/4 by positivity) (by linarith [pi_pos])
  obtain ⟨p,m,i,_,_⟩ := k.prescribe c inj cr bd miss true true
    (continuous_const (y := (0:ℝ)))
  simp only [signOf,if_true,one_mul,fy] at i
  have w : (1+√2)*r ≤ ‖O - third (γ p.1) (γ p.2)‖ := by
    rw [diagonal_radius (h p m),add_mul,one_mul,add_comm r]
    exact add_le_add (mul_le_mul_of_nonneg_left (clear p.1) (sqrt_nonneg _)) (clear p.2)
  have ne := sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) w))
  obtain ⟨z,gt⟩ := farther_boundary c pos bd i ne
  exact (not_le.mpr gt) ((cap z).trans w)

end SquarePeg.ArcReturn
