import SquarePeg.ArcReturnAngular

/-! A four-ray certificate at each interior origin under square exclusion. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence RelativePhase
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O U V Q e : ℂ} {r a b : ℝ}

def diagonalTurn : ℂ := (Circle.exp (π+π/4):ℂ)

theorem radial_extension (c : Continuous γ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (q : 0 < ρ Q)
    (rp : 0 < r) (en : ‖e‖ = 1) (ray : Q-O = (r:ℂ)*e) :
    ∃ t : ℝ, r < t ∧ ∃ z, γ z-O = (t:ℂ)*e := by
  have ne : Q ≠ O := sub_ne_zero.mp (ray.symm ▸
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr rp.ne')
      (norm_ne_zero_iff.mp (en.symm ▸ one_ne_zero)) : (r:ℂ)*e ≠ 0))
  obtain ⟨w,eq⟩ := direction_hit c pos bd q (Circle.exp π * bearing (Q-O))
  have n : Q ≠ γ w := fun v => q.ne' ((bd _).mpr ⟨_,v.symm⟩)
  obtain ⟨k,hk,g⟩ := beyond ne n ((div_eq_iff_eq_mul).mpr eq)
  exact ⟨k*r,lt_mul_of_one_lt_left rp hk,w,by rw [g,add_sub_cancel_left,ray,
    Complex.ofReal_mul,mul_assoc]⟩

theorem diagonal_fourth : (1+Complex.I)*diagonalTurn = -Complex.I*(↑(√2):ℂ) := by
  rw [diagonalTurn,Circle.exp_add,Circle.coe_mul,Circle.coe_exp,Complex.exp_pi_mul_I,
    Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    cos_pi_div_four,sin_pi_div_four,Complex.ofReal_div,Complex.ofReal_ofNat]
  linear_combination -(↑(√2):ℂ)/2 * Complex.I_sq

theorem diagonal_corners (u : U-O = (a:ℂ)*e) (v : V-O = (b:ℂ)*(diagonalTurn*e)) :
    third U V-O = (↑(√2*a+b):ℂ)*(Complex.I*diagonalTurn*e) ∧
    fourth U V-O = (↑(a+√2*b):ℂ)*(-Complex.I*e) := by
  constructor
  · rw [third,Complex.ofReal_add,Complex.ofReal_mul]
    have h : (↑(√2):ℂ)*Complex.I*diagonalTurn = 1-Complex.I := diagonal_rotation
    linear_combination (1-Complex.I)*u + Complex.I*v - (a:ℂ)*e*h
  · rw [fourth,Complex.ofReal_add,Complex.ofReal_mul]
    linear_combination -Complex.I*u + (1+Complex.I)*v + (b:ℂ)*e*diagonal_fourth

def FourRays (γ : Circle → ℂ) (O : ℂ) :=
  ∃ (e : ℂ) (a b d f : ℝ) (u v y q : Circle),
    ‖e‖ = 1 ∧ 0 < a ∧ 0 < b ∧ √2*a+b < d ∧ a+√2*b < f ∧
    γ u-O = (a:ℂ)*e ∧ γ v-O = (b:ℂ)*(diagonalTurn*e) ∧
    γ y-O = (d:ℂ)*(Complex.I*diagonalTurn*e) ∧ γ q-O = (f:ℂ)*(-Complex.I*e)

theorem four_rays (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ)) (wrap : Essential ∅ (test γ ρ (1/2)))
    (o : 0 < ρ O) : FourRays γ O := by
  obtain ⟨C,k,h,_⟩ := angular_carrier c inj cr pos bd miss wrap o
    (show 0 < π + π/4 by positivity) (by linarith [pi_pos])
  obtain ⟨p,m,i,j,_⟩ := k.prescribe c inj cr bd miss true true
    (continuous_const (y := (0:ℝ)))
  simp only [signOf,if_true,one_mul,fy,fq] at i j
  let D := -(bearing (O-γ p.1):ℂ)
  have en : ‖D‖ = 1 := by simp [D]
  have fn : ‖diagonalTurn‖ = 1 := Circle.norm_coe _
  have ap (z : Circle) : 0 < ‖O-γ z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun g =>
    o.ne' ((bd O).mpr ⟨z,g.symm⟩)))
  have u : γ p.1-O = (↑‖O-γ p.1‖:ℂ)*D := by
    rw [show D = -(bearing (O-γ p.1):ℂ) from rfl,mul_neg,Exchange.radial,neg_sub]
  have v : γ p.2-O = (↑‖O-γ p.2‖:ℂ)*(diagonalTurn*D) := by
    have g := Exchange.radial (O-γ p.2)
    rw [(div_eq_iff_eq_mul).mp (h p m),Circle.coe_mul] at g
    unfold D diagonalTurn
    rw [mul_neg,mul_neg,g,neg_sub]
  obtain ⟨y,q⟩ := diagonal_corners u v
  obtain ⟨d,dl,x,hx⟩ := radial_extension c pos bd i
    (add_pos (mul_pos (by positivity) (ap p.1)) (ap p.2))
    (by rw [norm_mul,norm_mul,Complex.norm_I,fn,en,one_mul,one_mul]) y
  obtain ⟨f,fl,z,hz⟩ := radial_extension c pos bd j
    (add_pos (ap p.1) (mul_pos (by positivity) (ap p.2)))
    (by rw [norm_mul,norm_neg,Complex.norm_I,en,one_mul]) q
  exact ⟨D,_,_,d,f,p.1,p.2,x,z,en,ap _,ap _,dl,fl,u,v,hx,hz⟩


def FarPair (γ : Circle → ℂ) (O : ℂ) (r : ℝ) :=
  ∃ (e : ℂ) (d f : ℝ) (y q : Circle), ‖e‖ = 1 ∧
    (1+√2)*r < d ∧ (1+√2)*r < f ∧
    γ y-O = (d:ℂ)*((Circle.exp (π/4):ℂ)*e) ∧ γ q-O = (f:ℂ)*e

theorem FourRays.far (h : FourRays γ O) (clear : ∀ z, r ≤ ‖O-γ z‖) : FarPair γ O r := by
  obtain ⟨e,a,b,d,f,u,v,y,q,n,ap,bp,dl,fl,l,k,x,z⟩ := h
  have al := clear u
  have bl := clear v
  rw [norm_sub_rev,l,norm_mul,n,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap,mul_one] at al
  rw [norm_sub_rev,k,norm_mul,norm_mul,n,diagonalTurn,Circle.norm_coe,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos bp,one_mul,mul_one] at bl
  refine ⟨-Complex.I*e,d,f,y,q,by rw [norm_mul,norm_neg,Complex.norm_I,n,one_mul],?_,?_,?_,z⟩
  · linarith [mul_le_mul_of_nonneg_left al (sqrt_nonneg 2)]
  · linarith [mul_le_mul_of_nonneg_left bl (sqrt_nonneg 2)]
  rw [x,diagonalTurn,Circle.exp_add,Circle.coe_mul,Circle.coe_exp π,Complex.exp_pi_mul_I]
  ring

theorem square_of_no_far_pair (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) → Essential ∅ (test γ ρ (1/2)))
    (o : 0 < ρ O) (clear : ∀ z, r ≤ ‖O-γ z‖) (cap : ¬ FarPair γ O r) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  exact cap ((four_rays c inj cr pos bd miss (wrap miss) o).far clear)

end SquarePeg.ArcReturn
