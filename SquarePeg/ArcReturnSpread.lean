import SquarePeg.ArcReturnWidthBound
/-! The two interior images cannot both remain confined to small sets. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence RelativePhase
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O U V A B : ℂ} {r : ℝ}

theorem corner_motion (rp : 0 < r)
    (u : r ≤ ‖O-U‖) (v : r ≤ ‖O-V‖) (a : r ≤ ‖O-A‖) (b : r ≤ ‖O-B‖)
    (start : bearing (O-V) / bearing (O-U) = Circle.exp (0+π))
    (stop : bearing (O-B) / bearing (O-A) = Circle.exp (π/2+π)) :
    r ≤ √10 * dist (third A B) (third U V) ∨ r ≤ √10 * dist (fourth A B) (fourth U V) := by
  obtain ⟨_,q,s⟩ := polar_values start
  obtain ⟨z,_,t⟩ := polar_values stop
  simp only [cos_zero,sin_zero,add_zero,zero_sub,mul_neg,mul_one] at q s
  simp only [cos_pi_div_two,sin_pi_div_two,zero_add,sub_zero,mul_one] at z t
  by_contra! g
  have m := cost rp v u (w := ‖fourth U V-O‖) (by linarith only [q]) dist_nonneg g.1
  have n := cost rp a b z dist_nonneg g.2
  have w := skew_change (third U V-O) (fourth U V-O) (third A B-O) (fourth A B-O)
  rw [s,t,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at w
  rw [dist_eq_norm] at m n
  linarith only [w,m,n]

def FarInterior (ρ : ℂ → ℝ) (O : ℂ) (r : ℝ) :=
  {Z | 0 < ρ Z ∧ 5*r^2 ≤ ‖Z-O‖^2}

def CornerRegion (ρ : ℂ → ℝ) (O : ℂ) (r : ℝ) (W : ℂ) :=
  ∃ S : Set ℂ, IsCompact S ∧ IsConnected S ∧ S ⊆ FarInterior ρ O r ∧ W ∈ S ∧
    ∃ A ∈ S, ∃ B ∈ S, r ≤ √10 * dist A B

theorem forced_motion (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ)) (wrap : Essential ∅ (test γ ρ (1/2)))
    (o : 0 < ρ O) (rp : 0 < r) (clear : ∀ z, r ≤ ‖O - γ z‖) :
    ∃ p : PairSpace, Inner ρ 1 (γ p.1) (γ p.2) ∧
      bearing (O-γ p.2) / bearing (O-γ p.1) = Circle.exp (π+π/4) ∧
      (CornerRegion ρ O r (third (γ p.1) (γ p.2)) ∨
       CornerRegion ρ O r (fourth (γ p.1) (γ p.2))) := by
  let X := Icc (0:ℝ) (π/2)
  letI : ConnectedSpace ↥X := isConnected_iff_connectedSpace.mp
    (isConnected_Icc (by positivity : (0:ℝ) ≤ π/2))
  let t := fun p : ↥X × PairSpace => p.1.val + π
  have ct : Continuous t := (continuous_subtype_val.comp continuous_fst).add continuous_const
  have valid (p) : t p ∈ Ioo 0 (2*π) := by
    unfold t
    obtain ⟨h,l⟩ := p.1.property
    constructor <;> linarith [pi_pos]
  obtain ⟨C,k,n,yes,all⟩ := moving_angles c inj cr pos bd miss wrap one_pos
    (continuous_const (y := O)) ct (fun _ => o) valid
  let l : ↥X := ⟨0,le_rfl,by positivity⟩
  let h : ↥X := ⟨π/2,by positivity,le_rfl⟩
  let d : ↥X := ⟨π/4,by positivity,by linarith [pi_pos]⟩
  obtain ⟨u,mu⟩ := all l
  obtain ⟨v,mv⟩ := all h
  obtain ⟨p,mp⟩ := all d
  refine ⟨p,(yes _ mp).1,?_,?_⟩
  · rw [add_comm]
    exact (yes _ mp).2
  let Y := fun w : ↥X × PairSpace => third (γ w.2.1) (γ w.2.2)
  let Q := fun w : ↥X × PairSpace => fourth (γ w.2.1) (γ w.2.2)
  have inBoth (w) (m : w ∈ C) : Y w ∈ FarInterior ρ O r ∧ Q w ∈ FarInterior ρ O r := by
    obtain ⟨i,a⟩ := yes _ m
    have g := turn_far rp (clear w.2.1) (clear w.2.2) w.1.property a
    exact ⟨⟨i.1,g.1⟩,i.2.1,g.2⟩
  rcases corner_motion rp (clear u.1) (clear u.2) (clear v.1) (clear v.2)
      (yes _ mu).2 (yes _ mv).2 with i|i
  · left
    have cy : Continuous Y := by unfold Y third; fun_prop
    refine ⟨Y '' C,k.image cy,n.image _ cy.continuousOn,?_,⟨_,mp,rfl⟩,
      _,⟨_,mv,rfl⟩,_,⟨_,mu,rfl⟩,i⟩
    rintro _ ⟨_,m,rfl⟩
    exact (inBoth _ m).1
  right
  have cq : Continuous Q := by unfold Q fourth; fun_prop
  refine ⟨Q '' C,k.image cq,n.image _ cq.continuousOn,?_,⟨_,mp,rfl⟩,
    _,⟨_,mv,rfl⟩,_,⟨_,mu,rfl⟩,i⟩
  rintro _ ⟨_,m,rfl⟩
  exact (inBoth _ m).2

theorem square_of_small_regions (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) → Essential ∅ (test γ ρ (1/2)))
    (o : 0 < ρ O) (rp : 0 < r) (clear : ∀ z, r ≤ ‖O - γ z‖)
    (small : ∀ W, (1+√2)*r ≤ ‖O-W‖ → ¬ CornerRegion ρ O r W) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨p,_,a,g⟩ := forced_motion c inj cr pos bd miss (wrap miss) o rp clear
  rcases g with y|q
  · apply small _ _ y
    rw [diagonal_radius a]
    linarith [clear p.2, mul_le_mul_of_nonneg_left (clear p.1) (sqrt_nonneg 2)]
  apply small _ _ q
  have z := (corner_coordinates O (γ p.1) (γ p.2))
  have eq := diagonal_radius a
  rw [norm_sub_rev] at eq
  rw [norm_sub_rev O]
  have e : ‖fourth (γ p.1) (γ p.2)-O‖^2 = (‖O-γ p.1‖+√2*‖O-γ p.2‖)^2 := by
    have i := congrArg (fun x : ℝ => x^2) eq
    dsimp only at i
    have d : √2^2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination z.2.1 - z.1 + i + (‖O-γ p.1‖^2-‖O-γ p.2‖^2)*d
  have ge : (1+√2)*r ≤ ‖O-γ p.1‖+√2*‖O-γ p.2‖ := by
    linarith [clear p.1,mul_le_mul_of_nonneg_left (clear p.2) (sqrt_nonneg 2)]
  exact ge.trans (le_of_sq_le_sq e.ge (norm_nonneg _))

end SquarePeg.ArcReturn
