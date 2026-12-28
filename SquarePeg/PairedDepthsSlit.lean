import SquarePeg.PairedDepthsRays
import SquarePeg.SupportCut
import SquarePeg.MirrorVector

/-!
# Selecting one support on a connected high-turn strip

Cut the two radial angles at a support direction in the open semicircle
clockwise from the first base mark. Their lifted difference is the actual
turn throughout the connected set.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Localization
open Set Real AlignedIncidence
open scoped ComplexConjugate

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O : ℂ} {d z : Circle}

private def slitPoint (d z : Circle) := z/d * Circle.exp π
private def slitArg (d z : Circle) := Complex.arg (slitPoint d z : ℂ)

private theorem slit_mem (ne : z ≠ d) : (slitPoint d z : ℂ) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff_arg.mpr ⟨fun e => ?_,Circle.coe_ne_zero _⟩
  have h := Circle.exp_arg (slitPoint d z)
  rw [e,slitPoint] at h
  exact ne (div_eq_one.mp (mul_right_cancel (h.symm.trans (one_mul (Circle.exp π)).symm)))

private theorem slit_range (ne : z ≠ d) : slitArg d z ∈ Ioo (-π) π :=
  ⟨Complex.neg_pi_lt_arg _,(Complex.arg_le_pi _).lt_of_ne
    (Complex.mem_slitPlane_iff_arg.mp (slit_mem ne)).1⟩

private theorem slit_cont {X : Type*} [TopologicalSpace X] {S : Set X} {u : X → Circle}
    (cu : Continuous u) (avoid : ∀ x ∈ S, u x ≠ d) :
    ContinuousOn (fun x => slitArg d (u x)) S := by
  have c : Continuous (fun x => slitPoint d (u x)) :=
    (cu.div' continuous_const).mul continuous_const
  intro x hx
  exact ((Complex.continuousAt_arg (slit_mem (avoid x hx))).comp
    (f := fun y => (slitPoint d (u y) : ℂ)) (continuous_subtype_val.comp c).continuousAt).continuousWithinAt

private theorem slit_im (d z : Circle) :
    (slitPoint d z : ℂ).im = -(conj (d:ℂ) * (z:ℂ)).im := by
  rw [slitPoint,div_eq_mul_inv,Circle.coe_mul,Circle.coe_mul,Circle.coe_inv_eq_conj,
    Circle.coe_exp,Complex.exp_pi_mul_I,mul_neg_one,Complex.neg_im,mul_comm]

private theorem slit_sin (d z : Circle) :
    sin (slitArg d z) = -(conj (d:ℂ) * (z:ℂ)).im := by
  have e : Circle.exp (slitArg d z) = slitPoint d z := Circle.exp_arg _
  rw [← slit_im,← e,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]

private theorem slit_recovers (d z : Circle) :
    z = d * Circle.exp (slitArg d z + π) := by
  have e : Circle.exp (slitArg d z) = slitPoint d z := Circle.exp_arg _
  rw [Circle.exp_add,e,slitPoint,mul_assoc,← Circle.exp_add,← two_mul,
    Circle.exp_two_pi,mul_one,mul_div_cancel]

private theorem slit_height (d : Circle) (O P : ℂ) :
    height d O P = ‖P-O‖ * (-sin (slitArg d (bearing (P-O)))) := by
  rw [slit_sin,neg_neg]
  unfold height
  have h := congrArg Complex.im (congrArg (fun z => conj (d:ℂ)*z) (Exchange.radial (P-O)))
  dsimp only at h
  rw [mul_left_comm,Complex.im_ofReal_mul] at h
  exact h.symm

private theorem outward_turn (s : Setting γ ρ O) (p : ℝ × Circle) :
    bearing (γ (orbit p).2-O) / bearing (γ (orbit p).1-O) = Circle.exp (angle γ O p) := by
  have off : O ∉ range γ := fun h => s.inside.ne' ((s.bd _).mpr h)
  have flip (z : Circle) : bearing (O-γ z) = bearing (-1) * bearing (γ z-O) := by
    rw [← Mirror.bearing_mul (by simp) (sub_ne_zero.mpr
      (show γ z ≠ O from fun e => off ⟨z,e⟩)),neg_one_mul,neg_sub]
  rw [angle,turn_exp s.cont off,flip,flip,mul_div_mul_left_eq_div]
  rfl

private theorem slit_difference (d a b : Circle) :
    Circle.exp (slitArg d b - slitArg d a) = b / a := by
  rw [Circle.exp_sub,slitArg,slitArg,Circle.exp_arg,Circle.exp_arg,slitPoint,
    slitPoint,mul_div_mul_right_eq_div,div_div_div_cancel_right]

private theorem slit_base {a b d : Circle} (op : (b:ℂ) = -(a:ℂ))
    (hit : 0 < (conj (d:ℂ) * (a:ℂ)).im) (na : a ≠ d) (nb : b ≠ d)
    (ratio : b/a = Circle.exp π) : slitArg d b - slitArg d a = π := by
  have la : slitArg d a < 0 := Complex.arg_neg_iff.mpr (by rw [slit_im]; exact neg_neg_of_pos hit)
  have lb : 0 ≤ slitArg d b := Complex.arg_nonneg_iff.mpr (by
    rw [slit_im,op,mul_neg,Complex.neg_im,neg_neg]; exact hit.le)
  have h : slitArg d b - slitArg d a - π ∈ Ioc (-π) π :=
    ⟨by linarith,by linarith [(slit_range na).1,(slit_range nb).2]⟩
  have eq : Circle.exp (slitArg d b - slitArg d a - π) = 1 := by
    rw [Circle.exp_sub,slit_difference,ratio,div_self']
  have k := Circle.arg_exp h.1 h.2
  rw [eq,Circle.coe_one,Complex.arg_one] at k
  exact sub_eq_zero.mp k.symm

/-- The direction chosen at the half turn still separates the two marks
at every later turn on the strip. Neither sector labels nor a path in the
strip are required. -/
theorem select_ray (s : Setting γ ρ O) {ε : ℝ} {C} (c : Strip γ O ε C)
    {D : Finset Circle} {e : Circle → Circle} (cover : Covers D)
    (rays : ∀ d ∈ D, Ray γ O d (e d))
    (avoid : ∀ p ∈ C, ∀ d ∈ D, (orbit p).1 ≠ e d ∧ (orbit p).2 ≠ e d) :
    ∃ d ∈ D, ∀ p ∈ C, 0 < height d O (γ (orbit p).1) ∧ height d O (γ (orbit p).2) < 0 ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b = 2*π-angle γ O p ∧
        bearing (γ (orbit p).1-O) = d*Circle.exp a ∧
        bearing (γ (orbit p).2-O) = d*Circle.exp (-b) := by
  let A (p : ℝ × Circle) := bearing (γ (orbit p).1-O)
  let B (p : ℝ × Circle) := bearing (γ (orbit p).2-O)
  have off : O ∉ range γ := fun h => s.inside.ne' ((s.bd _).mpr h)
  have nz (z) : γ z-O ≠ 0 := sub_ne_zero.mpr (fun e => off ⟨z,e⟩)
  have ca : Continuous A := continuous_bearing
    ((s.cont.comp (continuous_fst.comp orbit_c)).sub continuous_const) (fun _ => nz _)
  have cb : Continuous B := continuous_bearing
    ((s.cont.comp (continuous_snd.comp orbit_c)).sub continuous_const) (fun _ => nz _)
  have clear (p) (hp : p ∈ C) (d) (hd : d ∈ D) : A p ≠ d ∧ B p ≠ d :=
    ⟨fun h => (avoid p hp d hd).1 ((rays d hd).unique _ h),
      fun h => (avoid p hp d hd).2 ((rays d hd).unique _ h)⟩
  obtain ⟨v,hv,base⟩ := c.base
  have ratio : B v / A v = Circle.exp π := (outward_turn s v).trans (congrArg Circle.exp base)
  have op : (B v:ℂ) = -(A v:ℂ) := by
    rw [(div_eq_iff_eq_mul.mp ratio),Circle.coe_mul,Circle.coe_exp,
      Complex.exp_pi_mul_I,neg_one_mul]
  obtain ⟨d,hd,hit⟩ := cover (A v) (B v) op
    (fun h => (clear v hv _ h).1 rfl) (fun h => (clear v hv _ h).2 rfl)
  have la (p) (hp : p ∈ C) := (clear p hp d hd).1
  have lb (p) (hp : p ∈ C) := (clear p hp d hd).2
  let F := fun p => slitArg d (B p) - slitArg d (A p) - angle γ O p
  have ct : Continuous (angle γ O) :=
    turn_c s.cont continuous_snd continuous_const continuous_fst (fun _ => off)
  have cf : ContinuousOn F C :=
    ((slit_cont cb lb).sub (slit_cont ca la)).sub ct.continuousOn
  have ef (p) (_ : p ∈ C) : Circle.exp (F p) = 1 := by
    have h : B p / A p = Circle.exp (angle γ O p) := outward_turn s p
    unfold F
    rw [Circle.exp_sub,slit_difference,h,div_self']
  have fv : F v = 0 := by
    unfold F
    rw [slit_base op hit (la _ hv) (lb _ hv) ratio,base,sub_self]
  refine ⟨d,hd,?_⟩
  intro p hp
  have eq := sub_eq_zero.mp ((Support.constant_exp c.connected.isPreconnected cf ef hp hv).trans fv)
  have h := (c.turns _ hp).1
  obtain ⟨al,au⟩ := slit_range (la p hp)
  obtain ⟨bl,bu⟩ := slit_range (lb p hp)
  have n : slitArg d (A p) < 0 := by linarith
  have m : 0 < slitArg d (B p) := by linarith
  refine ⟨?_,?_,slitArg d (A p)+π,π-slitArg d (B p),by linarith,by linarith,
    by linarith,slit_recovers _ _,?_⟩
  · rw [slit_height]
    exact mul_pos (norm_pos_iff.mpr (nz _)) (neg_pos.mpr (sin_neg_of_neg_of_neg_pi_lt n al))
  · rw [slit_height]
    exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr (nz _))
      (neg_neg_of_pos (sin_pos_of_pos_of_lt_pi m bu))
  have j : Circle.exp (-(π-slitArg d (B p))) = Circle.exp (slitArg d (B p)+π) := by
    rw [show -(π-slitArg d (B p)) = slitArg d (B p)+π-2*π by ring,Circle.exp_sub,
      Circle.exp_two_pi,div_one]
  rw [j]
  exact slit_recovers _ _

end SquarePeg.ArcReturn.PairedDepths.Localization
end
