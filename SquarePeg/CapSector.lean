import SquarePeg.OutwardRay
import SquarePeg.ReturnBand

/-! A connected family of predictions in a sixty-degree sector based
at the same observer. The estimates use the excess over the four marks. -/
noncomputable section
namespace SquarePeg.CapSector
open Set Real AlignedIncidence OutwardRay
open scoped unitInterval

theorem bounds {q c : ℂ} {θ M N m : ℝ}
    (dir : Circle.exp θ = bearing (q - (M : ℂ)))
    (lo : 0 ≤ θ) (hi : θ ≤ π / 3) (bound : ‖q‖ ≤ N) (mid : ‖c‖ ≤ m) :
    ‖q - (M : ℂ)‖ ≤ 2 * (N - M) ∧ M - m ≤ ‖q-c‖ := by
  have cos : 1/2 ≤ Real.cos θ := by
    rcases hi.eq_or_lt with eq|lt
    · rw [eq,cos_pi_div_three]
    linarith [cos_pi_div_three,cos_lt_cos_of_nonneg_of_le_pi lo
      (show π / 3 ≤ π by linarith [pi_pos]) lt]
  have rad : (‖q - (M : ℂ)‖ : ℂ) * (bearing (q - (M : ℂ)) : ℂ) = q - (M : ℂ) :=
    Complex.norm_mul_exp_arg_mul_I _
  have eq := congrArg Complex.re rad
  rw [← dir, Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.sub_re, Complex.ofReal_re] at eq
  have pos := norm_nonneg (q - (M : ℂ))
  have half := mul_le_mul_of_nonneg_left cos pos
  have tri := norm_add_le (q-c) c
  rw [sub_add_cancel] at tri
  constructor <;> linarith only [pos,eq,half,tri,mid,bound,Complex.re_le_norm q]

variable {K : Type*} [MetricSpace K] [CompactSpace K] [PreconnectedSpace K]
  {C Q : K → ℂ} {V : K → ℝ} {M N m : ℝ}

/-- t runs from the outward radial direction to 60 degrees. -/
theorem sector (cc : Continuous C) (cv : Continuous V)
    (left : ∀ k, (C k).re < M) (miss : ∀ k, Q k ≠ (M : ℂ))
    (phase : ∀ k, Circle.exp (V k * π / 180) =
      bearing (C k - (M : ℂ)) / bearing (Q k - (M : ℂ)))
    (a b : K) (low : V a ≤ 90) (behind : (Q a).re < M) (high : 270 ≤ V b)
    (qmax : ∀ k, ‖Q k‖ ≤ N) (cmax : ∀ k, ‖C k‖ ≤ m) :
    ∃ S : Set (K × I), IsCompact S ∧ IsConnected S ∧ Prod.snd '' S = univ ∧
      ∀ x ∈ S, Circle.exp ((x.2:ℝ) * (π / 3)) = bearing (Q x.1 - (M : ℂ)) ∧
        0 < ‖Q x.1 - (M : ℂ)‖ ∧ ‖Q x.1 - (M : ℂ)‖ ≤ 2 * (N - M) ∧
        M - m ≤ ‖Q x.1 - C x.1‖ := by
  let F (x : K × I) := angle M (C x.1) (V x.1) - (x.2:ℝ) * (π / 3)
  have cf : Continuous F := ((angle_continuous cc cv left).comp continuous_fst).sub
    ((continuous_subtype_val.comp continuous_snd).mul continuous_const)
  have rng (t : I) : (t:ℝ) * (π / 3) ∈ Icc (0:ℝ) (π / 3) :=
    ⟨mul_nonneg t.2.1 (by positivity),mul_le_of_le_one_left (by positivity) t.2.2⟩
  have neg (t : I) : F (b,t) < 0 :=
    sub_neg.mpr ((angle_signs (left a) (left b) low high).2.trans_le (rng t).1)
  have pos (t : I) : 0 < F (a,t) := by
    have h := (semicircle_bounds (left a) (left b) behind (phase a) low
      (le_refl (360:ℝ))).1
    exact sub_pos.mpr ((rng t).2.trans_lt (by linarith [pi_pos]))
  obtain ⟨S,c,k,all,zero⟩ := ReturnBand.across_observers cf b a neg pos
  refine ⟨S,c,k,all,?_⟩
  intro x hx
  have e : angle M (C x.1) (V x.1) = (x.2:ℝ) * (π / 3) := sub_eq_zero.mp (zero x hx)
  have dir := angle_exp (left x.1) (phase x.1)
  rw [e] at dir
  exact ⟨dir,norm_pos_iff.mpr (sub_ne_zero.mpr (miss _)),
    bounds dir (rng x.2).1 (rng x.2).2 (qmax _) (cmax _)⟩

end SquarePeg.CapSector
