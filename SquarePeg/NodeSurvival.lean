import SquarePeg.NodeTime
import SquarePeg.ActionEscape

/-!
# Finitely long deformations suffice

The time, then the number of small residues, can be chosen in that
order. This does not require uniform control of the derivative of the
deformation as the number of residues increases.
-/
noncomputable section
namespace SquarePeg.PegScale.Node
open Real Set Filter Topology

variable {T c a k : ℝ}

def Crosses (T b c k : ℝ) : Prop :=
  ∃ (t v : ℝ) (f : ℝ → ℝ), t ∈ Icc 0 T ∧ 0 < v ∧
    ContinuousOn f (Icc 0 t) ∧ f 0 ≤ 0 ∧ b-c ≤ v*f t ∧
    ∀ x ∈ Ioo 0 t, 0 < f x → v*f x < b-c →
      ∃ d ≤ 2*(b-v*f x+k*c)/v, HasDerivAt f d x

theorem no_crossing {b : ℝ} (hc : 0 < c) (hk : 0 ≤ k)
    (bc : c < b) (room : exp (2*T)*((1+k)*c) < b+k*c) :
    ¬ Crosses T b c k := by
  rintro ⟨t,v,f,⟨pt,lt⟩,pv,cf,fs,ft,df⟩
  have r := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (show 2*t ≤ 2*T by linarith)) (show 0 ≤ (1+k)*c by positivity)) room
  exact (not_le.mpr (no_exit pt pv hc hk bc r cf fs df)) ft

theorem small_no_crossing (T : ℝ) (hk : 0 ≤ k) :
    ∃ ε > 0, ∀ c, 0 < c → c < ε →
      ∀ b, √c ≤ b → ¬ Crosses T b c k := by
  let A := exp (2*T)*(1+k)+1
  have hA : 1 < A := lt_add_of_pos_left _ (by positivity)
  have pA : 0 < A := by linarith
  refine ⟨1/A^2,by positivity,?_⟩
  intro c pc hc b hb
  have sq : (A*c)^2 < (√c)^2 := by
    rw [Real.sq_sqrt pc.le, mul_pow]
    have e := (lt_div_iff₀ (sq_pos_of_pos pA)).mp hc
    nlinarith [mul_lt_mul_of_pos_right e pc]
  have u : A*c < √c := by
    by_contra! w
    exact (not_le.mpr sq) (pow_le_pow_left₀ (sqrt_nonneg _) w 2)
  have v := mul_lt_mul_of_pos_right hA pc
  have m := mul_nonneg hk pc.le
  apply no_crossing pc hk (by linarith)
  unfold A at u
  linarith

theorem many_no_crossing (T : ℝ) (pa : 0 < a) (hk : 0 ≤ k) :
    ∀ᶠ N : ℕ in atTop, ∀ b, √(2*a/N) ≤ b → ¬ Crosses T b (2*a/N) k := by
  obtain ⟨ε,pe,h⟩ := small_no_crossing T hk
  obtain ⟨n,hn⟩ := exists_nat_gt (2*a/ε)
  filter_upwards [eventually_ge_atTop n] with N hN
  have r : 2*a/ε < (N : ℝ) := hn.trans_le (by exact_mod_cast hN)
  have np : 0 < (N : ℝ) := lt_trans (by positivity) r
  apply h _ (by positivity)
  rw [div_lt_iff₀ np,mul_comm ε]
  exact (div_lt_iff₀ pe).mp r

end SquarePeg.PegScale.Node
