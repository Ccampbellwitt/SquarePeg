import SquarePeg.HullFrame

/-!
# A mark on the actual open diagonal

On the zero-sum family normalize the turn lift at B by its
integer label n. The endpoints of the positive arc B to C now
give exactly −1/4 and −3/4. A reading of −1/2 gives a genuine
mark on open PD, distinct from B,C,D.
-/
noncomputable section
namespace SquarePeg.Hull
open Set Filter Topology Real AlignedIncidence

variable {T : Type*} [TopologicalSpace T] {γ : ℝ → ℂ} {k : Chart γ}
  {b c d : T → ℝ} {p : T → ℂ} {n : ℤ}

/-- Here b is lifted *before* c, consistently with Frame. The
diagonal phase U_D has its integer offset n removed. -/
def phase (k : Chart γ) (b c d : T → ℝ) (p : T → ℂ) (n : ℤ) (t : T) :=
  k.χ (p t) (γ (b t)) - k.χ (γ (c t)) (γ (d t)) + (d t-c t) - n

structure ZeroSum (k : Chart γ) (b c d : T → ℝ) (p : T → ℂ) (n : ℤ) : Prop
    extends Frame k b c d p where
  alpha : ∀ z, k.α (γ z) = Circle.exp (2*π*z)
  swap : ∀ t, k.χ (γ (d t)) (γ (c t)) = k.χ (γ (c t)) (γ (d t)) + 1/2 - (d t-c t)
  prev : ∀ t, k.χ (p t) (γ (b t)) - k.χ (p t) (γ (c t)) - 1/4 = n
  opp : ∀ t, k.χ (γ (d t)) (γ (c t)) - k.χ (γ (d t)) (γ (b t)) - 1/4 = -(n:ℝ)

namespace ZeroSum
variable (a : ZeroSum k b c d p n)
include a in
theorem dc (t : T) : γ (d t) ≠ γ (c t) :=
  (a.toFrame.sep (a.ord t).2.1 (by linarith [(a.ord t).1,(a.ord t).2.2])).symm

include a in
theorem away (t : T) (z : ℝ) (hz : z ∈ Icc (b t) (c t)) : γ z ≠ γ (d t) :=
  a.toFrame.sep (hz.2.trans_lt (a.ord t).2.1) (by linarith [hz.1,(a.ord t).2.2])

include a in
theorem phase_cont : Continuous (phase k b c d p n) := by
  have u := k.cont_comp a.cg a.cp a.cb a.mem (fun t => a.off t _)
  have v := k.cont_comp a.cg (a.cg.comp a.cc) a.cd (fun _ => k.boundary _) a.dc
  exact ((u.sub v).add (a.cd.sub a.cc)).sub continuous_const

include a in
theorem phase_lift (t : T) :
    Circle.exp (2*π*phase k b c d p n t) = k.α (γ (d t))/k.α (p t) := by
  have e : γ (b t) - p t = γ (d t) - γ (c t) := by rw [a.B,a.D]; ring
  have off : Circle.exp (2*π*(n:ℝ)) = 1 := Circle.exp_eq_one.mpr ⟨n,by ring⟩
  rw [phase,mul_sub,Circle.exp_sub,off,div_one,mul_add,Circle.exp_add,
      mul_sub,Circle.exp_sub,k.lift _ (a.mem t) _ (a.off _ _).symm,
      k.lift _ (k.boundary _) _ (a.dc t).symm,e,a.alpha,a.alpha,
      mul_sub,Circle.exp_sub]
  rw [div_div_div_comm,div_self',one_div,inv_div,mul_comm,div_mul_div_cancel]

def mark (k : Chart γ) (b c d : T → ℝ) (p : T → ℂ) (n : ℤ) (t : T) (z : ℝ) :=
  k.χ (p t) (γ z) - k.χ (γ (d t)) (γ z) - phase k b c d p n t

include a in
theorem left (t : T) : mark k b c d p n t (b t) = -1/4 := by
  unfold mark phase
  linarith [a.swap t,a.opp t]

include a in
theorem right (t : T) : mark k b c d p n t (c t) = -3/4 := by
  unfold mark phase
  linarith [a.swap t,a.prev t]

def window : Window γ b c p (γ ∘ d) where
  lo := a.cb
  hi := a.cc
  ord t := (a.ord t).1.le
  angle := mark k b c d p n
  cont := by
    have u := k.cont_pair (l := b) (h := c) a.cg a.cp a.mem (fun t z _ => a.off t z)
    have v := k.cont_pair (l := b) (h := c) a.cg (a.cg.comp a.cd)
      (fun _ => k.boundary _) a.away
    exact (u.sub v).sub (a.phase_cont.comp continuous_fst).continuousOn
  avoids t z hz := ⟨a.off _ _,a.away t z hz⟩
  lift t z hz := chord_lift (k.lift _ (a.mem t) z (a.off _ _).symm)
    (k.lift _ (k.boundary _) z (a.away t z hz).symm) (a.phase_lift t)
  left t := by rw [a.left,abs_of_neg (by norm_num : (-1/4:ℝ)<0)]; norm_num
  right t := by rw [a.right,abs_of_neg (by norm_num : (-3/4:ℝ)<0)]; norm_num

end ZeroSum
end SquarePeg.Hull
