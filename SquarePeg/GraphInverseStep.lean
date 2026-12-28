import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Inverting a square construction on a Lipschitz graph

The graph marks are (u,g u) and (r,g r). Their two predicted corners
are X and Y. Fixing the ordinate of Y reduces inversion to a strictly
increasing scalar map. A strict inequality at the other predicted
corner gives a forward displacement with a controlled slope.
-/

noncomputable section
namespace SquarePeg.GraphInverseStep

def X (g : ℝ → ℝ) (u r : ℝ) : ℝ × ℝ :=
  (u + g r - g u, u - r + g u)

def Y (g : ℝ → ℝ) (u r : ℝ) : ℝ × ℝ :=
  (r + g r - g u, u - r + g r)

variable {g : ℝ → ℝ} {m k t v u r u' r' : ℝ}

def slice (g : ℝ → ℝ) (y r : ℝ) := r + g r - g (y + r - g r)

/-- Elimination of u gives a lower bound independent of the ordinate. -/
theorem slice_bound (hm : 0 ≤ m)
    (lip : ∀ a b, |g a - g b| ≤ m * |a - b|) (y : ℝ) {a b : ℝ} (ab : a ≤ b) :
    (1 - 2*m - m^2) * (b-a) ≤ slice g y b - slice g y a := by
  have h := lip b a
  rw [abs_of_nonneg (sub_nonneg.mpr ab),abs_le] at h
  have bound : |(y + b - g b) - (y + a - g a)| ≤ (1+m) * (b-a) := by
    rw [abs_le]
    constructor <;> linarith only [ab,h.1,h.2]
  have upper := (abs_le.mp ((lip _ _).trans (mul_le_mul_of_nonneg_left bound hm))).2
  unfold slice
  linarith only [h.1,upper]

/-- The inverse exists on the whole plane and is unique. -/
theorem inverse_unique (hm : 0 ≤ m) (small : 0 < 1 - 2*m - m^2)
    (lip : ∀ a b, |g a - g b| ≤ m * |a - b|) (W : ℝ × ℝ) :
    ∃! z : ℝ × ℝ, Y g z.1 z.2 = W := by
  have lg : LipschitzWith ⟨m,hm⟩ g := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro a b
    rw [Real.dist_eq,Real.dist_eq]
    exact lip a b
  have cg := lg.continuous
  let f := slice g W.2
  have cf : Continuous f := by unfold f slice; fun_prop
  have mono : StrictMono f := by
    intro a b ab
    exact sub_pos.mp ((mul_pos small (sub_pos.mpr ab)).trans_le
      (slice_bound hm lip W.2 ab.le))
  let d := (W.1 - f 0) / (1 - 2*m - m^2)
  have ed : (1 - 2*m - m^2) * d = W.1 - f 0 :=
    mul_div_cancel₀ _ small.ne'
  have hit : ∃ q, f q = W.1 := by
    rcases le_total 0 d with h|h
    · have step : (1 - 2*m - m^2) * (d-0) ≤ f d - f 0 := slice_bound hm lip W.2 h
      have pos := mul_nonneg small.le h
      obtain ⟨q,_,hq⟩ := intermediate_value_Icc h cf.continuousOn
        (show W.1 ∈ Set.Icc (f 0) (f d) from
          ⟨by linarith only [ed,pos],by linarith only [ed,step]⟩)
      exact ⟨q,hq⟩
    · have step : (1 - 2*m - m^2) * (0-d) ≤ f 0 - f d := slice_bound hm lip W.2 h
      have neg := mul_nonpos_of_nonneg_of_nonpos small.le h
      obtain ⟨q,_,hq⟩ := intermediate_value_Icc h cf.continuousOn
        (show W.1 ∈ Set.Icc (f d) (f 0) from
          ⟨by linarith only [ed,step],by linarith only [ed,neg]⟩)
      exact ⟨q,hq⟩
  obtain ⟨q,hq⟩ := hit
  refine ⟨(W.2 + q - g q,q),Prod.ext hq (by dsimp [Y]; ring),?_⟩
  rintro ⟨s,w⟩ e
  have ex : w + g w - g s = W.1 := congrArg Prod.fst e
  have ey : s - w + g w = W.2 := congrArg Prod.snd e
  have es : W.2 + w - g w = s := by linarith only [ey]
  have ew : w = q := mono.injective (by
    rw [hq]
    unfold f slice
    rwa [es])
  subst w
  exact Prod.ext es.symm rfl

/-- Two secant bounds suffice. The two coordinates of the displacement
are b−a and a. We control them without dividing by either secant length. -/
private theorem advance {a b c d : ℝ}
    (hm : 0 ≤ m) (small : 0 < 1 - 2*m - m^2)
    (hc : |c| ≤ m * |a|) (hd : |d| ≤ m * |b|)
    (eq : 2*a = b+d) (pos : 0 < b-a+c) :
    0 < b-a ∧ (1-m)*(b-a) ≤ (1+m)*a := by
  have one : m < 1 := by linarith only [small,sq_nonneg m]
  have bp : 0 < b := by
    by_contra! nb
    rw [abs_of_nonpos nb,abs_le] at hd
    have na : a ≤ 0 := by
      linarith only [eq,hd.2,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr one.le) nb]
    rw [abs_of_nonpos na,abs_le] at hc
    have lo : (1+m)*b ≤ 2*a := by linarith only [eq,hd.1]
    have h := mul_le_mul_of_nonneg_left lo (add_nonneg zero_le_one hm)
    linarith only [h,pos,hc.2,mul_nonpos_of_nonneg_of_nonpos small.le nb]
  rw [abs_of_pos bp,abs_le] at hd
  constructor
  · linarith only [eq,hd.2,mul_pos (sub_pos.mpr one) bp]
  · linarith only [eq,hd.1]

/-- If Q has second coordinate strictly greater than the graph value and P is represented by Y, the
corresponding X strictly increases both abscissa and tilted height. -/
theorem inverse_step (hm : 0 ≤ m) (small : 0 < 1 - 2*m - m^2)
    (hk : k*(1+m) < 1-m)
    (lip : ∀ a b, |g a - g b| ≤ m * |a - b|)
    (base : r = u - (v - g u)) (inside : g r < g u - (u-t))
    (inv : Y g u' r' = (t - (v - g u), v - (u-t))) :
    t < (X g u' r').1 ∧ v - k*t < (X g u' r').2 - k*(X g u' r').1 := by
  have ex : r' + g r' - g u' = t - (v - g u) := congrArg Prod.fst inv
  have ey : u' - r' + g r' = v - (u-t) := congrArg Prod.snd inv
  have eq : 2*(r'-r) = (u'-u) + (g u'-g u) := by linarith only [ex,ey,base]
  have pos : 0 < (u'-u) - (r'-r) + (g r'-g r) := by linarith only [ey,base,inside]
  obtain ⟨dx,slope⟩ := advance hm small (lip r' r) (lip u' u) eq pos
  have inc : k*((u'-u)-(r'-r)) < r'-r := by
    by_contra! bad
    linarith only [mul_lt_mul_of_pos_right hk dx,slope,
      mul_le_mul_of_nonneg_left bad (add_nonneg zero_le_one hm)]
  have hx : (X g u' r').1 = t + ((u'-u)-(r'-r)) := by
    dsimp [X]
    linarith only [ex,base]
  have hy : (X g u' r').2 = v + (r'-r) := by
    dsimp [X]
    linarith only [eq,base]
  rw [hx,hy]
  exact ⟨by linarith only [dx],by linarith only [inc]⟩

/-- No preimage assumption is needed for a graph defined on the real line. -/
theorem exists_inverse_step (hm : 0 ≤ m) (small : 0 < 1 - 2*m - m^2)
    (hk : k*(1+m) < 1-m)
    (lip : ∀ a b, |g a - g b| ≤ m * |a - b|)
    (base : r = u - (v - g u)) (inside : g r < g u - (u-t)) :
    ∃ u' r', Y g u' r' = (t - (v - g u), v - (u-t)) ∧
      t < (X g u' r').1 ∧ v - k*t < (X g u' r').2 - k*(X g u' r').1 := by
  obtain ⟨⟨s,w⟩,h,_⟩ := inverse_unique hm small lip (t - (v - g u), v - (u-t))
  exact ⟨s,w,h,inverse_step hm small hk lip base inside h⟩

end SquarePeg.GraphInverseStep
