import SquarePeg.SecantNoncollapse

namespace SquarePeg

def cutoffDefect (f g L : ℝ → ℝ) (a : ℝ) : ℝ :=
  f (a+L a)-L a-g (a+L a+f (a+L a)-f a)

theorem local_positive_cutoff (F G g L : ℝ → ℝ) (e K J A : ℝ)
    (he : 0 ≤ e) (he1 : e < 1) (hA : 0 < A)
    (hf : ∀ x y, |(F x-G x)-(F y-G y)| ≤ e*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hF : ∀ x y, |F x-F y| ≤ K*|x-y|)
    (hG : ∀ x y, |G x-G y| ≤ J*|x-y|)
    (hmonoF : ∀ x y z, x < y → y < z →
      secantSlope F x y ≤ secantSlope F y z)
    (hmonoG : ∀ x y z, x < y → y < z →
      secantSlope G x y ≤ secantSlope G y z)
    (h0 : L 0 = 0) (hc : Continuous L)
    (hpos : ∀ x, 0 < x → 0 < L x)
    (hcontact : ∀ x, 0 < x →
      contactOperator (fun y => F y-G y) g x (L x)=L x) :
    ∃ x, 0 < x ∧ x < A ∧
      0 < cutoffDefect (fun y => F y-G y) g L x := by
  by_contra! hn
  obtain ⟨a,ha0,hap,hpred,halim⟩ :=
    predecessor_sequence L (A/2) (by linarith) h0 hc hpos
  have hdec : ∀ n, a (n+1) < a n := by
    intro n
    have hp := hpos _ (hap (n+1))
    linarith [hpred n]
  have hab : ∀ n, a n < A := by
    intro n
    induction n with
    | zero => rw [ha0]; linarith
    | succ n ih => exact (hdec n).trans ih
  let f : ℝ → ℝ := fun x => F x-G x
  let w : ℕ → ℝ := fun n => L (a (n+1))
  have hw : ∀ n, 0 < w n := fun n => hpos _ (hap (n+1))
  have hlim : Filter.Tendsto w Filter.atTop (nhds 0) := by
    have ht := (hc.continuousAt.tendsto.comp halim).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa [w,h0,Function.comp_def] using ht
  have hden : ∀ n, a n-a (n+1)=w n := by
    intro n
    dsimp [w]
    linarith [hpred n]
  have hs : ∀ n, |secantSlope f (a (n+1)) (a n)| ≤ e := by
    intro n
    unfold secantSlope
    rw [abs_div, abs_of_pos (sub_pos.mpr (hdec n))]
    apply (div_le_iff₀ (sub_pos.mpr (hdec n))).2
    have hh := hf (a n) (a (n+1))
    rw [abs_of_pos (sub_pos.mpr (hdec n))] at hh
    exact hh
  have hmul : ∀ n, secantSlope f (a (n+1)) (a n)*w n =
      f (a n)-f (a (n+1)) := by
    intro n
    rw [← hden n]
    exact div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr (hdec n)))
  have hp : 0 < 1-e^2 := by
    nlinarith [mul_pos (sub_pos.mpr he1) (show 0 < 1+e by linarith)]
  apply ordered_secant_noncollapse F G a w (e/(1-e^2)) K J
    (div_nonneg he hp.le) hw hdec hF hG hmonoF hmonoG _ hlim
  intro n
  let s := secantSlope f (a (n+2)) (a (n+1))
  let t := secantSlope f (a (n+1)) (a n)
  have hd : f (a (n+1))-w (n+1)-g (a (n+1)+s*w (n+1)) ≤ 0 := by
    have hh := hn (a (n+2)) (hap _) (hab _)
    unfold cutoffDefect at hh
    dsimp [s]
    rw [hmul (n+1)]
    change f (a (n+2)+L (a (n+2)))-L (a (n+2))-
      g (a (n+2)+L (a (n+2))+f (a (n+2)+L (a (n+2)))-f (a (n+2))) ≤ 0 at hh
    rw [hpred (n+1)] at hh
    simpa [w,add_sub_assoc] using hh
  have hk : w n=f (a (n+1))-g (a (n+1)+t*w n) := by
    have hh := hcontact (a (n+1)) (hap _)
    unfold contactOperator at hh
    change f (a (n+1))-g (a (n+1)+f (a (n+1)+L (a (n+1)))-f (a (n+1)))=L (a (n+1)) at hh
    rw [hpred n] at hh
    dsimp [t]
    rw [hmul n]
    simpa [w,add_sub_assoc] using hh.symm
  obtain ⟨m,hm,hmsec⟩ := bounded_secant g
    (a (n+1)+s*w (n+1)) (a (n+1)+t*w n) e he hg
  have hr : w n*(1+m*t) ≤ w (n+1)*(1+m*s) := by
    nlinarith only [hd,hk,hmsec]
  exact signed_contact_ratio_bound (w n) (w (n+1)) m t s e
    he he1 (hw _) hm (hs n) hr

end SquarePeg
