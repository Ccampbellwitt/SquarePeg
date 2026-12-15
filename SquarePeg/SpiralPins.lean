import SquarePeg.BandLift
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Two opposite contracting spiral symmetries cannot coexist on disjoint
arms with a lifted secant angle. Angles below are doubled, in radians. -/
namespace SquarePeg.SpiralPins

open Set
open scoped Real ComplexConjugate

private theorem constant_angle {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) (f : X → ℝ) (hf : ContinuousOn f s) (c : ℂ)
    (he : ∀ x ∈ s, (Circle.exp (f x) : ℂ) = c) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  have stop (a b : X) (ha : a ∈ s) (hb : b ∈ s) (h : f a < f b) : False := by
    have eq : Circle.exp (f b) = Circle.exp (f a) :=
      Subtype.ext ((he b hb).trans (he a ha).symm)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp eq
    have np : 0 < (n:ℝ) := by
      by_contra! hh
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hh (show 0 ≤ 2 * π by positivity)]
    have hi : 1 ≤ n := by
      have : 0 < n := by exact_mod_cast np
      omega
    have hr : (1:ℝ) ≤ n := by exact_mod_cast hi
    obtain ⟨t,ht,ht'⟩ := hs.intermediate_value ha hb hf
      (show f a + π ∈ Icc (f a) (f b) by
        constructor <;> nlinarith [Real.pi_pos])
    have heq : Circle.exp (f t) = Circle.exp (f a) :=
      Subtype.ext ((he t ht).trans (he a ha).symm)
    rw [ht', Circle.exp_add] at heq
    exact Circle.exp_pi_ne_one (mul_left_cancel (heq.trans (mul_one _).symm))
  exact le_antisymm (le_of_not_gt (stop y x hy hx)) (le_of_not_gt (stop x y hx hy))

private theorem scaled {z k c a b : ℂ} (hk : k ≠ 0) (hc : k = c * conj k)
    (ha : a = z / conj z) (hb : b = k * z / conj (k * z)) (hne : a ≠ 0) :
    b / a = c := by
  apply (div_eq_iff hne).mpr
  have hn : conj k ≠ 0 := by simpa using hk
  rw [hb, ha, map_mul, mul_div_mul_comm, (div_eq_iff hn).mpr hc]

private theorem shift {z : ℝ → ℂ} {T : ℝ → ℝ} {k : ℂ} {r : ℝ}
    (hT : MapsTo T (Icc 0 r) (Icc 0 r))
    (h : ∀ t ∈ Icc 0 r, z (T t) = k * z t)
    (t : ℝ) (ht : t ∈ Icc 0 r) : z (T^[4] t) = k ^ 4 * z t := by
  have h1 := hT ht
  have h2 := hT h1
  change z (T (T (T (T t)))) = _
  rw [h _ (hT h2), h _ h2, h _ h1, h _ ht]
  ring

private theorem axis {r : ℝ} (hr : 0 < r) (T : ℝ → ℝ)
    (ht : ContinuousOn T (Ioc 0 r)) (hm : MapsTo T (Ioc 0 r) (Ioc 0 r))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Ioc 0 r)) (c : ℂ)
    (he : ∀ t ∈ Ioc 0 r, (Circle.exp (f (T t) - f t) : ℂ) = c) :
    f (T^[4] r) - f r = 4 * (f (T r) - f r) := by
  have h {x y : ℝ} (hx : x ∈ Ioc 0 r) (hy : y ∈ Ioc 0 r) := constant_angle isPreconnected_Ioc (fun t => f (T t) - f t)
    ((hf.comp ht hm).sub hf) c he hx hy
  have h0 : r ∈ Ioc 0 r := ⟨hr, le_rfl⟩
  have h1 := hm h0
  have h2 := hm h1
  change f (T (T (T (T r)))) - f r = _
  dsimp only at h
  linarith [h h1 h0, h h2 h0, h (hm h2) h0]

/-- The parameter square with the joint tip omitted. -/
def punctured (r : ℝ) : Set (ℝ × ℝ) :=
  (Ioc 0 r ×ˢ Icc 0 r) ∪ (Icc 0 r ×ˢ Ioc 0 r)

private theorem inc {r : ℝ} (hr : 0 < r) {t x : ℝ} (ht : t ∈ Icc 0 1)
    (hx : x ∈ Icc 0 r) : (1-t)*x+t*r ∈ Icc 0 r := by
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx.1) (mul_nonneg ht.1 hr.le)
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx.2)]

private theorem inc' {r : ℝ} (hr : 0 < r) {t x : ℝ} (ht : t ∈ Icc 0 1)
    (hx : x ∈ Ioc 0 r) : (1-t)*x+t*r ∈ Ioc 0 r := by
  refine ⟨?_, (inc hr ht ⟨hx.1.le, hx.2⟩).2⟩
  nlinarith [hx.1, mul_nonneg ht.1 (sub_nonneg.mpr hx.2)]

open scoped unitInterval in
private theorem lift_secant {r : ℝ} (hr : 0 < r) (z : ℝ × ℝ → ℂ)
    (hc : ContinuousOn z (punctured r)) (hn : ∀ q ∈ punctured r, z q ≠ 0) :
    ∃ l : ℝ × ℝ → ℝ, ContinuousOn l (punctured r) ∧
      ∀ q ∈ punctured r, (Circle.exp (l q) : ℂ) = z q / conj (z q) := by
  classical
  let X := punctured r
  let p : X := ⟨(r,r), Or.inl ⟨⟨hr,le_rfl⟩,⟨hr.le,le_rfl⟩⟩⟩
  let H : I × X → X := fun q =>
    ⟨((1-q.1.val)*q.2.val.1+q.1.val*r, (1-q.1.val)*q.2.val.2+q.1.val*r), by
      rcases q.2.property with h|h
      · exact Or.inl ⟨inc' hr q.1.property h.1, inc hr q.1.property h.2⟩
      · exact Or.inr ⟨inc hr q.1.property h.1, inc' hr q.1.property h.2⟩⟩
  have hH : Continuous H := by unfold H; fun_prop
  let F : X → Circle := fun q => ⟨z q / conj (z q), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (hn _ q.property))]⟩
  have hz : Continuous (fun q : X => z q) := continuousOn_iff_continuous_restrict.mp hc
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    exact hz.div (Complex.continuous_conj.comp hz) (fun q => by simpa using hn _ q.property)
  obtain ⟨f,hf,he⟩ := Exchange.contraction_lift H hH p
    (fun q => by ext <;> simp [H]) (fun q => by ext <;> simp [H,p]) F hF
  let l := fun q => if h : q ∈ X then f ⟨q,h⟩ else 0
  refine ⟨l,continuousOn_iff_continuous_restrict.mpr ?_,?_⟩
  · exact hf.congr (fun q => by simp [Set.restrict,l,q.property])
  intro q h
  change (Circle.exp (if h : q ∈ X then f ⟨q,h⟩ else 0) : ℂ) = _
  rw [dif_pos h, he]

/-- Opposite contracting pins on the two arms force an intersection
away from the joint tip. Positivity of the reparametrizations suffices. -/
theorem no_opposite_pins {r : ℝ} (hr : 0 < r) (x y : ℝ → ℂ) (T S : ℝ → ℝ)
    (hx : ContinuousOn x (Icc 0 r)) (hy : ContinuousOn y (Icc 0 r))
    (ht : ContinuousOn T (Icc 0 r)) (hs : ContinuousOn S (Icc 0 r))
    (hx0 : x 0 = 0) (hy0 : y 0 = 0) (ht0 : T 0 = 0) (hs0 : S 0 = 0)
    (htp : MapsTo T (Ioc 0 r) (Ioc 0 r)) (hsp : MapsTo S (Ioc 0 r) (Ioc 0 r))
    (hxt : ∀ u ∈ Icc 0 r, x (T u) = ((1 + Complex.I)/2) * x u)
    (hys : ∀ u ∈ Icc 0 r, y (S u) = ((1 - Complex.I)/2) * y u)
    (hne : ∀ q ∈ punctured r, x q.1 ≠ y q.2) : False := by
  have keep {F : ℝ → ℝ} (h0 : F 0 = 0) (hp : MapsTo F (Ioc 0 r) (Ioc 0 r)) :
      MapsTo F (Icc 0 r) (Icc 0 r) := by
    intro u hu
    rcases hu.1.eq_or_lt with e|e
    · rw [← e,h0]; exact ⟨le_rfl,hr.le⟩
    exact Ioc_subset_Icc_self (hp ⟨e,hu.2⟩)
  have kt := keep ht0 htp
  have ks := keep hs0 hsp
  have hfst : MapsTo Prod.fst (punctured r) (Icc 0 r) := by
    rintro q (h|h)
    · exact Ioc_subset_Icc_self h.1
    · exact h.1
  have hsnd : MapsTo Prod.snd (punctured r) (Icc 0 r) := by
    rintro q (h|h)
    · exact h.2
    · exact Ioc_subset_Icc_self h.2
  let z := fun q : ℝ × ℝ => x q.1 - y q.2
  obtain ⟨l,hl,he⟩ := lift_secant hr z
    ((hx.comp continuous_fst.continuousOn hfst).sub (hy.comp continuous_snd.continuousOn hsnd))
    (fun q h => sub_ne_zero.mpr (hne q h))
  have hstep (q q' : ℝ × ℝ) (h : q ∈ punctured r) (h' : q' ∈ punctured r)
      (k c : ℂ) (hk : k ≠ 0) (hc : k = c * conj k) (hz : z q' = k * z q) :
      (Circle.exp (l q' - l q) : ℂ) = c := by
    rw [Circle.exp_sub, Circle.coe_div]
    apply scaled hk hc (he q h) _ (Circle.coe_ne_zero _)
    rw [he q' h', hz]
  have hzero : (0:ℝ) ∈ Icc 0 r := ⟨le_rfl,hr.le⟩
  have htop : r ∈ Ioc 0 r := ⟨hr,le_rfl⟩
  have left (u) (hu : u ∈ Ioc 0 r) : (u,(0:ℝ)) ∈ punctured r := Or.inl ⟨hu,hzero⟩
  have right (u) (hu : u ∈ Ioc 0 r) : ((0:ℝ),u) ∈ punctured r := Or.inr ⟨hzero,hu⟩
  have plus (u) (hu : u ∈ Ioc 0 r) :
      (Circle.exp (l (T u,0) - l (u,0)) : ℂ) = Complex.I := by
    apply hstep _ _ (left u hu) (left _ (htp hu)) ((1+Complex.I)/2)
    · intro e; have := congrArg Complex.re e; norm_num at this
    · rw [map_div₀, map_add, map_one, Complex.conj_I, map_ofNat, ← mul_div_assoc,
        mul_add, mul_one, mul_neg, Complex.I_mul_I]; ring
    simp only [z,hy0,sub_zero,hxt u (Ioc_subset_Icc_self hu)]
  have minus (u) (hu : u ∈ Ioc 0 r) :
      (Circle.exp (l (0,S u) - l (0,u)) : ℂ) = -Complex.I := by
    apply hstep _ _ (right u hu) (right _ (hsp hu)) ((1-Complex.I)/2)
    · intro e; have := congrArg Complex.re e; norm_num at this
    · rw [map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat, ← mul_div_assoc,
        mul_sub, mul_one, neg_mul_neg, Complex.I_mul_I]; ring
    simp only [z,hx0,zero_sub,hys u (Ioc_subset_Icc_self hu),mul_neg]
  have ax := axis hr T (ht.mono Ioc_subset_Icc_self) htp (fun u => l (u,0))
    (hl.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => left _ h))
    _ plus
  have ay := axis hr S (hs.mono Ioc_subset_Icc_self) hsp (fun u => l (0,u))
    (hl.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => right _ h))
    _ minus
  let F := fun q : ℝ × ℝ => (T^[4] q.1, S^[4] q.2)
  have hF : MapsTo F (punctured r) (punctured r) := by
    rintro q (h|h)
    · exact Or.inl ⟨htp.iterate 4 h.1,ks.iterate 4 h.2⟩
    · exact Or.inr ⟨kt.iterate 4 h.1,hsp.iterate 4 h.2⟩
  have hcF : ContinuousOn F (punctured r) :=
    ((ht.iterate kt 4).comp continuous_fst.continuousOn hfst).prodMk
      ((hs.iterate ks 4).comp continuous_snd.continuousOn hsnd)
  have four (q) (hq : q ∈ punctured r) :
      (Circle.exp (l (F q) - l q) : ℂ) = 1 := by
    apply hstep _ _ hq (hF hq) (-1/4)
    · norm_num
    · simp [map_ofNat]
    have hp : ((1 + Complex.I)/2)^4 = -1/4 := by
      rw [show (4:ℕ) = 2*2 by rfl, pow_mul, pow_two, pow_two]
      apply Complex.ext <;> norm_num
    have hm : ((1 - Complex.I)/2)^4 = -1/4 := by
      rw [show (4:ℕ) = 2*2 by rfl, pow_mul, pow_two, pow_two]
      apply Complex.ext <;> norm_num
    unfold F z
    dsimp only
    rw [shift kt hxt _ (hfst hq), shift ks hys _ (hsnd hq), hp,hm,mul_sub]
  have hc : IsPreconnected (punctured r) :=
    IsPreconnected.union (r,r) ⟨htop, Ioc_subset_Icc_self htop⟩
      ⟨Ioc_subset_Icc_self htop,htop⟩ (isPreconnected_Ioc.prod isPreconnected_Icc)
      (isPreconnected_Icc.prod isPreconnected_Ioc)
  have heq := constant_angle hc (fun q => l (F q) - l q) ((hl.comp hcF hF).sub hl)
    1 four (left _ htop) (right _ htop)
  simp only [F,Function.iterate_fixed ht0,Function.iterate_fixed hs0] at heq
  dsimp only at ax ay
  have he' : l (T r,0) - l (r,0) = l (0,S r) - l (0,r) := by linarith
  have hf := plus r htop
  rw [he', minus r htop] at hf
  have := congrArg Complex.im hf
  norm_num at this

private theorem parametrize {r : ℝ} (hr : 0 < r) (x : ℝ → ℂ)
    (hx : ContinuousOn x (Icc 0 r)) (hi : InjOn x (Icc 0 r)) (hx0 : x 0 = 0)
    (k : ℂ) (hits : ∀ t ∈ Ioc 0 r, ∃ s ∈ Ioo 0 t, x s = k * x t) :
    ∃ T : ℝ → ℝ, ContinuousOn T (Icc 0 r) ∧ T 0 = 0 ∧ MapsTo T (Ioc 0 r) (Ioc 0 r) ∧
      ∀ t ∈ Icc 0 r, x (T t) = k * x t := by
  classical
  let T := fun t => Function.invFunOn x (Icc 0 r) (k * x t)
  have hz : T 0 = 0 := by
    unfold T
    rw [hx0, mul_zero, ← hx0]
    exact hi.leftInvOn_invFunOn ⟨le_rfl,hr.le⟩
  have step (t) (ht : t ∈ Ioc 0 r) : T t ∈ Ioc 0 r ∧ x (T t) = k * x t := by
    obtain ⟨s,hs,hs'⟩ := hits t ht
    have hsR : s ∈ Ioc 0 r := ⟨hs.1,hs.2.le.trans ht.2⟩
    have e : T t = s := by
      unfold T
      rw [← hs']
      exact hi.leftInvOn_invFunOn (Ioc_subset_Icc_self hsR)
    rw [e]
    exact ⟨hsR,hs'⟩
  have all (t) (ht : t ∈ Icc 0 r) : T t ∈ Icc 0 r ∧ x (T t) = k * x t := by
    rcases ht.1.eq_or_lt with e | e
    · subst t
      simp [hz,hx0,hr.le]
    have h := step t ⟨e,ht.2⟩
    exact ⟨Ioc_subset_Icc_self h.1,h.2⟩
  refine ⟨T,?_,hz,fun t ht => (step t ht).1,fun t ht => (all t ht).2⟩
  have hm : MapsTo T (Icc 0 r) (Icc 0 r) := fun t ht => (all t ht).1
  have hc := continuousOn_iff_continuous_restrict.mp hx
  have emb := (hc.isClosedEmbedding hi.injective).isEmbedding
  have hT : Continuous (hm.restrict T (Icc 0 r) (Icc 0 r)) := by
    apply emb.continuous_iff.mpr
    exact (continuous_const.mul hc).congr (fun t => (all t t.property).2.symm)
  exact continuousOn_iff_continuous_restrict.mpr (continuous_subtype_val.comp hT)

/-- Pointwise earlier hits suffice: injectivity and compactness make the
two induced parameter maps continuous, including at their common tip. -/
theorem no_opposite_hits {r : ℝ} (hr : 0 < r) (x y : ℝ → ℂ)
    (hx : ContinuousOn x (Icc 0 r)) (hy : ContinuousOn y (Icc 0 r))
    (hix : InjOn x (Icc 0 r)) (hiy : InjOn y (Icc 0 r))
    (hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (hxt : ∀ t ∈ Ioc 0 r, ∃ s ∈ Ioo 0 t, x s = ((1 + Complex.I)/2) * x t)
    (hys : ∀ t ∈ Ioc 0 r, ∃ s ∈ Ioo 0 t, y s = ((1 - Complex.I)/2) * y t)
    (hne : ∀ q ∈ punctured r, x q.1 ≠ y q.2) : False := by
  obtain ⟨T,ht,ht0,htp,hT⟩ := parametrize hr x hx hix hx0 _ hxt
  obtain ⟨S,hs,hs0,hsp,hS⟩ := parametrize hr y hy hiy hy0 _ hys
  exact no_opposite_pins hr x y T S hx hy ht hs hx0 hy0 ht0 hs0 htp hsp hT hS hne

end SquarePeg.SpiralPins
