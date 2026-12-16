import SquarePeg.ContactPasting
import Mathlib.Topology.Connected.LocallyConnected

/-! Retain one connected component of an open scalar band. -/
namespace SquarePeg.Exchange
open Set RelativePhase
open scoped Real unitInterval

private theorem turns_int {r : ℝ} (h : Circle.exp (r * (2 * π)) = 1) :
    ∃ n : ℤ, r = n := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h
  exact ⟨n, mul_right_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0) hn⟩

private theorem no_fraction {r : ℝ} (h : ∃ n : ℤ, r = n) (hp : 0 < r) (hq : r < 1) :
    False := by
  obtain ⟨n, rfl⟩ := h
  have h1 : 0 < n := by exact_mod_cast hp
  have h2 : n < 1 := by exact_mod_cast hq
  omega

private theorem path_zero (v : I → ℝ) (hv : Continuous v) (h0 : v 0 = 0)
    (he : ∀ t, Circle.exp (v t) = 1) : v 1 = 0 := by
  let u := fun t => |v t / (2 * π)|
  have hu : Continuous u := (hv.div_const _).abs
  have hi (t) : ∃ n : ℤ, u t = n := by
    obtain ⟨n, hn⟩ := turns_int (r := v t / (2 * π)) (by
      rw [div_mul_cancel₀ _ (by positivity : (2:ℝ) * π ≠ 0), he])
    exact ⟨|n|, by unfold u; rw [hn, Int.cast_abs]⟩
  by_contra h
  have hp : 0 < u 1 := abs_pos.mpr (div_ne_zero h (by positivity))
  have hb : 1 ≤ u 1 := le_of_not_gt (fun hh => no_fraction (hi 1) hp hh)
  obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (0:I))
    (mem_univ (1:I)) hu.continuousOn (show (1/2:ℝ) ∈ Icc (u 0) (u 1) by
      have hzero : u 0 = 0 := by simp [u,h0]
      constructor <;> linarith)
  exact no_fraction (hi t) (by linarith) (by linarith)

/-- A family of based circle paths has normalized lifts with a continuous
final reading. There is no connectedness requirement on the parameter
space, so it may be a closed sign locus in a punctured rectangle. -/
theorem path_family_lift {X : Type*} [TopologicalSpace X]
    (g : X × I → Circle) (hg : Continuous g) (hg0 : ∀ x, g (x,0) = 1) :
    ∃ l : X → I → ℝ, (∀ x, Continuous (l x)) ∧
      (∀ x t, Circle.exp (l x t) = g (x,t)) ∧ (∀ x, l x 0 = 0) ∧
      Continuous (fun x => l x 1) := by
  have path (x : X) : ∃ l : I → ℝ, Continuous l ∧
      (∀ t, Circle.exp (l t) = g (x,t)) ∧ l 0 = 0 := by
    have hn : ¬ Essential {(0:I)} (fun t => g (x,t)) := by
      intro he
      have hc := essential_homotopy (G := fun _ => (1:Circle)) he
        (fun q : I × I => g (x,q.1 * q.2))
        (hg.comp (continuous_const.prodMk (by
          apply Continuous.subtype_mk
          exact (continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp continuous_snd))))
        1 0 (by simp) (by simp [hg0]) (by simp)
      exact hc ⟨fun _ => 0, continuous_const, by simp, by simp⟩
    simpa [Essential] using hn
  choose l hl he hl0 using path
  refine ⟨l,hl,he,hl0,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    let Q := fun q : X × I => g q / g (x,q.2)
    have hQ : Continuous Q := hg.div' (hg.comp (continuous_const.prodMk continuous_snd))
    have co : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    let V := {q : X × I | (Q q : ℂ) ∈ Complex.slitPlane}
    have hV : IsOpen V := Complex.isOpen_slitPlane.preimage (co.comp hQ)
    have hs : ({x} : Set X) ×ˢ (univ : Set I) ⊆ V := by
      rintro ⟨y,t⟩ ⟨hy,_⟩
      obtain rfl : y = x := hy
      change (↑(g (y,t) / g (y,t)) : ℂ) ∈ Complex.slitPlane
      rw [div_self', Circle.coe_one]
      exact Complex.one_mem_slitPlane
    obtain ⟨U,W,ho,_,hx,hw,hi⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hV hs
    have hsl (y) (hy : y ∈ U) (t : I) : (Q (y,t) : ℂ) ∈ Complex.slitPlane :=
      hi (show (y,t) ∈ U ×ˢ W from ⟨hy,hw (mem_univ t)⟩)
    have hx' := hx (mem_singleton x)
    have ha : ContinuousAt (fun y => Complex.arg (Q (y,1) : ℂ)) x :=
      ContinuousAt.comp' (f := fun y => (Q (y,1) : ℂ))
        (Complex.continuousAt_arg (hsl x hx' 1))
        ((co.comp hQ).comp (continuous_id.prodMk continuous_const)).continuousAt
    apply (ha.add (continuousAt_const (y := l x 1))).congr
    apply Filter.eventuallyEq_iff_exists_mem.mpr
    refine ⟨U,ho.mem_nhds hx',?_⟩
    intro y hy
    have ht : Continuous (fun t : I => Complex.arg (Q (y,t) : ℂ)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact ContinuousAt.comp' (f := fun s => (Q (y,s) : ℂ))
        (Complex.continuousAt_arg (hsl y hy t))
        ((co.comp hQ).comp (continuous_const.prodMk continuous_id)).continuousAt
    apply sub_eq_zero.mp
    apply path_zero _ ((ht.add (hl x)).sub (hl y))
    · simp [Q,hg0,hl0]
    intro t
    rw [Circle.exp_sub, Circle.exp_add, Circle.exp_arg, he, he]
    unfold Q
    rw [div_mul_cancel, div_self']

/-- Contract each point from the common basepoint. Only the individual
paths need to have compact domain. -/
theorem contraction_lift {X : Type*} [TopologicalSpace X]
    (H : I × X → X) (hH : Continuous H) (p : X)
    (h0 : ∀ x, H (0,x) = x) (h1 : ∀ x, H (1,x) = p)
    (z : X → Circle) (hz : Continuous z) :
    ∃ l : X → ℝ, Continuous l ∧ ∀ x, Circle.exp (l x) = z x := by
  let g := fun q : X × I => z (H (σ q.2, q.1)) / z p
  have hg : Continuous g :=
    (hz.comp (hH.comp ((unitInterval.continuous_symm.comp continuous_snd).prodMk
      continuous_fst))).div' continuous_const
  have hg0 (x) : g (x,0) = 1 := by simp [g,h1]
  obtain ⟨l,_,he,_,hc⟩ := path_family_lift g hg hg0
  refine ⟨fun x => l x 1 + Complex.arg (z p), hc.add continuous_const, ?_⟩
  intro x
  rw [Circle.exp_add, he, Circle.exp_arg]
  simp [g,h0]

/-- On a contractible space, a single connected component of the open
band can be retained, with only endpoint values elsewhere. -/
theorem band_lift {X : Type*} [MetricSpace X] [ConnectedSpace X]
    [LocallyConnectedSpace X] (H : I × X → X) (hH : Continuous H) (p : X)
    (h0 : ∀ x, H (0,x) = x) (h1 : ∀ x, H (1,x) = p)
    (f : X → ℝ) (hf : Continuous f) (hr : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (x0 : X) (hx0 : 0 < f x0 ∧ f x0 < 1) :
    let U := connectedComponentIn {x | 0 < f x ∧ f x < 1} x0
    ∃ W : X → ℝ, Continuous W ∧ (∀ x ∈ U, W x = f x) ∧
      ∀ x ∉ U, W x = 0 ∨ W x = 1 := by
  classical
  let V := {x | 0 < f x ∧ f x < 1}
  let U := connectedComponentIn V x0
  have ho : IsOpen V :=
    (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)
  have hu : IsOpen U := ho.connectedComponentIn
  have hm : x0 ∈ U := mem_connectedComponentIn hx0
  let z := fun x => if x ∈ U then Circle.exp (f x * (2 * π)) else 1
  have hz : Continuous z := by
    apply Continuous.if _ (Circle.exp.continuous.comp (hf.mul continuous_const)) continuous_const
    intro x hx
    change x ∈ frontier U at hx
    have hn : x ∉ V := by
      intro h
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hx.1 (connectedComponentIn V x)
        ho.connectedComponentIn (mem_connectedComponentIn h)
      have eq : connectedComponentIn V x = U :=
        (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm
      exact hx.2 (by rw [hu.interior_eq, ← eq]; exact mem_connectedComponentIn h)
    change Circle.exp (f x * (2 * π)) = 1
    rcases (hr x).1.eq_or_lt with he | he
    · simp [← he]
    rcases (hr x).2.eq_or_lt with hh | hh
    · simp [hh]
    exact (hn ⟨he,hh⟩).elim
  obtain ⟨l, hl, he⟩ := contraction_lift H hH p h0 h1 z hz
  let v := fun x => (l x - (l x0 - f x0 * (2 * π))) / (2 * π)
  have hv : Continuous v := (hl.sub continuous_const).div_const _
  have hv0 : v x0 = f x0 := by
    unfold v
    rw [sub_sub_cancel, mul_div_cancel_right₀ _ (by positivity : (2:ℝ) * π ≠ 0)]
  have hev (x) : Circle.exp (v x * (2 * π)) = z x := by
    unfold v
    rw [div_mul_cancel₀ _ (by positivity : (2:ℝ) * π ≠ 0), Circle.exp_sub, Circle.exp_sub,
      he, he, show z x0 = _ from if_pos hm, div_self', div_one]
  have hdiff (x) (hx : x ∈ U) : ∃ n : ℤ, |v x - f x| = n := by
    have h : Circle.exp ((v x - f x) * (2 * π)) = 1 := by
      rw [sub_mul, Circle.exp_sub, hev, show z x = _ from if_pos hx, div_self']
    obtain ⟨n, hn⟩ := turns_int h
    exact ⟨|n|, by rw [hn, Int.cast_abs]⟩
  have hsame (x) (hx : x ∈ U) : v x = f x := by
    by_contra h
    have hp := abs_pos.mpr (sub_ne_zero.mpr h)
    have hb : 1 ≤ |v x - f x| :=
      le_of_not_gt (fun hh => no_fraction (hdiff x hx) hp hh)
    have hc : IsPreconnected U := isPreconnected_connectedComponentIn
    obtain ⟨y, hy, hy'⟩ := hc.intermediate_value hm hx (hv.sub hf).abs.continuousOn
      (show (1/2:ℝ) ∈ Icc |v x0 - f x0| |v x - f x| by
        rw [hv0, sub_self, abs_zero]; constructor <;> linarith)
    exact no_fraction (hdiff y hy) (by change |v y - f y| = _ at hy'; linarith)
      (by change |v y - f y| = _ at hy'; linarith)
  refine ⟨fun x => max 0 (min 1 (v x)), continuous_const.max (continuous_const.min hv), ?_, ?_⟩
  · intro x hx
    change max 0 (min 1 (v x)) = f x
    rw [hsame x hx, min_eq_right (hr x).2, max_eq_right (hr x).1]
  intro x hx
  have hi := turns_int (show Circle.exp (v x * (2 * π)) = 1 by
    rw [hev]; exact if_neg hx)
  by_cases hh : v x ≤ 0
  · exact Or.inl (max_eq_left ((min_le_right _ _).trans hh))
  have hb : 1 ≤ v x := le_of_not_gt (fun hh' => no_fraction hi (lt_of_not_ge hh) hh')
  exact Or.inr (by change max 0 (min 1 (v x)) = 1; rw [min_eq_left hb, max_eq_right zero_le_one])

end SquarePeg.Exchange
