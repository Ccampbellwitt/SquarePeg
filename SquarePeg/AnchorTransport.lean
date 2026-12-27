import SquarePeg.LiftRedundancy

/-!
# Transport from two angle anchors

A lift at one parameter extends along every compact clear parameter arc.
On the open side the winding correction makes the result periodic. Equality
of the transported values then extends to boundary points by density, without
a collar or local regularity of the boundary.
-/

noncomputable section
namespace SquarePeg.AnchorTransport
open Set Real Mirror AlignedIncidence ChartBundle PolygonChart RhoAlphaConstruction
  Topology Filter
open scoped unitInterval

/-- A lift in turns at a single parameter away from its deleted point. -/
def Anchor (γ : ℝ → ℂ) (D : Set ℂ) (F : ℂ → ℝ → Circle) (a : ℝ) : Prop :=
  ∃ l : ℂ → ℝ, ContinuousOn l {W | W ∈ D ∧ W ≠ γ a} ∧
    ∀ W ∈ D, W ≠ γ a → Circle.exp (2 * π * l W) = F W a

variable {γ : ℝ → ℂ} {a b t : ℝ} {W : ℂ} {m : ℤ}
  {U D : Set ℂ} {F : ℂ → ℝ → Circle}

private def seg (a t : ℝ) (s : I) : ℝ := (1 - (s : ℝ)) * a + (s : ℝ) * t

private def good (γ : ℝ → ℂ) (a : ℝ) : Set (ℂ × ℝ) :=
  {p | ∀ s : I, γ (seg a p.2 s) ≠ p.1}

private def rad (γ : ℝ → ℂ) (a : ℝ) (p : ℂ × ℝ) : ℝ :=
  change (fun s => γ (seg a p.2 s) - p.1)

private def turn (γ : ℝ → ℂ) (m : ℤ) (a : ℝ) (p : ℂ × ℝ) : ℝ :=
  rad γ a p / (2 * π) - m * (p.2 - a)

private lemma good_off (hW : W ∉ range γ) : (W,t) ∈ good γ a :=
  fun s h => hW ⟨seg a t s, h⟩

private lemma good_open (hc : Continuous γ) : IsOpen (good γ a) := by
  let S : Set ((ℂ × ℝ) × I) := {z | γ (seg a z.1.2 z.2) = z.1.1}
  have hS : IsClosed S := by
    apply isClosed_eq
    · unfold seg
      fun_prop
    · fun_prop
  have e : good γ a = (Prod.fst '' S)ᶜ := by
    ext p
    constructor
    · rintro h ⟨⟨q,s⟩,hq,rfl⟩
      exact h s hq
    · exact fun h s he => h ⟨(p,s),he,rfl⟩
  rw [e]
  exact (isClosedMap_fst_of_compactSpace S hS).isOpen_compl

private lemma rad_cont (hc : Continuous γ) :
    ContinuousOn (rad γ a) (good γ a) := by
  rw [continuousOn_iff_continuous_restrict]
  apply change_cont (f := fun z : good γ a × I => γ (seg a z.1.val.2 z.2) - z.1.val.1)
  · unfold seg
    fun_prop
  · exact fun z => sub_ne_zero.mpr (z.1.property z.2)

private lemma turn_cont (hc : Continuous γ) :
    ContinuousOn (turn γ m a) (good γ a) :=
  ((rad_cont hc).div_const _).sub (continuousOn_const.mul
    (continuous_snd.continuousOn.sub continuousOn_const))

private lemma rad_exp (hc : Continuous γ) (hg : (W,t) ∈ good γ a) :
    Circle.exp (rad γ a (W,t)) = bearing (γ t - W) / bearing (γ a - W) := by
  have h : Clear (fun s => γ (seg a t s) - W) :=
    ⟨by unfold seg; fun_prop, fun s => sub_ne_zero.mpr (hg s)⟩
  simpa [seg, rad] using h.exp

private lemma turn_exp (hc : Continuous γ) (hg : (W,t) ∈ good γ a) :
    Circle.exp (2 * π * turn γ m a (W,t)) =
    (bearing (γ t - W) / bearing (γ a - W)) / Circle.exp (2 * π * (m * (t - a))) := by
  unfold turn
  rw [mul_sub, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0),
    Circle.exp_sub, rad_exp hc hg]

private lemma turn_sub (hc : Continuous γ) (hW : W ∉ range γ) :
    turn γ m a (W,t) = turn γ m 0 (W,t) - turn γ m 0 (W,a) := by
  have c : Continuous (fun x : ℝ => rad γ 0 (W,x)) :=
    (rad_cont hc).comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => good_off hW)
  have hr : Reads (fun s => γ (seg a t s) - W)
      (fun s => rad γ 0 (W, seg a t s) + Complex.arg (γ 0 - W)) := by
    refine ⟨(c.comp (by unfold seg; fun_prop : Continuous (seg a t))).add
      continuous_const, fun s => ?_⟩
    rw [Circle.exp_add, rad_exp hc (good_off hW)]
    exact div_mul_cancel _ _
  have h : rad γ a (W,t) = rad γ 0 (W,t) - rad γ 0 (W,a) := by
    unfold rad
    rw [hr.eval]
    simp [seg, rad]
  unfold turn
  rw [h]
  dsimp
  ring

private lemma int_of_exp {x : ℝ} (h : Circle.exp (2 * π * x) = 1) :
    ∃ n : ℤ, x = n := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h
  exact ⟨n, mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0)
    (hn.trans (mul_comm _ _))⟩

private lemma turn_periodic (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hW : W ∉ range γ) (hw : winding γ W = m) :
    Function.Periodic (fun x => turn γ m 0 (W,x)) 1 := by
  let f := fun x : ℝ => turn γ m 0 (W,x)
  have cf : Continuous f := (turn_cont hc).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => good_off hW)
  have h : ∀ t : ℝ, ∃ n : ℤ, f (t+1) - f t = n := by
    intro x
    apply int_of_exp
    dsimp [f]
    rw [← turn_sub hc hW, turn_exp hc (good_off hW), hp x, div_self',
      add_sub_cancel_left, mul_one, Circle.exp_two_pi_mul_int, div_one]
  have h1 : f 1 = 0 := by
    simpa [f, turn, rad, seg, winding] using sub_eq_zero.mpr hw
  have h0 : f 0 = 0 := by simp [f, turn, rad, seg, change_const]
  intro x
  have he := int_const_of_preconnected (f := fun t => f (t+1) - f t) isPreconnected_univ
    (((cf.comp (continuous_id.add continuous_const)).sub cf).continuousOn)
    (fun p _ => h p) (mem_univ x) (mem_univ 0)
  change f (x+1) - f x = f (0+1) - f 0 at he
  rw [zero_add, h1, h0, sub_self] at he
  exact sub_eq_zero.mp he

/-- Pick a parameter in the unit interval cut at r. -/
private lemma shift_param (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
    {r x : ℝ} (hne : γ r ≠ γ x) :
    ∃ u ∈ Ioo r (r+1), γ u = γ x := by
  let u := r + Int.fract (x - r)
  have he : γ u = γ x := by
    have hf : u = x + (-⌊x - r⌋ : ℤ) := by
      dsimp [u]
      push_cast
      linarith [Int.fract_add_floor (x - r)]
    rw [hf, RhoAlphaConstruction.periodic_int hc hp hi]
  have hl : r ≤ u := le_add_of_nonneg_right (Int.fract_nonneg _)
  exact ⟨u, ⟨lt_of_le_of_ne hl (fun e => hne ((congrArg γ e).trans he)),
    add_lt_add_left (Int.fract_lt_one _) _⟩, he⟩

private lemma exists_good (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
    (ha : W ≠ γ a) (ht : W ≠ γ t) :
    ∃ u, γ u = γ t ∧ (W,u) ∈ good γ a := by
  by_cases hW : W ∈ range γ
  · obtain ⟨r, rfl⟩ := hW
    obtain ⟨v, hv, ev⟩ := shift_param hc hp hi ha
    obtain ⟨u, hu, eu⟩ := shift_param hc hp hi ht
    obtain ⟨n, en⟩ := exists_int_sub_of_apply_eq hc hp hi ev
    refine ⟨u+n, (RhoAlphaConstruction.periodic_int hc hp hi u n).trans eu, ?_⟩
    intro s
    have hseg : seg v u s ∈ Ioo r (r + 1) := by
      exact convex_Ioo (𝕜 := ℝ) r (r+1) hv hu (sub_nonneg.mpr s.2.2) s.2.1
        (sub_add_cancel _ _)
    change γ (seg a (u+n) s) ≠ γ r
    rw [en, show seg (v+n) (u+n) s = seg v u s + n by unfold seg; ring,
      RhoAlphaConstruction.periodic_int hc hp hi]
    exact (hi _ _ hseg.1 hseg.2).symm
  · exact ⟨t, rfl, good_off hW⟩

private lemma local_param (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v) (t : ℝ) :
    ∃ f : ℂ → ℝ, f (γ t) = t ∧ ContinuousWithinAt f (range γ) (γ t) ∧
      ∀ Y ∈ range γ, γ (f Y) = Y := by
  let q := fun Y => paramPhase γ Y / Circle.exp (2 * π * t)
  have hq : q (γ t) = 1 := by simp [q, paramPhase_apply hc hp hi]
  let f := fun Y => t + Complex.arg (q Y) / (2 * π)
  refine ⟨f, by simp [f, hq], ?_, ?_⟩
  · have cq : ContinuousOn q (range γ) :=
      (continuousOn_paramPhase_range hc hp hi).div' continuousOn_const
    have cs : (q (γ t) : ℂ) ∈ Complex.slitPlane := by rw [hq]; simp
    have cc : ContinuousOn (fun Y => (q Y : ℂ)) (range γ) :=
      continuous_subtype_val.comp_continuousOn cq
    exact continuousWithinAt_const.add (((Complex.continuousAt_arg cs).comp_continuousWithinAt
      (f := fun Y => (q Y : ℂ)) (x := γ t) (cc _ ⟨t, rfl⟩)).div_const _)
  · rintro _ ⟨x, rfl⟩
    have he : Circle.exp (2 * π * f (γ x)) = Circle.exp (2 * π * x) := by
      dsimp [f]
      rw [mul_add, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0),
        Circle.exp_add, Circle.exp_arg]
      unfold q
      rw [paramPhase_apply hc hp hi, mul_div_cancel]
    obtain ⟨n, hn⟩ := int_of_exp (x := f (γ x) - x) (by
      rw [mul_sub, Circle.exp_sub, he, div_self'])
    rw [sub_eq_iff_eq_add'.mp hn, RhoAlphaConstruction.periodic_int hc hp hi]

private def Ratio (γ : ℝ → ℂ) (m : ℤ) (D : Set ℂ) (F : ℂ → ℝ → Circle) : Prop :=
  ∀ W ∈ D, ∀ t s, W ≠ γ t → W ≠ γ s →
    F W t / F W s = (bearing (γ t - W) / bearing (γ s - W)) /
      Circle.exp (2 * π * ((m : ℝ) * (t - s)))

private lemma add_turn_exp (hc : Continuous γ) (hr : Ratio γ m D F)
    (hW : W ∈ D) (ha : W ≠ γ a) (ht : W ≠ γ t)
    (hg : (W,t) ∈ good γ a) {x : ℝ} (hx : Circle.exp (2 * π * x) = F W a) :
    Circle.exp (2 * π * (x + turn γ m a (W,t))) = F W t := by
  rw [mul_add, Circle.exp_add, hx, turn_exp hc hg, ← hr W hW t a ht ha]
  exact mul_div_cancel _ _

private structure Seed (γ : ℝ → ℂ) (m : ℤ) (D U : Set ℂ) (F : ℂ → ℝ → Circle)
    (g : ℂ → ℝ) where
  a : ℝ
  l : ℂ → ℝ
  c : ContinuousOn l {W | W ∈ D ∧ W ≠ γ a}
  e : ∀ W ∈ D, W ≠ γ a → Circle.exp (2 * π * l W) = F W a
  aligned : ∀ W ∈ U, l W = g W + turn γ m 0 (W,a)

private lemma seeds (hc : Continuous γ) (hU : IsConnected U) (hs : U ⊆ D)
    (ho : ∀ W ∈ U, W ∉ range γ) (hab : γ a ≠ γ b)
    (hr : Ratio γ m D F) (ha : Anchor γ D F a) (hb : Anchor γ D F b) :
    ∃ g, ∀ W : ℂ, ∃ A : Seed γ m D U F g, W ≠ γ A.a := by
  obtain ⟨l, cl, el⟩ := ha
  obtain ⟨k, ck, ek⟩ := hb
  let g := fun W => l W - turn γ m 0 (W,a)
  let d := fun W => l W + turn γ m a (W,b) - k W
  have hne : ∀ W ∈ U, ∀ x, W ≠ γ x := fun W h x he => ho W h ⟨x, he.symm⟩
  have cd : ContinuousOn d U := by
    refine ((cl.mono (fun W h => ⟨hs h, hne W h _⟩)).add ?_).sub
      (ck.mono (fun W h => ⟨hs h, hne W h _⟩))
    exact (turn_cont hc).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun W h => good_off (ho W h))
  have dint : ∀ W ∈ U, ∃ n : ℤ, d W = n := by
    intro W h
    apply int_of_exp
    unfold d
    rw [mul_sub, Circle.exp_sub,
      add_turn_exp hc hr (hs h) (hne W h a) (hne W h b) (good_off (ho W h))
        (el W (hs h) (hne W h a)), ek W (hs h) (hne W h b), div_self']
  obtain ⟨O,hO⟩ := hU.nonempty
  obtain ⟨n,hn⟩ := dint O hO
  let A : Seed γ m D U F g := ⟨a,l,cl,el, fun _ _ => (sub_add_cancel _ _).symm⟩
  have ek' : ∀ W ∈ D, W ≠ γ b → Circle.exp (2 * π * (k W + n)) = F W b := by
    intro W h hw
    rw [mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one, ek W h hw]
  have al : ∀ W ∈ U, k W + n = g W + turn γ m 0 (W,b) := by
    intro W h
    have he := (int_const_of_preconnected hU.isPreconnected cd dint h hO).trans hn
    unfold d at he
    rw [turn_sub hc (ho W h)] at he
    unfold g
    linarith
  let B : Seed γ m D U F g := ⟨b, fun W => k W + n, ck.add continuousOn_const, ek', al⟩
  refine ⟨g, fun W => ?_⟩
  by_cases h : W = γ a
  · exact ⟨B, fun e => hab (h.symm.trans e)⟩
  · exact ⟨A, h⟩

variable {g : ℂ → ℝ}

private lemma agree (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
    (hd : D ⊆ closure U) (hs : U ⊆ D) (ho : ∀ W ∈ U, W ∉ range γ)
    (hw : ∀ W ∈ U, winding γ W = m)
    (A B : Seed γ m D U F g) {s : ℝ} (hst : γ s = γ t) (hW : W ∈ D)
    (ha : W ≠ γ A.a) (hb : W ≠ γ B.a)
    (hsa : (W,s) ∈ good γ A.a) (htb : (W,t) ∈ good γ B.a) :
    A.l W + turn γ m A.a (W,s) = B.l W + turn γ m B.a (W,t) := by
  have ct (C : Seed γ m D U F g) {v : ℝ} (h : W ≠ γ C.a)
      (hv : (W,v) ∈ good γ C.a) :
      ContinuousWithinAt (fun Z => C.l Z + turn γ m C.a (Z,v)) U W := by
    apply ContinuousWithinAt.add
    · exact (C.c W ⟨hW,h⟩).mono (fun Z hz =>
        ⟨hs hz, fun e => ho Z hz ⟨C.a, e.symm⟩⟩)
    · exact ((turn_cont hc).continuousAt ((good_open hc).mem_nhds hv)).comp_continuousWithinAt
        (f := fun Z : ℂ => (Z,v)) (x := W)
        (continuous_id.prodMk continuous_const).continuousWithinAt
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (hd hW)
  apply tendsto_nhds_unique_of_eventuallyEq (ct A ha hsa).tendsto (ct B hb htb).tendsto
  filter_upwards [self_mem_nhdsWithin] with Z hz
  obtain ⟨n, hn⟩ := exists_int_sub_of_apply_eq hc hp hi hst
  have hper := (turn_periodic hc hp (ho Z hz) (hw Z hz)).int_mul n s
  simp only [mul_one] at hper
  rw [A.aligned Z hz, B.aligned Z hz, turn_sub hc (ho Z hz) (a := A.a),
    turn_sub hc (ho Z hz) (a := B.a) (t := t), hn, hper]
  ring

/-- Transport lifts from two distinct anchors across the deleted product.
The locus U of known winding need only be connected and dense in D. -/
theorem two_anchor (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
    (hU : IsConnected U) (hd : D ⊆ closure U) (hs : U ⊆ D)
    (ho : ∀ W ∈ U, W ∉ range γ) (hw : ∀ W ∈ U, winding γ W = m)
    (hab : γ a ≠ γ b)
    (hr : ∀ W ∈ D, ∀ t s, W ≠ γ t → W ≠ γ s →
      F W t / F W s = (bearing (γ t - W) / bearing (γ s - W)) /
        Circle.exp (2 * π * ((m : ℝ) * (t - s))))
    (ha : Anchor γ D F a) (hb : Anchor γ D F b) :
    ∃ L : ℂ → ℂ → ℝ, ContinuousOn (Function.uncurry L)
      {p | p.1 ∈ D ∧ p.2 ∈ range γ ∧ p.1 ≠ p.2} ∧
      ∀ W ∈ D, ∀ t, W ≠ γ t → Circle.exp (2 * π * L W (γ t)) = F W t := by
  classical
  obtain ⟨g, cov⟩ := seeds hc hU hs ho hab (m := m) hr ha hb
  let P := fun W Y : ℂ => ∃ A : Seed γ m D U F g, ∃ t,
    γ t = Y ∧ W ≠ γ A.a ∧ (W,t) ∈ good γ A.a
  have ok {W : ℂ} {x : ℝ} (h : W ≠ γ x) : P W (γ x) := by
    obtain ⟨A,hA⟩ := cov W
    obtain ⟨t,ht,hg⟩ := exists_good hc hp hi hA h
    exact ⟨A,t,ht,hA,hg⟩
  let L := fun W Y : ℂ => if h : P W Y then
    h.choose.l W + turn γ m h.choose.a (W,h.choose_spec.choose) else 0
  have eval {W : ℂ} {x : ℝ} (A : Seed γ m D U F g)
      (hW : W ∈ D) (hA : W ≠ γ A.a) (hg : (W,x) ∈ good γ A.a) :
      L W (γ x) = A.l W + turn γ m A.a (W,x) := by
    have h : P W (γ x) := ⟨A,x,rfl,hA,hg⟩
    have r := h.choose_spec.choose_spec
    unfold L
    rw [dif_pos h]
    exact agree hc hp hi hd hs ho hw _ A r.1 hW r.2.1 hA r.2.2 hg
  refine ⟨L, ?_, ?_⟩
  · let S := {p : ℂ × ℂ | p.1 ∈ D ∧ p.2 ∈ range γ ∧ p.1 ≠ p.2}
    rintro ⟨W,Y⟩ ⟨hW,⟨x,rfl⟩,hne⟩
    change W ≠ γ x at hne
    change ContinuousWithinAt (Function.uncurry L) S (W,γ x)
    obtain ⟨A,t,ht,hA,hg⟩ := ok hne
    rw [← ht] at hne ⊢
    obtain ⟨f,hf,cf,ef⟩ := local_param hc hp hi t
    let H := fun p : ℂ × ℂ => (p.1, f p.2)
    have cH : ContinuousWithinAt H S (W,γ t) := by
      exact continuous_fst.continuousWithinAt.prodMk
        (cf.comp (f := Prod.snd) (x := (W, γ t)) (s := S) continuous_snd.continuousWithinAt (fun _ h => h.2.1))
    have hH : H (W,γ t) ∈ good γ A.a := by simpa [H,hf] using hg
    have ev : ∀ᶠ p in 𝓝[S] (W,γ t), H p ∈ good γ A.a :=
      cH.tendsto.eventually ((good_open hc).eventually_mem hH)
    have evA : ∀ᶠ p in 𝓝[S] (W,γ t), p.1 ≠ γ A.a := by
      have pf : Tendsto (Prod.fst : ℂ × ℂ → ℂ) (𝓝[S] (W,γ t)) (𝓝 W) :=
        continuous_fst.continuousWithinAt
      exact pf.eventually (show ∀ᶠ z in 𝓝 W, z ≠ γ A.a from isOpen_ne.eventually_mem hA)
    have ca : ContinuousWithinAt (fun p : ℂ × ℂ => A.l p.1) S (W,γ t) := by
      apply (A.c W ⟨hW,hA⟩).comp_of_preimage_mem_nhdsWithin
        (f := Prod.fst) (x := (W, γ t)) (s := S) continuous_fst.continuousWithinAt
      filter_upwards [self_mem_nhdsWithin, evA] with p hp' he
      exact ⟨hp'.1, he⟩
    have cb : ContinuousWithinAt (fun p => turn γ m A.a (H p)) S (W,γ t) :=
      ((turn_cont hc).continuousAt ((good_open hc).mem_nhds hH)).comp_continuousWithinAt cH
    refine (ca.add cb).congr_of_eventuallyEq_of_mem ?_ ⟨hW,⟨t,rfl⟩,hne⟩
    filter_upwards [self_mem_nhdsWithin, evA, ev] with p hp' he hv
    change L p.1 p.2 = A.l p.1 + turn γ m A.a (p.1,f p.2)
    exact (congrArg (L p.1) (ef p.2 hp'.2.1).symm).trans (eval A hp'.1 he hv)
  · intro W hW x hne
    obtain ⟨A,t,ht,hA,hg⟩ := ok hne
    have hwt : W ≠ γ t := fun e => hne (e.trans ht)
    obtain ⟨n,hn⟩ := exists_int_sub_of_apply_eq hc hp hi ht
    have e : F W x = F W t := by
      apply div_eq_one.mp
      rw [hr W hW x t hne hwt, ht, div_self',
        show (m : ℝ) * (x - t) = ((m * n : ℤ) : ℝ) by rw [hn]; push_cast; ring,
        Circle.exp_two_pi_mul_int, div_one]
    rw [← ht, e, eval A hW hA hg]
    exact add_turn_exp hc (m := m) hr hW hA hwt hg (A.e W hW hA)

/-! ## Primitive winding

If all winding numbers are divisible by m ≠ 0, the two complementary
arcs from A to B give compatible m-th roots of the relative bearing.
A Möbius circle in the twice punctured plane tests this global root.
-/

private lemma exp_power (x : ℝ) (m : ℤ) :
    Circle.exp ((m : ℝ) * x) = Circle.exp x ^ m := by
  rw [show (m : ℝ) * x = m • x by rw [zsmul_eq_mul]]
  exact Circle.expHom.map_zsmul x m

/-- The inverse image of a circle of radius 2 under the map
W ↦ (B-W)/(A-W) tests the relative bearing on the twice punctured plane. -/
private lemma ratio_obstruction (A B : ℂ) (hne : A ≠ B) (L : ℂ → Circle)
    (c : ContinuousOn L {W | W ≠ A ∧ W ≠ B})
    (e : ∀ W, W ≠ A → W ≠ B →
      L W ^ m = bearing (B-W) / bearing (A-W)) : m = 1 ∨ m = -1 := by
  let u := fun s : I => Circle.exp (2 * π * (s : ℝ))
  let z := fun s : I => 2 * (u s : ℂ)
  have cu : Continuous u :=
    Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  have cz : Continuous z := continuous_const.mul (continuous_subtype_val.comp cu)
  have nz (s : I) : z s ≠ 0 := mul_ne_zero (by norm_num) (u s).coe_ne_zero
  have den (s : I) : 1 - z s ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have he := congrArg norm h
    norm_num [z, norm_mul] at he
  let w := fun s => (B - z s * A) / (1 - z s)
  have cw : Continuous w :=
    (continuous_const.sub (cz.mul continuous_const)).div (continuous_const.sub cz) den
  have hrel (s : I) : B - w s = z s * (A - w s) := by
    have h : w s * (1 - z s) = B - z s * A := div_mul_cancel₀ _ (den s)
    calc
      B - w s = B - z s * A + z s * A - w s := by ring
      _ = z s * (A - w s) := by rw [← h]; ring
  have ha (s : I) : w s ≠ A := by
    intro h
    have hr := hrel s
    rw [h, sub_self, mul_zero] at hr
    exact hne (sub_eq_zero.mp hr).symm
  have hb (s : I) : w s ≠ B := by
    intro h
    have hr := hrel s
    exact mul_ne_zero (nz s) (sub_ne_zero.mpr (ha s).symm)
      (hr.symm.trans (sub_eq_zero.mpr h.symm))
  have cL : Continuous (L ∘ w) := c.comp_continuous cw (fun s => ⟨ha s, hb s⟩)
  let v := fun s => (L (w s) : ℂ)
  have hv : Clear v := ⟨continuous_subtype_val.comp cL, fun _ => Circle.coe_ne_zero _⟩
  obtain ⟨l,rl⟩ := hv.lift
  have hl : Reads z (fun s => (m : ℝ) * l s) := by
    refine ⟨continuous_const.mul rl.1, fun s => ?_⟩
    have el : Circle.exp (l s) = L (w s) := (rl.2 s).trans (Circle.exp_arg _)
    rw [exp_power, el, e _ (ha s) (hb s), hrel,
      bearing_mul (nz s) (sub_ne_zero.mpr (ha s).symm), mul_div_cancel_right]
  have hr : Reads z (fun s => Complex.arg 2 + 2 * π * (s : ℝ)) := by
    refine ⟨continuous_const.add (continuous_const.mul continuous_subtype_val), fun s => ?_⟩
    change Circle.exp _ = bearing (2 * (u s : ℂ))
    rw [Circle.exp_add, bearing_mul (by norm_num) (u s).coe_ne_zero]
    change bearing 2 * u s = bearing 2 * Circle.exp (Complex.arg (u s))
    rw [Circle.exp_arg]
  have ew : w 1 = w 0 := by simp [w, z, u]
  obtain ⟨n, hn⟩ := change_loop_int hv (by unfold v; rw [ew])
  rw [rl.eval] at hn
  have h := hl.eval.symm.trans hr.eval
  rw [← mul_sub, hn] at h
  have hmn : (m : ℝ) * n = 1 := by
    apply mul_right_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0)
    rw [mul_assoc, h]
    change (Complex.arg 2 + 2 * π * (1 : ℝ)) - (Complex.arg 2 + 2 * π * 0)
      = 1 * (2 * π)
    ring
  have he : m * n = 1 := by exact_mod_cast hmn
  exact Int.isUnit_iff.mp (isUnit_of_mul_eq_one m n he)

private lemma good_cover (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
    (h0 : W ≠ γ 0) (hb : W ≠ γ (1/2)) :
    (W, 1/2) ∈ good γ 0 ∨ (W, 1/2) ∈ good γ 1 := by
  by_contra! h
  have hit (a : ℝ) (bad : (W, 1/2) ∉ good γ a) :
      ∃ s : I, γ (seg a (1/2) s) = W := by
    by_contra! hn
    exact bad hn
  obtain ⟨s, hs⟩ := hit 0 h.1
  obtain ⟨t, ht⟩ := hit 1 h.2
  have hs0 : (s : ℝ) ≠ 0 := by
    intro hz
    apply h0
    simpa [seg,hz] using hs.symm
  have hs1 : (s : ℝ) ≠ 1 := by
    intro hz
    apply hb
    simpa [seg,hz] using hs.symm
  have hs' := lt_of_le_of_ne s.2.1 hs0.symm
  have hs'' := lt_of_le_of_ne s.2.2 hs1
  exact hi (seg 0 (1/2) s) (seg 1 (1/2) t)
    (by unfold seg; linarith [t.2.2]) (by unfold seg; linarith [t.2.1])
    (hs.trans ht.symm)

private lemma good_overlap (hp : Function.Periodic γ 1)
    (h0 : (W, 1/2) ∈ good γ 0) (h1 : (W, 1/2) ∈ good γ 1) : W ∉ range γ := by
  rintro ⟨t, rfl⟩
  have hf : γ (Int.fract t) = γ t := by
    simpa only [Int.fract,mul_one] using hp.sub_int_mul_eq (x := t) ⌊t⌋
  have lu := Int.fract_nonneg t
  have hu := Int.fract_lt_one t
  by_cases h : Int.fract t ≤ 1/2
  · let s : I := ⟨2 * Int.fract t, by constructor <;> linarith⟩
    apply h0 s
    change γ (seg 0 (1/2) s) = γ t
    rw [show seg 0 (1/2) s = Int.fract t by dsimp [s,seg]; ring, hf]
  · let s : I := ⟨2 * (1 - Int.fract t), by constructor <;> linarith⟩
    apply h1 s
    change γ (seg 1 (1/2) s) = γ t
    rw [show seg 1 (1/2) s = Int.fract t by dsimp [s,seg]; ring, hf]

/-- The winding numbers of an embedded periodic curve have no nontrivial
common divisor. This does not assume the number of complementary domains. -/
theorem winding_common_divisor (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
    (hm : m ≠ 0)
    (hw : ∀ W ∉ range γ, ∃ n : ℤ, winding γ W = (m : ℝ) * n) :
    m = 1 ∨ m = -1 := by
  classical
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  let V := fun a : ℝ => {W : ℂ | (W,1/2) ∈ good γ a}
  let f := fun (a : ℝ) (W : ℂ) => Circle.exp (rad γ a (W,1/2) / m)
  have op (a) : IsOpen (V a) :=
    (good_open hc (a := a)).preimage (continuous_id.prodMk continuous_const)
  have cf (a) : ContinuousOn (f a) (V a) := by
    have cr : ContinuousOn (fun W => rad γ a (W,1/2)) (V a) :=
      (rad_cont hc).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ h => h)
    exact Circle.exp.continuous.comp_continuousOn (cr.div_const _)
  have ef (a W) (h : W ∈ V a) :
      f a W ^ m = bearing (γ (1/2) - W) / bearing (γ a - W) := by
    unfold f
    rw [← exp_power, mul_div_cancel₀ _ hm']
    exact rad_exp hc h
  have eq (W : ℂ) (h0 : W ∈ V 0) (h1 : W ∈ V 1) : f 0 W = f 1 W := by
    have off := good_overlap hp h0 h1
    obtain ⟨n, hn⟩ := hw W off
    have hw0 : turn γ 0 0 (W,1) = (m : ℝ) * n := by
      simpa [winding, turn, rad, seg] using hn
    have h := turn_sub hc off (m := 0) (a := 1) (t := 1/2)
    rw [hw0] at h
    have e : rad γ 1 (W,1/2) / (2 * π) =
        rad γ 0 (W,1/2) / (2 * π) - (m : ℝ) * n := by
      simpa [turn] using h
    have hπ : (2 : ℝ) * π ≠ 0 := by positivity
    field_simp at e
    unfold f
    apply Circle.exp_eq_exp.mpr
    refine ⟨n, ?_⟩
    field_simp
    linarith
  let L := fun W => if W ∈ V 0 then f 0 W else f 1 W
  have c0 : ContinuousOn L (V 0) :=
    (cf 0).congr (fun W h => if_pos h)
  have c1 : ContinuousOn L (V 1) := by
    apply (cf 1).congr
    intro W h
    by_cases h0 : W ∈ V 0
    · exact (if_pos h0).trans (eq W h0 h)
    · exact if_neg h0
  apply ratio_obstruction (γ 0) (γ (1/2)) (hi _ _ (by norm_num) (by norm_num)) L
  · exact (c0.union_of_isOpen c1 (op 0) (op 1)).mono
      (fun W h => good_cover hi h.1 h.2)
  · intro W h0 hb
    unfold L
    by_cases h : W ∈ V 0
    · rw [if_pos h, ef 0 W h]
    · have h1 : W ∈ V 1 := (good_cover hi h0 hb).resolve_left h
      have hper : γ 1 = γ 0 := by simpa using hp 0
      rw [if_neg h, ef 1 W h1, hper]

/-- An embedded periodic Jordan curve has a point of nonzero winding.
No choice of orientation or pre-existing interior point is assumed. -/
theorem exists_nonzero_winding (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v) :
    ∃ W ∉ range γ, winding γ W ≠ 0 := by
  by_contra! hw
  have h := winding_common_divisor hc hp hi (m := 2) (by norm_num)
    (fun W hW => ⟨0, by simp [hw W hW]⟩)
  norm_num at h

end SquarePeg.AnchorTransport
