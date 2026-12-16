import SquarePeg.DegreeComponent

/-!
# Phase on a space obtained by identifying corresponding faces

A is the space of face contacts, X the compact marked space before
identification and Y its image after recutting. A signed degree on A
is conserved by the two maps to X. In the angular application alternate
its sign from one sector to the next before applying the theorem.
-/

namespace SquarePeg.Recut
open Set RelativePhase
open scoped Real

variable {A X Y : Type*} [MetricSpace A] [CompactSpace A]
  [MetricSpace X] [MetricSpace Y] [CompactSpace Y]

/-- A single jump of an integer-valued potential cannot carry nonzero
net degree in a conserved recutting. Works on arbitrary compact spaces,
without a list of components or any local connectedness assumption. -/
theorem jump_zero (μ : Set A → ℤ) (empty : μ ∅ = 0)
    (add : ∀ V W, IsClopen V → IsClopen W → Disjoint V W → μ (V ∪ W) = μ V + μ W)
    (s t : A → X) (hs : Continuous s) (ht : Continuous t)
    (balance : ∀ V, IsClopen V → μ (s ⁻¹' V) = μ (t ⁻¹' V))
    (n : X → ℤ) (hn : Continuous n)
    (D : Set A) (hd : IsClopen D)
    (onD : ∀ a ∈ D, n (s a) = n (t a) + 1)
    (offD : ∀ a ∉ D, n (s a) = n (t a)) :
    μ D = 0 := by
  let f := n ∘ s
  have hf : Continuous f := hn.comp hs
  have zero (i : ℤ) : μ (D ∩ f ⁻¹' {i}) = 0 := by
    let V := n ⁻¹' Ici i
    have hv : IsClopen V := (isClopen_discrete _).preimage hn
    have sub : t ⁻¹' V ⊆ s ⁻¹' V := by
      intro a ha
      change i ≤ n (t a) at ha
      change i ≤ n (s a)
      by_cases h : a ∈ D
      · rw [onD a h]
        omega
      · rwa [offD a h]
    have eq : D ∩ f ⁻¹' {i} = (s ⁻¹' V) \ (t ⁻¹' V) := by
      ext a
      change (a ∈ D ∧ n (s a) = i) ↔ (i ≤ n (s a) ∧ ¬ i ≤ n (t a))
      by_cases h : a ∈ D
      · rw [onD a h]
        simp only [h,true_and]
        omega
      · simp [h,offD a h]
    rw [eq]
    have he := add _ _ ((hv.preimage hs).diff (hv.preimage ht)) (hv.preimage ht)
      (disjoint_left.mpr (fun _ hx hy => hx.2 hy))
    rw [diff_union_of_subset sub, balance V hv] at he
    omega
  have all (S : Set ℤ) (fin : S.Finite) : μ (D ∩ f ⁻¹' S) = 0 := by
    induction S,fin using Set.Finite.induction_on with
    | empty => simpa using empty
    | @insert i S hi _ ih =>
      have h : Disjoint (D ∩ f ⁻¹' {i}) (D ∩ f ⁻¹' S) := by
        exact disjoint_left.mpr fun a ha hb => hi ((show f a = i from ha.2) ▸
          (show f a ∈ S from hb.2))
      rw [← singleton_union,preimage_union,inter_union_distrib_left,
        add _ _ (hd.inter ((isClopen_discrete _).preimage hf))
          (hd.inter ((isClopen_discrete _).preimage hf)) h,zero,ih,add_zero]
  simpa using all (range f) ((isCompact_range hf).finite inferInstance)

/-- Correct a lift on a component in a neighborhood, allowing a
clopen of nonzero index to be chosen later. -/
private theorem lift_near (F : Y → Circle) (hc : Continuous F)
    (K : Set Y) (hk : IsClosed K)
    (lift : ¬ Essential (∅ : Set ↥K) (fun y => F y.val)) :
    ∃ U : Set Y, IsOpen U ∧ K ⊆ U ∧ ∃ g : Y → ℝ, ContinuousOn g U ∧
      ∀ y ∈ U, Circle.exp (g y) = F y := by
  unfold Essential at lift
  obtain ⟨l,hl,he,_⟩ := not_not.mp lift
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq hk (⟨l,hl⟩ : C(↥K, ℝ))
  let q := fun y => F y / Circle.exp (g y)
  have hq : Continuous q := hc.div' (Circle.exp.continuous.comp g.continuous)
  have cq : Continuous (fun y => (q y : ℂ)) := continuous_subtype_val.comp hq
  let U := {y : Y | (q y : ℂ) ∈ Complex.slitPlane}
  refine ⟨U,Complex.isOpen_slitPlane.preimage cq,?_,
    fun y => Complex.arg (q y : ℂ) + g y,?_,?_⟩
  · intro y hy
    let z : K := ⟨y,hy⟩
    have eg : g y = l z := DFunLike.congr_fun hg z
    change (↑(F y / Circle.exp (g y)) : ℂ) ∈ Complex.slitPlane
    rw [eg,show Circle.exp (l z) = F y from he z,div_self',Circle.coe_one]
    exact Complex.one_mem_slitPlane
  · refine ContinuousOn.add ?_ g.continuous.continuousOn
    intro y hy
    exact (ContinuousAt.comp' (f := fun t => (q t : ℂ)) (x := y)
      (Complex.continuousAt_arg hy) cq.continuousAt).continuousWithinAt
  · intro y _
    rw [Circle.exp_add,Circle.exp_arg]
    exact div_mul_cancel _ _


omit [CompactSpace Y] in
/-- The indices at a given cut can be restricted by any clopen of Y
on which a phase lift exists. On this clopen the cut index is zero. -/
private theorem lift_zero (μ : Set A → ℤ) (empty : μ ∅ = 0)
    (add : ∀ V W, IsClopen V → IsClopen W → Disjoint V W → μ (V ∪ W) = μ V + μ W)
    (s t : A → X) (hs : Continuous s) (ht : Continuous t)
    (balance : ∀ V, IsClopen V → μ (s ⁻¹' V) = μ (t ⁻¹' V))
    (q : X → Y) (hq : Continuous q) (same : ∀ a, q (s a) = q (t a))
    (F : Y → Circle) (w : X → ℝ) (hw : Continuous w)
    (phase : ∀ x, Circle.exp (w x) = F (q x))
    (D : Set A) (hd : IsClopen D)
    (jump : ∀ a ∈ D, w (s a) = w (t a) + 2 * π)
    (elsewhere : ∀ a ∉ D, w (s a) = w (t a))
    (V : Set Y) (hv : IsClopen V) (l : Y → ℝ)
    (hl : ContinuousOn l V) (he : ∀ y ∈ V, Circle.exp (l y) = F y) :
    μ (D ∩ (q ∘ s) ⁻¹' V) = 0 := by
  classical
  let u := (q ⁻¹' V).piecewise (fun x => w x - l (q x)) (fun _ => 0)
  have hu : Continuous u := by
    apply continuous_piecewise
    · simp [(hv.preimage hq).frontier_eq]
    · rw [(hv.preimage hq).isClosed.closure_eq]
      exact hw.continuousOn.sub (hl.comp hq.continuousOn (fun _ h => h))
    · exact continuous_const.continuousOn
  have rot (x) : Circle.exp (u x) = 1 := by
    by_cases h : q x ∈ V
    · simp only [u,Set.piecewise,mem_preimage,h,if_true,Circle.exp_sub,he _ h,phase,div_self']
    · simp [u,Set.piecewise,h]
  choose n hn using fun x => Circle.exp_eq_one.mp (rot x)
  have hn' : Continuous n := by
    apply Int.isClosedEmbedding_coe_real.toIsEmbedding.continuous_iff.mpr
    have eq : (Int.cast ∘ n : X → ℝ) = fun x => u x / (2 * π) := by
      funext x
      rw [hn,mul_div_cancel_right₀ _ (by positivity : (2:ℝ) * π ≠ 0)]
      rfl
    rw [eq]
    exact hu.div_const _
  refine jump_zero μ empty add s t hs ht balance n hn' _
    (hd.inter (hv.preimage (hq.comp hs))) ?_ ?_
  · rintro a ⟨ha,mem⟩
    change q (s a) ∈ V at mem
    have eq : u (s a) = u (t a) + 2 * π := by
      rw [same] at mem
      simp only [u,Set.piecewise,mem_preimage,same,mem,if_true,jump a ha]
      ring
    rw [hn,hn,← one_mul (2 * π)] at eq
    have hh : (n (s a) : ℝ) = n (t a) + 1 :=
      mul_right_cancel₀ (show (2:ℝ)*π ≠ 0 by positivity) (by linarith)
    exact_mod_cast hh
  · intro a ha
    have eq : u (s a) = u (t a) := by
      by_cases h : q (t a) ∈ V
      · have out : a ∉ D := fun inside => ha ⟨inside,show q (s a) ∈ V by rwa [same]⟩
        simp only [u,Set.piecewise,mem_preimage,same,h,if_true,elsewhere a out]
      · simp [u,Set.piecewise,same,h]
    rw [hn,hn] at eq
    exact Int.cast_injective (mul_right_cancel₀ (show (2:ℝ)*π ≠ 0 by positivity) eq)

/-- A nonzero signed index on part P of the cut D forces one component
of the recut space through P either to meet the opposite part of D or
to carry a phase without a continuous real argument. -/
theorem phase_or_both (μ : Set A → ℤ) (empty : μ ∅ = 0)
    (add : ∀ V W, IsClopen V → IsClopen W → Disjoint V W → μ (V ∪ W) = μ V + μ W)
    (s t : A → X) (hs : Continuous s) (ht : Continuous t)
    (balance : ∀ V, IsClopen V → μ (s ⁻¹' V) = μ (t ⁻¹' V))
    (q : X → Y) (hq : Continuous q) (same : ∀ a, q (s a) = q (t a))
    (F : Y → Circle) (hc : Continuous F) (w : X → ℝ) (hw : Continuous w)
    (phase : ∀ x, Circle.exp (w x) = F (q x))
    (D : Set A) (hd : IsClopen D)
    (jump : ∀ a ∈ D, w (s a) = w (t a) + 2 * π)
    (elsewhere : ∀ a ∉ D, w (s a) = w (t a))
    (P : Set A) (hp : IsClopen P) (sub : P ⊆ D) (charge : μ P ≠ 0) :
    ∃ y : Y, (∃ a ∈ P, q (s a) ∈ connectedComponent y) ∧
      ((∃ a ∈ D \ P, q (s a) ∈ connectedComponent y) ∨
        Essential (∅ : Set ↥(connectedComponent y)) (fun z => F z.val)) := by
  let d := fun V : Set Y => μ (P ∩ (q ∘ s) ⁻¹' V)
  have hd0 : d ∅ = 0 := by simp [d,empty]
  have hd1 : d univ ≠ 0 := by simpa [d] using charge
  have sum (V W : Set Y) (v : IsClopen V) (w' : IsClopen W) (dj : Disjoint V W) :
      d (V ∪ W) = d V + d W := by
    unfold d
    rw [preimage_union,inter_union_distrib_left]
    exact add _ _ (hp.inter (v.preimage (hq.comp hs))) (hp.inter (w'.preimage (hq.comp hs)))
      (disjoint_left.mpr fun _ h k => disjoint_left.mp dj h.2 k.2)
  obtain ⟨y,detect⟩ := LocalDegree.detected_component d hd0 hd1 sum
  refine ⟨y,?_,?_⟩
  · by_contra no
    have closed := (hp.isClosed.isCompact.image (hq.comp hs)).isClosed
    have away : connectedComponent y ⊆ ((q ∘ s) '' P)ᶜ := by
      rintro _ h ⟨a,ha,rfl⟩
      exact no ⟨a,ha,h⟩
    obtain ⟨V,_,subV,nonzero⟩ := detect _ closed.isOpen_compl away
    have eq : P ∩ (q ∘ s) ⁻¹' V = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun a h => subV h.2 ⟨a,h.1,rfl⟩
    exact nonzero (by unfold d; rw [eq,empty])
  · by_contra! bad
    obtain ⟨W,op,inside,l,cl,el⟩ :=
      lift_near F hc _ isClosed_connectedComponent bad.2
    have closed := ((hd.diff hp).isClosed.isCompact.image (hq.comp hs)).isClosed
    have away : connectedComponent y ⊆ ((q ∘ s) '' (D \ P))ᶜ := by
      rintro _ h ⟨a,ha,rfl⟩
      exact bad.1 a ha h
    obtain ⟨V,hv,subV,nonzero⟩ := detect _ (op.inter closed.isOpen_compl)
      (subset_inter inside away)
    have eq : P ∩ (q ∘ s) ⁻¹' V = D ∩ (q ∘ s) ⁻¹' V := by
      refine Subset.antisymm (inter_subset_inter sub Subset.rfl) ?_
      rintro a ⟨ha,mem⟩
      exact ⟨by_contra fun hn => (subV mem).2 ⟨a,⟨ha,hn⟩,rfl⟩,mem⟩
    apply nonzero
    unfold d
    rw [eq]
    exact lift_zero μ empty add s t hs ht balance q hq same F w hw phase D hd
      jump elsewhere V hv l (cl.mono (subV.trans inter_subset_left))
      (fun z hz => el z (subV hz).1)

end SquarePeg.Recut
