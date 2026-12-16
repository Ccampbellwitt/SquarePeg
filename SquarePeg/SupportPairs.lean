import SquarePeg.NormalPhase

/-!
# Support pairs without continuous extremizers

The projection of all antipodal support pairs onto their chosen
normal is a compact quotient. If a real argument is constant on
each fiber, it descends. A nonliftable normal phase therefore
forces a change with just one of the two contacts moving.
-/

noncomputable section
namespace SquarePeg.Support
open Set RelativePhase Exchange

abbrev Position := Circle × Circle × Circle

def Allowed (γ : Circle → ℂ) : Set Position :=
  {p | p.2.1 ≠ p.2.2 ∧ 0 ≤ depth p.1 (γ p.2.2 - γ p.2.1)}

def Pivots (γ : Circle → ℂ) : Set Position :=
  {p | ∀ v : Circle, depth p.1 (γ p.2.1) ≤ depth p.1 (γ v) ∧
    depth p.1 (γ v) ≤ depth p.1 (γ p.2.2)}

variable {γ : Circle → ℂ} {p : Position}

theorem compact_pivots (hγ : Continuous γ) : IsCompact (Pivots γ) := by
  have a := depth_cont.comp (continuous_fst.prodMk
    (hγ.comp (continuous_fst.comp continuous_snd)) : Continuous
      (fun p : Position => (p.1,γ p.2.1)))
  have b := depth_cont.comp (continuous_fst.prodMk
    (hγ.comp (continuous_snd.comp continuous_snd)) : Continuous
      (fun p : Position => (p.1,γ p.2.2)))
  apply IsClosed.isCompact
  rw [show Pivots γ = ⋂ v : Circle, {p : Position |
      depth p.1 (γ p.2.1) ≤ depth p.1 (γ v) ∧
      depth p.1 (γ v) ≤ depth p.1 (γ p.2.2)} by ext; simp [Pivots]]
  refine isClosed_iInter fun v => ?_
  have c := depth_cont.comp (continuous_fst.prodMk continuous_const :
    Continuous (fun p : Position => (p.1,γ v)))
  exact (isClosed_le a c).inter (isClosed_le c b)

theorem has_pivot (hγ : Continuous γ) (n : Circle) : ∃ p ∈ Pivots γ, p.1 = n := by
  have c : Continuous (fun x => depth n (γ x)) :=
    depth_cont.comp (continuous_const.prodMk hγ)
  obtain ⟨x,_,lo⟩ := isCompact_univ.exists_isMinOn univ_nonempty c.continuousOn
  obtain ⟨y,_,hi⟩ := isCompact_univ.exists_isMaxOn univ_nonempty c.continuousOn
  exact ⟨(n,x,y),fun v => ⟨lo (mem_univ v),hi (mem_univ v)⟩,rfl⟩

/-- Every supporting strip of a Jordan curve has positive width. -/
theorem width_pos (hγ : Continuous γ) (inj : Function.Injective γ)
    (hp : p ∈ Pivots γ) : depth p.1 (γ p.2.1) < depth p.1 (γ p.2.2) := by
  haveI : ConnectedSpace Circle := Function.Surjective.connectedSpace
    (f := Circle.exp) (fun z => ⟨_,Circle.exp_arg z⟩) Circle.exp.continuous
  have h : Continuous antipode := by
    apply (continuous_induced_rng (f := fun z : Circle => (z : ℂ)) (g := antipode)).2
    exact (continuous_coe (continuous_id (X := Circle))).neg
  obtain ⟨z,e⟩ := equalize antipode h (fun z => Circle.ext (neg_neg (z:ℂ)))
    (Complex.continuous_im.comp (hγ.div_const (p.1 : ℂ)))
  by_contra! bad
  have same (x : Circle) : depth p.1 (γ x) = depth p.1 (γ p.2.1) :=
    le_antisymm ((hp x).2.trans bad) (hp x).1
  have eq : antipode z = z := inj ((div_left_inj' p.1.coe_ne_zero).mp
    (Complex.ext ((same _).trans (same _).symm) e))
  exact z.coe_ne_zero ((neg_eq_self ℝ ℂ).mp (congrArg (fun y : Circle => (y:ℂ)) eq))

theorem pivot_allowed (hγ : Continuous γ) (inj : Function.Injective γ) :
    Pivots γ ⊆ Allowed γ := by
  intro p hp
  have h := width_pos hγ inj hp
  exact ⟨fun e => h.ne (congrArg (fun z => depth p.1 (γ z)) e),
    (depth_sub _ _ _).symm ▸ sub_nonneg.mpr h.le⟩

/-- No assumption on the number of exposed faces or support contacts. -/
theorem unequal_pivots (hγ : Continuous γ) {U : Circle → Circle} (eu : Essential ∅ U)
    {l : Position → ℝ} (cl : ContinuousOn l (Pivots γ))
    (e : ∀ p ∈ Pivots γ, Circle.exp (l p) = U p.1) :
    ∃ p ∈ Pivots γ, ∃ r ∈ Pivots γ, p.1 = r.1 ∧
      (p.2.1 = r.2.1 ∨ p.2.2 = r.2.2) ∧ l p ≠ l r := by
  by_contra! no
  have same (p) (hp : p ∈ Pivots γ) (r) (hr : r ∈ Pivots γ) (he : p.1 = r.1) :
      l p = l r := by
    let z := (p.1,p.2.1,r.2.2)
    have hz : z ∈ Pivots γ := by
      intro v
      refine ⟨(hp v).1,?_⟩
      change depth p.1 (γ v) ≤ depth p.1 (γ r.2.2)
      rw [he]
      exact (hr v).2
    exact (no p hp z hz rfl (.inl rfl)).trans (no z hz r hr he (.inr rfl))
  haveI : CompactSpace (Pivots γ) := isCompact_iff_compactSpace.mp (compact_pivots hγ)
  let f : Pivots γ → Circle := fun p => p.val.1
  have cf : Continuous f := continuous_fst.comp continuous_subtype_val
  have onto : Function.Surjective f := by
    intro n
    obtain ⟨p,hp,ep⟩ := has_pivot hγ n
    exact ⟨⟨p,hp⟩,ep⟩
  choose k ek using onto
  let b := fun n => l (k n).val
  have cb : Continuous b := by
    apply (cf.isClosedMap.isQuotientMap cf (fun n => ⟨k n,ek n⟩)).continuous_iff.mpr
    have eq : b ∘ f = (Pivots γ).restrict l := by
      ext p
      exact same _ (k (f p)).property p.val p.property (ek _)
    rw [eq]
    exact cl.restrict
  apply eu
  refine ⟨b,cb,fun n => ?_,by simp⟩
  exact (e _ (k n).property).trans (congrArg U (ek n))

end SquarePeg.Support
