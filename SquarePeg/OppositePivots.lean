import SquarePeg.SupportSweep

/-! ## Opposite support pairs and the square root of the relative phase -/
noncomputable section
namespace SquarePeg.Support
open Set Exchange
open scoped unitInterval

def flip (p : Position) : Position := (antipode p.1, p.2.2, p.2.1)

variable {γ : Circle → ℂ} {p : Position}

theorem flip_cont : Continuous flip := by
  have h : Continuous antipode := by
    apply (continuous_induced_rng (f := fun z : Circle => (z : ℂ)) (g := antipode)).2
    exact (continuous_coe (continuous_id (X := Circle))).neg
  exact (h.comp continuous_fst).prodMk ((continuous_snd.comp continuous_snd).prodMk
    (continuous_fst.comp continuous_snd))

@[simp] theorem flip_flip (p : Position) : flip (flip p) = p := by
  exact Prod.ext (Circle.ext (neg_neg (p.1 : ℂ))) rfl

theorem flip_involutive : Function.Involutive flip := flip_flip

private theorem depth_opp (n : Circle) (z : ℂ) : depth (antipode n) z = -depth n z := by
  change (z / -(n:ℂ)).re = _
  rw [div_neg, Complex.neg_re]; rfl

theorem flip_pivot (hp : p ∈ Pivots γ) : flip p ∈ Pivots γ := by
  intro v
  simpa [flip, depth_opp] using And.intro (hp v).2 (hp v).1

theorem flip_allowed (hp : p ∈ Allowed γ) : flip p ∈ Allowed γ := by
  refine ⟨Ne.symm hp.1, ?_⟩
  change 0 ≤ depth (antipode p.1) (γ p.2.1 - γ p.2.2)
  simpa [depth_opp, depth_sub] using hp.2

theorem paired_pivots (hγ : Continuous γ) {U : Circle → Circle}
    (no : ¬ ∃ v : Circle → Circle, Continuous v ∧
      (∀ n, v n * v n = U n / U (antipode n)) ∧ ∀ n, v (antipode n) = (v n)⁻¹)
    {l : Position → ℝ} (cl : ContinuousOn l (Pivots γ))
    (e : ∀ p ∈ Pivots γ, Circle.exp (l p) = U p.1) :
    ∃ p ∈ Pivots γ, ∃ r ∈ Pivots γ, p.1 = r.1 ∧
      (p.2.1 = r.2.1 ∨ p.2.2 = r.2.2) ∧
      Circle.exp ((l p - l (flip p))/2) ≠ Circle.exp ((l r - l (flip r))/2) := by
  let w := fun p => Circle.exp ((l p - l (flip p))/2)
  have cw : ContinuousOn w (Pivots γ) :=
    Circle.exp.continuous.comp_continuousOn
      ((cl.sub (cl.comp flip_cont.continuousOn (fun _ h => flip_pivot h))).div_const 2)
  by_contra! bad
  have same (p) (hp : p ∈ Pivots γ) (r) (hr : r ∈ Pivots γ) (he : p.1 = r.1) :
      w p = w r := by
    let z := (p.1,p.2.1,r.2.2)
    have hz : z ∈ Pivots γ := by
      intro v
      refine ⟨(hp v).1,?_⟩
      change depth p.1 (γ v) ≤ depth p.1 (γ r.2.2)
      rw [he]
      exact (hr v).2
    exact (bad p hp z hz rfl (.inl rfl)).trans (bad z hz r hr he (.inr rfl))
  haveI : CompactSpace (Pivots γ) := isCompact_iff_compactSpace.mp (compact_pivots hγ)
  let f : Pivots γ → Circle := fun p => p.val.1
  have cf : Continuous f := continuous_fst.comp continuous_subtype_val
  have onto : Function.Surjective f := by
    intro n
    obtain ⟨p,hp,ep⟩ := has_pivot hγ n
    exact ⟨⟨p,hp⟩,ep⟩
  choose k ek using onto
  let v := fun n => w (k n).val
  apply no
  refine ⟨v,?_,?_,?_⟩
  · apply (cf.isClosedMap.isQuotientMap cf (fun n => ⟨k n,ek n⟩)).continuous_iff.mpr
    have eq : v ∘ f = (Pivots γ).restrict w := by
      funext p
      exact same _ (k (f p)).property p.val p.property (ek _)
    rw [eq]
    exact cw.restrict
  · intro n
    unfold v w
    rw [← Circle.exp_add, add_halves, Circle.exp_sub, e _ (k n).property,
      e _ (flip_pivot (k n).property)]
    change U (f (k n)) / U (antipode (f (k n))) = _
    rw [ek]
  · intro n
    have id : w (flip (k n).val) = (v n)⁻¹ := by
      unfold v w
      rw [flip_flip, ← Circle.exp_neg, ← neg_div, neg_sub]
    refine Eq.trans (same _ (k (antipode n)).property _ (flip_pivot (k n).property) ?_) id
    exact (ek _).trans (congrArg antipode (ek n).symm)

theorem paired_gap {T : Set I} (kt : IsClosed T) (z : (0:I) ∈ T) (o : (1:I) ∈ T)
    {f : I → Circle} (cf : ContinuousOn f T) {u : Circle}
    (ef : ∀ x ∈ T, f x * f x = u) (diff : f 0 ≠ f 1) :
    ∃ x ∈ T, ∃ y ∈ T, x < y ∧ (∀ t ∈ Ioo x y, t ∉ T) ∧ f x ≠ f y := by
  have cl (t : I) : IsClosed (T ∩ f ⁻¹' {f t}) :=
    cf.preimage_isClosed_of_isClosed kt isClosed_singleton
  obtain ⟨x,⟨hx,ex⟩,last⟩ := (cl 0).isCompact.exists_isGreatest ⟨0,z,rfl⟩
  obtain ⟨y,⟨⟨hy,ey⟩,le⟩,first⟩ :=
    ((cl 1).inter (isClosed_Ici (a := x))).isCompact.exists_isLeast
      ⟨1,⟨o,rfl⟩,show x ≤ (1:I) from le_top⟩
  change f x = f 0 at ex
  change f y = f 1 at ey
  have ne : f x ≠ f y := by rwa [ex,ey]
  refine ⟨x,hx,y,hy,lt_of_le_of_ne le (fun e => ne (congrArg f e)),?_,ne⟩
  intro t h ht
  have roots (a : I) (ha : a ∈ T) (hn : f a ≠ f 0) : (f a : ℂ) = -(f 0 : ℂ) := by
    have eq : (f a : ℂ)^2 = (f 0 : ℂ)^2 := by
      simpa [pow_two] using congrArg (fun b : Circle => (b : ℂ)) ((ef a ha).trans (ef 0 z).symm)
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).resolve_left (fun e => hn (Circle.ext e))
  have nt : f t ≠ f 0 := fun e => not_le.mpr h.1 (last ⟨ht,e⟩)
  have e1 : f t = f 1 := Circle.ext ((roots t ht nt).trans (roots 1 o diff.symm).symm)
  exact not_le.mpr h.2 (first ⟨⟨ht,e1⟩,h.1.le⟩)

end SquarePeg.Support
