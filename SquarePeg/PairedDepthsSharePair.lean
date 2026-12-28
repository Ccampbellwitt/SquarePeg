import SquarePeg.PairedDepthsExactContacts

/-! # An exact continuum or two separated retreats at identical outer marks -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

def ShareCrossing (f g : ℝ → ℝ) (E : Set DepthTriple) : Prop :=
  ∃ K ⊆ E, IsCompact K ∧ IsConnected K ∧
    (∃ p ∈ K, leftChange f p.1 p.2.1 p.2.2 = 0) ∧
      ∃ p ∈ K, rightChange g p.1 p.2.1 p.2.2 = 0

/-- The clopen set distinguishes the two endpoint classes. The marks
are exactly equal and the retreats are different. The ordering of
the shares is deliberate. -/
def SharePair (f g : ℝ → ℝ) (E : Set DepthTriple) : Prop :=
  ∃ V : Set E, IsClopen V ∧
    (∀ p : E, leftShare f g p = 0 → p ∈ V) ∧
    (∀ p : E, leftShare f g p = 1 → p ∉ V) ∧
    ∃ p ∈ V, ∃ q ∈ Vᶜ, outerMarks p = outerMarks q ∧
      p.val.2.2 ≠ q.val.2.2 ∧ leftShare f g q ≤ leftShare f g p

variable {f g F G : ℝ → ℝ} {L T : ℝ} {E : Set DepthTriple}

theorem AllShares.alternative (all : AllShares f g E) (cf : Continuous f) (cg : Continuous g) :
    ShareCrossing f g E ∨ SharePair f g E := by
  haveI : CompactSpace E := isCompact_iff_compactSpace.mp all.compact
  let l := fun p : E => leftShare f g p.val
  let m := fun p : E => outerMarks p.val
  have cl : Continuous l := by
    unfold l leftShare leftChange outerGap
    exact Continuous.div (by fun_prop) (by fun_prop)
      (fun p => (all.positive _ p.property).ne')
  have cm : Continuous m := by unfold m outerMarks; fun_prop
  have rng (p : E) := leftShare_range (all.inner _ p.property) (all.positive _ p.property)
  have hit (θ : ℝ × ℝ → ℝ) (ct : Continuous θ) (rt : ∀ x, θ x ∈ Icc 0 1) :
      ∃ p, l p = θ (m p) := by
    obtain ⟨p,hp,eq⟩ := all.hit θ ct rt
    exact ⟨⟨p,hp⟩,eq⟩
  rcases share_alternative cl cm rng hit with ⟨K,co,cn,⟨p,hp,z⟩,q,hq,o⟩|
    ⟨V,hV,vz,vo,p,hp,q,hq,eq,gt⟩
  · left
    refine ⟨Subtype.val '' K,fun _ ⟨x,_,he⟩ => he ▸ x.property,co.image continuous_subtype_val,
      cn.image _ continuous_subtype_val.continuousOn,⟨p,⟨p,hp,rfl⟩,?_⟩,q,⟨q,hq,rfl⟩,?_⟩
    · have d := (div_eq_iff (all.positive _ p.property).ne').mp z
      simpa only [zero_mul] using d
    have d := (div_eq_iff (all.positive _ q.property).ne').mp o
    linarith only [change_sum (all.inner _ q.property),d]
  right
  refine ⟨V,hV,fun _ h => vz h,fun _ h hx => disjoint_left.mp vo hx h,p,hp,q,hq,eq,?_,gt⟩
  intro h
  have first := congrArg Prod.fst eq
  have second := congrArg Prod.snd eq
  have equal : p = q := Subtype.ext (Prod.ext first (Prod.ext second h))
  exact hq (equal ▸ hp)

theorem forced_share_alternative (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 12*T ≤ L) :
    ∃ a ∈ Ioo 0 T, ∃ d > (0:ℝ), ∀ c ∈ Icc 0 d, ∀ R : DepthTriple → ℝ,
      Continuous R → (∀ p, c ≤ R p) → (∀ p, FlowCut.straddles T p → R p = c) →
      let E := exactContacts f g F G a T R
      ShareCrossing f g E ∨ SharePair f g E := by
  obtain ⟨a,ha,d,dp,k⟩ := forced_all_shares w hf hg cf cg e j tp tl
  exact ⟨a,ha,d,dp,fun c hc R cr lo wall => (k c hc R cr lo wall).alternative cf cg⟩

end SquarePeg.ArcReturn.PairedDepths
end
