import SquarePeg.PairedDepthsExactContacts
import SquarePeg.PairedDepthsEarlierSegments

/-!
# Compact prior roots over the exact contacts

The retreat y is measured from the original outer marks. We retain
every root reached while the residual stays nonnegative, allowing
intermediate zeros. This makes the incidence relation closed.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

def Prior (f g : ℝ → ℝ) (p : DepthTriple) (y : ℝ) : Prop :=
  p.2.2 ≤ y ∧ y ≤ min p.1 p.2.1 ∧ earlierResidual f g p.1 p.2.1 y = 0 ∧
    ∀ z ∈ Icc p.2.2 y, 0 ≤ earlierResidual f g p.1 p.2.1 z

variable {f g F G : ℝ → ℝ} {s t h y a b u v w T : ℝ}
  {E : Set DepthTriple} {p : DepthTriple}

/-- Clamp a fixed test argument into the moving closed interval. -/
theorem prior_closed (cf : Continuous f) (cg : Continuous g) :
    IsClosed {b : DepthTriple × ℝ | Prior f g b.1 b.2} := by
  let H := fun b : DepthTriple × ℝ => b.1.2.2
  let R := fun (b : DepthTriple × ℝ) (z : ℝ) =>
    earlierResidual f g b.1.1 b.1.2.1 z
  have eq : {b : DepthTriple × ℝ | Prior f g b.1 b.2} =
      {b | H b ≤ b.2} ∩ ({b | b.2 ≤ min b.1.1 b.1.2.1} ∩
        ({b | R b b.2 = 0} ∩ ⋂ z : ℝ, {b | 0 ≤ R b (max (H b) (min z b.2))})) := by
    ext b
    constructor
    · rintro ⟨hy,dep,root,ok⟩
      exact ⟨hy,dep,root,mem_iInter.mpr fun z =>
        ok _ ⟨le_max_left _ _,max_le hy (min_le_right _ _)⟩⟩
    rintro ⟨hy,dep,root,ok⟩
    refine ⟨hy,dep,root,fun z hz => ?_⟩
    have d : 0 ≤ R b (max (H b) (min z b.2)) := mem_iInter.mp ok z
    rw [min_eq_left hz.2,max_eq_right (show H b ≤ z from hz.1)] at d
    exact d
  rw [eq]
  refine (isClosed_le ?_ continuous_snd).inter ((isClosed_le continuous_snd ?_).inter
    ((isClosed_eq ?_ continuous_const).inter (isClosed_iInter fun z => isClosed_le continuous_const ?_)))
  all_goals first | fun_prop | (simp only [R,H,earlierResidual,earlierHeight]; fun_prop)

/-- The upper bound follows from compactness of the contact set itself. -/
theorem AllShares.compact_prior (all : AllShares f g E) (cf : Continuous f)
    (cg : Continuous g) :
    IsCompact {b : DepthTriple × ℝ | b.1 ∈ E ∧ Prior f g b.1 b.2} := by
  obtain ⟨M,bd⟩ := (all.compact.image cutoff_cont).bddAbove
  have eq : {b : DepthTriple × ℝ | b.1 ∈ E ∧ Prior f g b.1 b.2} =
      E ×ˢ Icc 0 M ∩ {b | Prior f g b.1 b.2} := by
    ext b
    refine ⟨fun h => ⟨⟨h.1,?_,?_⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    · exact (all.inner _ h.1).pos.le.trans h.2.1
    exact h.2.2.1.trans (min_le_max.trans (bd (mem_image_of_mem cutoff h.1)))
  rw [eq]
  exact (all.compact.prod isCompact_Icc).inter_right (prior_closed cf cg)

theorem earlierResidual_add (f g : ℝ → ℝ) (s t h y : ℝ) :
    earlierResidual f g s t (h+y) = earlierResidual f g (s-h) (t-h) y := by
  simp only [earlierResidual,earlierHeight,sub_add_eq_sub_sub]

theorem EarlierSegments.prior (d : EarlierSegments f g F G (s-h) (t-h) h a b u v w) :
    Prior f g (s,t,h) (h+w) := by
  obtain ⟨l,r⟩ := lt_min_iff.mp (d.earlier.2.trans d.move.2)
  have wp := d.earlier.1
  refine ⟨by dsimp; linarith,le_min (by dsimp; linarith) (by dsimp; linarith),
    (earlierResidual_add _ _ _ _ _ _).trans d.stationary,?_⟩
  intro z hz
  change z ∈ Icc h (h+w) at hz
  change 0 ≤ earlierResidual f g s t z
  rw [show z = h+(z-h) by ring,earlierResidual_add]
  rcases hz.2.eq_or_lt with e|lt
  · rw [show z-h = w by linarith,d.stationary]
  exact (d.before _ ⟨sub_nonneg.mpr hz.1,by linarith⟩).le

/-- Every retained root is on or beyond the first root and strictly
before the point with a negative residual. -/
theorem EarlierSegments.prior_range
    (d : EarlierSegments f g F G (s-h) (t-h) h a b u v w) (q : Prior f g (s,t,h) y) :
    y ∈ Ico (h+w) (h+v) := by
  obtain ⟨hy,_,zero,nonneg⟩ := q
  change h ≤ y at hy
  change earlierResidual f g s t y = 0 at zero
  constructor
  · by_contra! lt
    rw [show y = h+(y-h) by ring,earlierResidual_add] at zero
    exact (d.before _ ⟨sub_nonneg.mpr hy,by linarith⟩).ne' zero
  by_contra! le
  have p : 0 ≤ earlierResidual f g s t (h+v) :=
    nonneg _ ⟨le_add_of_nonneg_right d.move.1.le,le⟩
  rw [earlierResidual_add] at p
  unfold earlierResidual at p
  simp only [d.back,show s-h-v+(u+v) = s-h+u by ring,
    show t-h-v+(u+v) = t-h+u by ring] at p
  linarith only [p,d.move.1,d.deficit u ⟨d.lower.2,d.upper.1⟩]

theorem EarlierSegments.prior_strict
    (d : EarlierSegments f g F G (s-h) (t-h) h a b u v w) (q : Prior f g (s,t,h) y) :
    h < y ∧ y < min s t := by
  obtain ⟨l,r⟩ := d.prior_range q
  obtain ⟨m,n⟩ := lt_min_iff.mp d.move.2
  exact ⟨by linarith [d.earlier.1],lt_min (by linarith) (by linarith)⟩

theorem AllShares.prior_segments
    (all : AllShares f g (exactContacts f g F G a T (fun _ => 0)))
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (hp : p ∈ exactContacts f g F G a T (fun _ => 0)) :
    ∃ l b u v w, EarlierSegments f g F G (p.1-p.2.2) (p.2.1-p.2.2) p.2.2 l b u v w := by
  exact earlier_segments hf hg cf cg e j (all.inner p hp)
    (sub_pos.mp (all.positive p hp)) hp.2

theorem AllShares.exists_prior
    (all : AllShares f g (exactContacts f g F G a T (fun _ => 0)))
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (hp : p ∈ exactContacts f g F G a T (fun _ => 0)) :
    ∃ y, Prior f g p y := by
  obtain ⟨l,b,u,v,w,d⟩ := all.prior_segments hf hg cf cg e j hp
  exact ⟨_,d.prior⟩

theorem AllShares.prior_strict
    (all : AllShares f g (exactContacts f g F G a T (fun _ => 0)))
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (hp : p ∈ exactContacts f g F G a T (fun _ => 0)) (q : Prior f g p y) :
    p.2.2 < y ∧ y < min p.1 p.2.1 := by
  obtain ⟨l,b,u,v,w,d⟩ := all.prior_segments hf hg cf cg e j hp
  exact d.prior_strict q

end SquarePeg.ArcReturn.PairedDepths
end
