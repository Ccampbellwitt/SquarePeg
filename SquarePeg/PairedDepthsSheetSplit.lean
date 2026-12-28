import SquarePeg.PairedDepthsSharePair
import SquarePeg.PairedDepthsEarlier

/-!
# Separating the two sides of the inner angle

If neither closed half of an exact level meets every continuous
outer share request, some outer pair is represented on both sides.
This uses the global quantifier over share tests, and does not
identify an arbitrary clopen separator with an angle separator.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g F G : ℝ → ℝ} {L a T : ℝ} {E A B : Set DepthTriple}

theorem AllShares.split (all : AllShares f g E) (ca : IsCompact A) (cb : IsCompact B)
    (cover : E = A ∪ B) :
    AllShares f g A ∨ AllShares f g B ∨ ∃ p ∈ A, ∃ q ∈ B, outerMarks p = outerMarks q := by
  have subA : A ⊆ E := cover.symm ▸ subset_union_left
  have subB : B ⊆ E := cover.symm ▸ subset_union_right
  by_cases yes : AllShares f g A
  · exact .inl yes
  by_cases other : AllShares f g B
  · exact .inr (.inl other)
  have na : ¬ (∀ θ : ℝ × ℝ → ℝ, Continuous θ → (∀ x, θ x ∈ Icc 0 1) →
      ∃ p ∈ A, leftShare f g p = θ (outerMarks p)) :=
    fun hit => yes ⟨ca,fun _ h => all.inner _ (subA h),fun _ h => all.positive _ (subA h),hit⟩
  have nb : ¬ (∀ θ : ℝ × ℝ → ℝ, Continuous θ → (∀ x, θ x ∈ Icc 0 1) →
      ∃ p ∈ B, leftShare f g p = θ (outerMarks p)) :=
    fun hit => other ⟨cb,fun _ h => all.inner _ (subB h),fun _ h => all.positive _ (subB h),hit⟩
  push_neg at na nb
  obtain ⟨u,cu,ru,missA⟩ := na
  obtain ⟨v,cv,rv,missB⟩ := nb
  right; right
  by_contra! n
  have cp : Continuous outerMarks := by unfold outerMarks; fun_prop
  have disj : Disjoint (outerMarks '' A) (outerMarks '' B) := by
    apply disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,eq⟩
    exact n p hp q hq eq.symm
  obtain ⟨m,lo,hi,bnd⟩ := exists_continuous_zero_one_of_isClosed
    (ca.image cp).isClosed (cb.image cp).isClosed disj
  let θ := fun x => (1-m x)*u x + m x*v x
  have ct : Continuous θ := by unfold θ; fun_prop
  have rng (x) : θ x ∈ Icc 0 1 := by
    have l := (bnd x).1
    have r := sub_nonneg.mpr (bnd x).2
    exact ⟨add_nonneg (mul_nonneg r (ru x).1) (mul_nonneg l (rv x).1),
      by unfold θ; linarith only [mul_le_of_le_one_right r (ru x).2,
        mul_le_of_le_one_right l (rv x).2]⟩
  obtain ⟨p,hp,eq⟩ := all.hit θ ct rng
  rw [cover] at hp
  unfold θ at eq
  rcases hp with h|h
  · have e : m (outerMarks p) = 0 := lo (mem_image_of_mem outerMarks h)
    exact missA p h (by simpa [e] using eq)
  have e : m (outerMarks p) = 1 := hi (mem_image_of_mem outerMarks h)
  exact missB p h (by simpa [e] using eq)

def innerAngle (l : CornerLift (innerVector f g) L) (p : DepthTriple) :=
  l.angle (inwardF p,inwardG p)

def SingleSheet (l : CornerLift (innerVector f g) L) (E : Set DepthTriple) : Prop :=
  ∃ K ⊆ E, AllShares f g K ∧
    ((∀ p ∈ K, innerAngle l p < southwest) ∨ ∀ p ∈ K, southwest < innerAngle l p)

def AcrossSheets (l : CornerLift (innerVector f g) L) (s t h H : ℝ) : Prop :=
  (l.angle (s-h,t-h) < southwest ∧ southwest < l.angle (s-H,t-H)) ∨
  (l.angle (s-H,t-H) < southwest ∧ southwest < l.angle (s-h,t-h))

theorem AllShares.sheets (all : AllShares f g E) (l : CornerLift (innerVector f g) L)
    (sz : ∀ p ∈ E, 2*cutoff p ≤ L) :
    SingleSheet l E ∨ ∃ s t h H, (s,t,h) ∈ E ∧ (s,t,H) ∈ E ∧ h < H ∧
      AcrossSheets l s t h H := by
  have mem (p) (hp : p ∈ E) : (inwardF p,inwardG p) ∈ chart L := by
    obtain ⟨r,x,hi,_⟩ := (all.inner p hp).data
    have bound := hi.trans (sz p hp)
    exact ⟨⟨r.le,by change inwardF p ≤ L; linarith⟩,
      ⟨x.le,by change inwardG p ≤ L; linarith⟩,add_pos r x⟩
  have ne (p) (hp : p ∈ E) : innerAngle l p ≠ southwest := fun eq =>
    (l.south (mem p hp) eq).1.not_le (all.inner p hp).data.2.2.2.1
  have ca : ContinuousOn (innerAngle l) E := l.continuous.comp
    (show Continuous (fun p => (inwardF p,inwardG p)) by unfold inwardF inwardG; fun_prop).continuousOn mem
  let X := {p | p ∈ E ∧ innerAngle l p ≤ southwest}
  let Y := {p | p ∈ E ∧ southwest ≤ innerAngle l p}
  have kx : IsCompact X := all.compact.of_isClosed_subset
    (all.compact.isClosed.isClosed_le ca continuousOn_const) (fun _ h => h.1)
  have ky : IsCompact Y := all.compact.of_isClosed_subset
    (all.compact.isClosed.isClosed_le continuousOn_const ca) (fun _ h => h.1)
  have cover : E = X ∪ Y := by
    ext p
    exact ⟨fun h => (le_total (innerAngle l p) southwest).imp (And.intro h) (And.intro h),
      fun h => h.elim And.left And.left⟩
  have below (p) (h : p ∈ X) := h.2.lt_of_ne (ne p h.1)
  have above (p) (h : p ∈ Y) := h.2.lt_of_ne (ne p h.1).symm
  rcases all.split kx ky cover with x|y|⟨⟨s,t,h⟩,hx,⟨S,U,H⟩,hy,eq⟩
  · exact Or.inl ⟨X,fun _ h => h.1,x,.inl below⟩
  · exact Or.inl ⟨Y,fun _ h => h.1,y,.inr above⟩
  change (s,t) = (S,U) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  right
  rcases lt_trichotomy h H with lt|rfl|gt
  · exact ⟨s,t,h,H,hx.1,hy.1,lt,.inl ⟨below _ hx,above _ hy⟩⟩
  · exact ((below _ hx).not_le (above _ hy).le).elim
  exact ⟨s,t,H,h,hy.1,hx.1,gt,.inr ⟨below _ hx,above _ hy⟩⟩

end SquarePeg.ArcReturn.PairedDepths
end
