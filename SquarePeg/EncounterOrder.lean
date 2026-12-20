import SquarePeg.EncounterBarrier

/-!
# Ordered incidences under relative separation

The favorable order and the discarded order are both relatively closed.
They may overlap at the initial face, including tangential encounters.
-/
namespace SquarePeg.Encounter
open Set
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X]

/-- No relatively clopen partition separates the two endpoint sets. -/
def Links (L R : X → Prop) : Prop :=
  ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
    (∀ x, x ∈ A ∪ B) → (∀ x, L x → x ∈ A) → (∀ x, R x → x ∈ B) → False

def Spans (t : X → I) := Links (fun x => t x = 0) (fun x => t x = 1)

theorem Spans.zero {t : X → I} (d : Spans t)
    {f : X → ℝ} (h : Continuous f)
    (lo : ∀ x, t x = 0 → f x < 0) (hi : ∀ x, t x = 1 → 0 < f x) :
    ∃ x, 0 < t x ∧ t x < 1 ∧ f x = 0 := by
  have ex : ∃ x, f x = 0 := by
    by_contra! n
    exact d _ _ (isClosed_le h continuous_const) (isClosed_le continuous_const h)
      (disjoint_left.mpr fun x p q => n x (le_antisymm p q))
      (fun x => le_total (f x) 0) (fun x hx => (lo x hx).le) (fun x hx => (hi x hx).le)
  obtain ⟨x,hx⟩ := ex
  exact ⟨x,lt_of_le_of_ne bot_le (fun v => (lo x v.symm).ne hx),
    lt_of_le_of_ne le_top (fun v => (hi x v).ne' hx),hx⟩

variable {K Z : Type*} [MetricSpace K] [CompactSpace K] [TopologicalSpace Z]
  {T : Set K} [PreconnectedSpace ↥T] {π₀ : K × I → Z} {H : Set Z} {g : K × I → ℝ}

/-- An order restriction can be imposed even when its boundary is
attained, if the two orders can coincide only at the initial face. -/
theorem Passage.spans (d : Passage T π₀ H g)
    {E N : Set (↥T × I)} (e : IsClosed E) (n : IsClosed N)
    (cover : ∀ q, π₀ (inc T q) ∈ H → q ∈ E ∪ N)
    (tie : ∀ q ∈ E ∩ N, q.2 = 0) (last : ∀ x, (x,1) ∉ N)
    (good : ∀ q ∈ E, 0 < g (inc T q)) (endGood : ∀ x, 0 < g (inc T (x,1))) :
    Spans (fun q : E => q.val.2) := by
  intro A B ca cb dis allAB a b
  let L := {q : ↥T × I | q.2 = 0} ∪ Subtype.val '' A ∪ N ∪ {q | g (inc T q) ≤ 0}
  let R := {q : ↥T × I | q.2 = 1} ∪ Subtype.val '' B
  have cl : IsClosed L := (((isClosed_eq continuous_snd continuous_const).union
    (e.isClosedMap_subtype_val _ ca)).union n).union
      (isClosed_le (d.cut.comp (embedding T).continuous) continuous_const)
  have cr : IsClosed R := (isClosed_eq continuous_snd continuous_const).union
    (e.isClosedMap_subtype_val _ cb)
  have sep : Disjoint L R := by
    apply disjoint_left.mpr
    rintro q h (k|⟨y,hy,rfl⟩)
    · obtain ⟨x,t⟩ := q
      change t = 1 at k
      subst t
      rcases h with ((p|⟨z,hz,eq⟩)|p)|p
      · exact one_ne_zero p
      · exact disjoint_left.mp dis hz (b z (congrArg Prod.snd eq))
      · exact last x p
      · exact not_le.mpr (endGood x) p
    · rcases h with ((p|⟨z,hz,eq⟩)|p)|p
      · exact disjoint_left.mp dis (a y p) hy
      · exact disjoint_left.mp dis ((Subtype.ext eq : z = y) ▸ hz) hy
      · exact disjoint_left.mp dis (a y (tie _ ⟨y.property,p⟩)) hy
      · exact not_le.mpr (good _ y.property) p
  obtain ⟨u,ul,ur,_⟩ := exists_continuous_zero_one_of_isClosed cl cr sep
  have outL (q) (h : u q = 1/2) (k : q ∈ L) : False := by
    linarith [show u q = 0 from ul k]
  obtain ⟨q,hq,w⟩ := d.hit u.continuous (fun _ => ul (.inl (.inl (.inl rfl))))
    (fun _ => ur (.inl rfl)) (fun q h => (lt_of_not_ge (fun k => outL q h (.inr k))).le)
  rcases cover q w with i|i
  · rcases allAB ⟨q,i⟩ with j|j
    · exact outL q hq (.inl (.inl (.inr ⟨⟨q,i⟩,j,rfl⟩)))
    · linarith [show u q = 1 from ur (.inr ⟨⟨q,i⟩,j,rfl⟩)]
  exact outL q hq (.inl (.inr i))

end SquarePeg.Encounter
