import SquarePeg.EncounterCore

/-!
# Exact alternatives on one labeled passage

The escape branch retains equality, even when compact crossings
exist at nearby target values.
-/
namespace SquarePeg.Encounter
open Set

variable {X : Type*} [MetricSpace X] {L R : X → Prop}
    {f g : X → ℝ} {a b t c : ℝ}

theorem Links.cross (d : Links L R) (cf : Continuous f) (cg : Continuous g)
    (ka : IsCompact {x | c ≤ g x}) (at' : a < t) (tb : t < b)
    (lo : ∀ x, L x → f x = a) (hi : ∀ x, R x → f x = b)
    (avoid : ∀ x, g x ≤ c → f x ≠ t) :
    ∃ S : Set X, IsCompact S ∧ IsConnected S ∧ S ⊆ {x | c ≤ g x} ∧
      t ∈ interior (f '' S) := by
  let Z := {x | g x = c}
  have kz : IsCompact Z := ka.of_isClosed_subset
    (isClosed_eq cg continuous_const) (fun _ h => Eq.ge h)
  have ne : t ∈ (f '' Z)ᶜ := by
    rintro ⟨x,hx,e⟩
    exact avoid x (Eq.le hx) e
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (kz.image cf).isClosed.isOpen_compl t ne
  let ε := min r (min (t-a) (b-t))
  have he : 0 < ε := lt_min hr (lt_min (sub_pos.mpr at') (sub_pos.mpr tb))
  have ea : ε ≤ t-a := (min_le_right _ _).trans (min_le_left _ _)
  have eb : ε ≤ b-t := (min_le_right _ _).trans (min_le_right _ _)
  have gap (x) (m : g x = c) : f x ≤ t-ε ∨ t+ε ≤ f x := by
    by_contra! e
    have z : dist (f x) t < ε := by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [e.1,e.2]
    exact sub (Metric.mem_ball.mpr (z.trans_le (min_le_left _ _))) ⟨x,m,rfl⟩
  have q := d.core cf cg he (fun x hx => by linarith [lo x hx])
    (fun x hx => by linarith [hi x hx]) avoid gap
  letI := isCompact_iff_compactSpace.mp ka
  obtain ⟨x,y,h,k,m⟩ := q.component
    (isClosed_le (cf.comp continuous_subtype_val) continuous_const)
    (isClosed_le continuous_const (cf.comp continuous_subtype_val))
  let S := Subtype.val '' connectedComponent x
  have cs : IsConnected S := isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  refine ⟨S,isClosed_connectedComponent.isCompact.image continuous_subtype_val,cs,
    fun _ hx => ?_,?_⟩
  · obtain ⟨u,_,rfl⟩ := hx
    exact u.property
  have i := (cs.image _ cf.continuousOn).isPreconnected.ordConnected
  have j : Icc (f x) (f y) ⊆ f '' S :=
    i.out ⟨x,⟨x,mem_connectedComponent,rfl⟩,rfl⟩ ⟨y,⟨y,m,rfl⟩,rfl⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (Ioo_mem_nhds (show f x < t by linarith)
    (show t < f y by linarith))
  exact Ioo_subset_Icc_self.trans j


/-- Exact equality can be kept when passing to arbitrary small physical size. -/
theorem Links.escape_or_cross (d : Links L R) (cf : Continuous f) (cg : Continuous g)
    (ka : ∀ c, 0 < c → IsCompact {x | c ≤ g x}) (at' : a < t) (tb : t < b)
    (lo : ∀ x, L x → f x = a) (hi : ∀ x, R x → f x = b) :
    (∀ ε > 0, ∃ x, f x = t ∧ g x < ε) ∨
      ∃ S : Set X, IsCompact S ∧ IsConnected S ∧ t ∈ interior (f '' S) := by
  by_cases h : ∀ ε > 0, ∃ x, f x = t ∧ g x < ε
  · exact .inl h
  push_neg at h
  obtain ⟨ε,p,m⟩ := h
  obtain ⟨S,k,w,_,i⟩ := d.cross cf cg (ka (ε/2) (by linarith)) at' tb lo hi
    (fun x l e => by linarith [m x e])
  exact .inr ⟨S,k,w,i⟩

end SquarePeg.Encounter
