import SquarePeg.JumpLift
import SquarePeg.ArcSeparation

/-!
# A selected contact has a partner in the same component

A comparison of chords can be deformed with fixed ends to one
missing the contact set. If a sector threshold changes on the
comparison, then some compact connected set of actual contacts
returns to the comparison at a different type. No regularity of
the contact set or track of individual contacts is needed.
-/
noncomputable section
namespace SquarePeg.SidePasting
open Set Real RelativePhase

variable {T X : Type*} [MetricSpace T] [MetricSpace X]
  [CompactSpace T] [CompactSpace X] [ConnectedSpace T] [ConnectedSpace X]
  {R : T × X → ℝ} {A B : X → ℤ} {p q : X} {s t : T}

omit [CompactSpace T] in
private theorem impossible (hR : Continuous R)
    (d : Data (fun x => R (s,x)) A B)
    (lo : p ∉ right (fun x => R (s,x)) A B) (hi : q ∉ left (fun x => R (s,x)) A B)
    {w : T × X → ℝ} (hw : Continuous w)
    (weight : ∀ y, R y = 0 → w y = 0 ∨ w y = 1)
    (one : ∀ x ∈ selected (fun x => R (s,x)) A B, w (s,x) = 1)
    (zero : ∀ x, R (s,x) = 0 → x ∉ selected (fun x => R (s,x)) A B → w (s,x) = 0)
    (sides : ∀ u, ∀ x ∈ ({p,q} : Set X), w (u,x) = 0) (top : ∀ x, w (t,x) = 0) :
    False := by
  let H := fun y => Circle.exp (2*π*takePos R w y)
  have eq (y) : H y = if R y ≤ 0 then 1 else Circle.exp (2*π*w y) := by
    simp only [H,takePos]
    split
    · rw [if_neg (not_le.mpr (by assumption))]
    · rw [if_pos (le_of_not_gt (by assumption)),mul_zero,Circle.exp_zero]
  have ch : Continuous H := by
    rw [funext eq]
    apply continuous_if_le hR continuous_const continuousOn_const
      (Circle.exp.continuous.comp (continuous_const.mul hw)).continuousOn
    intro y hy
    rcases weight y hy with h|h <;> simp [h,Circle.exp_two_pi]
  have he : Essential {p,q} (fun x => H (s,x)) :=
    d.essential p q lo hi (hw.comp (continuous_const.prodMk continuous_id))
      (sides s _ (by simp)) (sides s _ (by simp)) one zero
  have one' (y) (e : w y = 0) : H y = 1 := by simp [eq y,e]
  obtain ⟨x,hx⟩ := hit_of_homotopy (G := fun _ => 1) he
    (fun z hz => one' _ (sides s z hz)) H ch s t (fun _ => rfl)
    (fun x => one' _ (top x))
    (fun u z hz => (one' _ (sides u z hz)).trans (one' _ (sides s z hz)).symm)
    _ Circle.exp_pi_ne_one
  exact Circle.exp_pi_ne_one hx.symm

/-- The witness meets the original comparison twice, once on the
specified jump and once at another genuine zero. The second point
has the same value of every discrete continuous label on the full
zero set as the first. -/
theorem paired (hR : Continuous R) (d : Data (fun x => R (s,x)) A B)
    (lo : p ∉ right (fun x => R (s,x)) A B) (hi : q ∉ left (fun x => R (s,x)) A B)
    (sides : ∀ u, ∀ x ∈ ({p,q} : Set X), R (u,x) ≠ 0) (top : ∀ x, R (t,x) ≠ 0) :
    ∃ S : Set (T × X), IsCompact S ∧ IsConnected S ∧
      (∀ y ∈ S, R y = 0) ∧
      (∃ x ∈ selected (fun z => R (s,z)) A B, (s,x) ∈ S) ∧
      (∃ x ∉ selected (fun z => R (s,z)) A B, (s,x) ∈ S) := by
  let Z := {y | R y = 0}
  have cz : IsClosed Z := isClosed_eq hR continuous_const
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp cz.isCompact
  let r := fun x => R (s,x)
  let L := {y : Z | y.val.1 = s ∧ y.val.2 ∈ selected r A B}
  let K := {y : Z | y.val.1 = s ∧ y.val.2 ∉ zone r A B}
  have cs : IsClosed {y : Z | y.val.1 = s} :=
    isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have cl : IsClosed L := by
    have a : IsClosed (selected r A B) := by rw [d.overlap]; exact d.closed_left.inter d.closed_right
    exact cs.inter (a.preimage (continuous_snd.comp continuous_subtype_val))
  have ck : IsClosed K := cs.inter
    (d.open_zone.isClosed_compl.preimage (continuous_snd.comp continuous_subtype_val))
  by_cases h : ∀ y ∈ L, Disjoint (connectedComponent y) K
  · obtain ⟨V,hv,sub,dis⟩ := (OuterArc.clopen_separation_iff cl ck).mpr h
    let E := (univ : Set T) ×ˢ ({p,q} : Set X) ∪ ({t} : Set T) ×ˢ (univ : Set X)
    have ce : IsClosed E :=
      (isClosed_univ.prod ((finite_singleton q).insert p).isClosed).union
        (isClosed_singleton.prod isClosed_univ)
    have out (y : Z) : y.val ∉ E := by
      rcases y with ⟨⟨u,x⟩,hy⟩
      rintro (a | b)
      · exact sides u x a.2 hy
      · have et : u = t := b.1
        subst u
        exact top x hy
    obtain ⟨w,hw0,hw1,_⟩ := exists_continuous_zero_one_of_isClosed
      ((hv.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed.union ce)
      (hv.isClosed.isCompact.image continuous_subtype_val).isClosed (by
        apply disjoint_left.mpr
        rintro _ a ⟨y,hy,rfl⟩
        rcases a with ⟨z,hz,e⟩|a
        · exact hz ((Subtype.ext e : z = y).symm ▸ hy)
        exact out y a)
    exfalso
    apply impossible (s := s) (t := t) hR d lo hi w.continuous
    · intro y hy
      by_cases h : (⟨y,hy⟩ : Z) ∈ V
      · exact .inr (hw1 ⟨_,h,rfl⟩)
      exact .inl (hw0 (.inl ⟨⟨y,hy⟩,h,rfl⟩))
    · intro x hx
      exact hw1 ⟨⟨(s,x),hx.1⟩,sub ⟨rfl,hx⟩,rfl⟩
    · intro x hx hn
      have nz : x ∉ zone r A B := by
        intro hz
        have j := d.jump x hx
        simp only [zone,mem_compl_iff,mem_union,mem_setOf_eq] at hz
        dsimp only [r] at hz
        have al : ¬ A x ≤ 0 := fun h => hz (.inl ⟨hx.le,h⟩)
        have bl : ¬ 1 ≤ B x := fun h => hz (.inr ⟨hx.ge,h⟩)
        apply hn
        exact ⟨hx,by omega,by omega⟩
      exact hw0 (.inl ⟨⟨(s,x),hx⟩,fun h => disjoint_left.mp dis h ⟨rfl,nz⟩,rfl⟩)
    · exact fun u x hx => hw0 (.inr (.inl ⟨mem_univ _,hx⟩))
    exact fun x => hw0 (.inr (.inr ⟨rfl,mem_univ _⟩))
  push_neg at h
  obtain ⟨x,⟨xe,xl⟩,hne⟩ := h
  obtain ⟨y,hy,ye,yk⟩ := not_disjoint_iff.mp hne
  refine ⟨Subtype.val '' connectedComponent x,
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    ?_,⟨x.val.2,xl,x,mem_connectedComponent,Prod.ext xe rfl⟩,
    ⟨y.val.2,fun h => yk (selected_subset_zone h),y,hy,Prod.ext ye rfl⟩⟩
  rintro _ ⟨y,_,rfl⟩
  exact y.property

end SquarePeg.SidePasting
