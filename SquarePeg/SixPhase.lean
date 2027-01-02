import SquarePeg.MirrorVector
import SquarePeg.ArcSeparation

/-!
# A single connected family with both imaginary signs

For a phase without a real lift vanishing over 1, a component in
the closed left half-plane connects the two open imaginary rays.
The compact source can include a label specifying the same
ordered pair of chords through changes of the other marks.
-/
noncomputable section
namespace SquarePeg.Six
open Real Set AlignedIncidence Mirror RelativePhase

variable {X : Type*} [MetricSpace X] {z : X → ℂ}

/-- A lift on the factor is normalized on *every* copy of 1. -/
def Blocked (z : X → ℂ) : Prop :=
  Essential {x | z x = 1} (fun x => bearing (z x))

def Left (z : X → ℂ) := {x : X | (z x).re ≤ 0}

private theorem slit {w : ℂ} (hn : w ≠ 0) (h : 0 ≤ w.re) :
    w ∈ Complex.slitPlane := by
  rcases h.eq_or_lt with e|p
  · exact Or.inr fun k => hn (Complex.ext e.symm k)
  exact Or.inl p

private theorem switch (hc : Continuous z) (hn : ∀ x, z x ≠ 0)
    (a : X → ℝ) (ha : Continuous a)
    (sign : ∀ x ∈ Left z, a x = π ∨ a x = -π)
    (up : ∀ x, (z x).re = 0 → 0 ≤ (z x).im → a x = π)
    (down : ∀ x, (z x).re = 0 → (z x).im ≤ 0 → a x = -π) :
    ¬ Blocked z := by
  let f (x : X) := Complex.arg (-z x) + a x
  let g (x : X) := Complex.arg (z x)
  have cf : ContinuousOn f (Left z) := by
    apply ContinuousOn.add _ ha.continuousOn
    intro x hx
    have h : 0 ≤ (-z x).re := neg_nonneg.mpr hx
    exact ((Complex.continuousAt_arg (slit (neg_ne_zero.mpr (hn x)) h)).comp
      (f := fun x => -z x) (x := x) hc.neg.continuousAt).continuousWithinAt
  have cg : ContinuousOn g {x | 0 ≤ (z x).re} := by
    intro x hx
    exact ((Complex.continuousAt_arg (slit (hn x) hx)).comp
      (f := z) (x := x) hc.continuousAt).continuousWithinAt
  have agree (x : X) (h : (z x).re = 0) : f x = g x := by
    have h' : (z x).im ≠ 0 := fun k => hn x (Complex.ext h k)
    unfold f g
    rcases lt_or_gt_of_ne h' with m|m
    · rw [down x h m.le,Complex.arg_neg_eq_arg_add_pi_of_im_neg m]
      ring
    rw [up x h m.le,Complex.arg_neg_eq_arg_sub_pi_of_im_pos m]
    ring
  intro no
  apply no
  refine ⟨fun x => if (z x).re ≤ 0 then f x else g x,
    continuous_if_le (Complex.continuous_re.comp hc) continuous_const cf cg agree,?_,?_⟩
  · intro x
    dsimp only
    split
    · rename_i hl
      have en : Circle.exp (a x) = bearing (-1) := by
        unfold bearing
        rw [Complex.arg_neg_one]
        rcases sign x hl with e|e
        · rw [e]
        rw [e]
        apply Circle.ext
        simp [Circle.coe_exp,Complex.exp_neg,Complex.exp_pi_mul_I]
      unfold f
      rw [Circle.exp_add,en]
      change bearing (-z x) * bearing (-1) = _
      rw [← bearing_mul (neg_ne_zero.mpr (hn x)) (by simp),mul_neg_one,neg_neg]
    rfl
  · intro x hx
    have h : z x = 1 := hx
    simp [h,g]

variable [CompactSpace X]

/-- One connected set on the closed left half-plane meets both open
vertical rays, even with a non-locally connected source. -/
theorem passage (hc : Continuous z) (hn : ∀ x, z x ≠ 0) (h : Blocked z) :
    ∃ S : Set X, IsCompact S ∧ IsConnected S ∧ S ⊆ Left z ∧
      (∃ x ∈ S, (z x).re = 0 ∧ 0 < (z x).im) ∧
      ∃ y ∈ S, (z y).re = 0 ∧ (z y).im < 0 := by
  classical
  have cl : IsClosed (Left z) := isClosed_le (Complex.continuous_re.comp hc) continuous_const
  letI : CompactSpace (Left z) := isCompact_iff_compactSpace.mp cl.isCompact
  let A := {x : Left z | (z x).re = 0 ∧ 0 ≤ (z x).im}
  let B := {x : Left z | (z x).re = 0 ∧ (z x).im ≤ 0}
  have cr := (Complex.continuous_re.comp hc).comp (continuous_subtype_val (p := fun x => x ∈ Left z))
  have ci := (Complex.continuous_im.comp hc).comp (continuous_subtype_val (p := fun x => x ∈ Left z))
  have ca : IsClosed A := (isClosed_eq cr continuous_const).inter
    (isClosed_le continuous_const ci)
  have cb : IsClosed B := (isClosed_eq cr continuous_const).inter
    (isClosed_le ci continuous_const)
  by_cases sep : ∀ x ∈ A, Disjoint (connectedComponent x) B
  · obtain ⟨V,hv,ha,hb⟩ := (OuterArc.clopen_separation_iff ca cb).mpr sep
    let a : C(Left z,ℝ) := ⟨V.piecewise (fun _ => π) (fun _ => -π),
      continuous_piecewise (by rw [hv.frontier_eq]; simp)
        continuousOn_const continuousOn_const⟩
    obtain ⟨b,be⟩ := ContinuousMap.exists_restrict_eq cl a
    have bval (x : Left z) : b x = if x ∈ V then π else -π := ContinuousMap.ext_iff.mp be x
    exfalso
    refine switch hc hn b b.continuous ?_ ?_ ?_ h
    · intro x hx
      rw [bval ⟨x,hx⟩]
      split <;> simp
    · intro x hr hi
      rw [bval ⟨x,hr.le⟩,if_pos (ha (show (⟨x,hr.le⟩ : Left z) ∈ A from ⟨hr,hi⟩))]
    · intro x hr hi
      rw [bval ⟨x,hr.le⟩,if_neg (fun m => disjoint_left.mp hb m ⟨hr,hi⟩)]
  push_neg at sep
  obtain ⟨x,⟨hx,px⟩,nd⟩ := sep
  obtain ⟨y,hy,ry,ny⟩ := not_disjoint_iff.mp nd
  have cc : IsConnected (connectedComponent x) := isConnected_connectedComponent
  refine ⟨Subtype.val '' connectedComponent x,isClosed_connectedComponent.isCompact.image
    continuous_subtype_val,cc.image _ continuous_subtype_val.continuousOn,
    ?_,⟨x,⟨x,mem_connectedComponent,rfl⟩,hx,?_⟩,⟨y,⟨y,hy,rfl⟩,ry,?_⟩⟩
  · rintro _ ⟨u,_,rfl⟩
    exact u.2
  · exact lt_of_le_of_ne px fun e => hn x (Complex.ext hx e.symm)
  · exact lt_of_le_of_ne ny fun e => hn y (Complex.ext ry e)

end SquarePeg.Six
