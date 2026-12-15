import SquarePeg.ArcSeparation

/-!
# Outward arcs beyond a missing square vertex

Use coordinates x along the line through the missing point parallel
to the hypotenuse, y along the outward normal. A closed set above
this line that misses the origin carries an essential relative
phase exactly when one component spans the two boundary rays.
This component meets every intermediate ray as well.
-/

noncomputable section
namespace SquarePeg.OuterArc
open Set Real RelativePhase

variable {X : Type*} [MetricSpace X] [CompactSpace X]

def angle (a b : ℝ) : ℝ := (1 + a / (|a| + b)) * π

theorem angle_left {a : ℝ} (ha : a < 0) : angle a 0 = 0 := by
  unfold angle
  rw [add_zero,abs_of_neg ha,div_neg,div_self ha.ne]
  ring

theorem angle_right {a : ℝ} (ha : 0 < a) : angle a 0 = 2 * π := by
  unfold angle
  rw [add_zero,abs_of_pos ha,div_self ha.ne']
  ring

variable {x y : X → ℝ}

/-- The equivalence holds on any compact parameter set. Its components
need not be path connected. -/
theorem outer_arc_iff (hx : Continuous x) (hy : Continuous y) (up : ∀ p, 0 ≤ y p)
    (miss : ∀ p, y p = 0 → x p ≠ 0) :
    Essential {p | y p = 0} (fun p => Circle.exp (angle (x p) (y p))) ↔
    ∃ a b, b ∈ connectedComponent a ∧ y a = 0 ∧ x a < 0 ∧ y b = 0 ∧ 0 < x b := by
  classical
  have pos (p : X) : 0 < |x p| + y p := by
    rcases (up p).eq_or_lt with e | h
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (miss _ e.symm)) (up p)
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) h
  let f := fun p => angle (x p) (y p)
  have hf : Continuous f :=
    (continuous_const.add (hx.div (hx.abs.add hy) (fun p => (pos p).ne'))).mul continuous_const
  constructor
  · intro h
    by_contra hn
    let L := {p | y p = 0} ∩ {p | x p ≤ 0}
    let R := {p | y p = 0} ∩ {p | 0 ≤ x p}
    have hc : IsClosed L := (isClosed_eq hy continuous_const).inter
      (isClosed_le hx continuous_const)
    have hd : IsClosed R := (isClosed_eq hy continuous_const).inter
      (isClosed_le continuous_const hx)
    have sep (a) (ha : a ∈ L) : Disjoint (connectedComponent a) R := by
      apply Set.disjoint_left.mpr
      intro b hb hbr
      exact hn ⟨a,b,hb,ha.1,lt_of_le_of_ne ha.2 (miss _ ha.1),hbr.1,
        lt_of_le_of_ne hbr.2 (miss _ hbr.1).symm⟩
    obtain ⟨V,hv,hl,hr⟩ := (clopen_separation_iff hc hd).mpr sep
    let g := V.piecewise f (fun p => f p - 2 * π)
    have hg : Continuous g := Continuous.piecewise (by simp [hv.frontier_eq])
      hf (hf.sub continuous_const)
    refine h ⟨g,hg,?_,?_⟩
    · intro p
      by_cases hp : p ∈ V
      · simp [g,hp,f]
      · simp [g,hp,f,Circle.exp_sub,Circle.exp_two_pi]
    · intro p hp
      change y p = 0 at hp
      rcases lt_or_gt_of_ne (miss p hp) with e|e
      · have hpv := hl (show p ∈ L from ⟨hp,e.le⟩)
        simp [g,hpv,f,hp,angle_left e]
      · have hpv : p ∉ V := fun h => Set.disjoint_left.mp hr h ⟨hp,e.le⟩
        simp [g,hpv,f,hp,angle_right e]
  · rintro ⟨a,b,hb,ha,ha',hc,hc'⟩ ⟨l,hl,he,hz⟩
    have hlo : f a - l a = 0 := by simp [f,ha,angle_left ha',hz a ha]
    have hhi : f b - l b = 2 * π := by simp [f,hc,angle_right hc',hz b hc]
    obtain ⟨p,_,hp⟩ := isConnected_connectedComponent.isPreconnected.intermediate_value
      mem_connectedComponent hb (hf.sub hl).continuousOn
      (show π ∈ Icc (f a - l a) (f b - l b) by rw [hlo,hhi]; constructor <;> linarith [pi_pos])
    apply Circle.exp_pi_ne_one
    rw [← hp, Circle.exp_sub, he]
    exact div_self' _

/-- One and the same connected component supplies all the outward
directions. The two boundary directions occur in the first two clauses. -/
theorem outward_rays (hx : Continuous x) (hy : Continuous y) (up : ∀ p, 0 ≤ y p)
    (miss : ∀ p, y p = 0 → x p ≠ 0)
    (he : Essential {p | y p = 0} (fun p => Circle.exp (angle (x p) (y p)))) :
    ∃ K : Set X, IsCompact K ∧ IsConnected K ∧
      (∃ a ∈ K, y a = 0 ∧ x a < 0) ∧ (∃ b ∈ K, y b = 0 ∧ 0 < x b) ∧
      ∀ r : ℝ, ∃ p ∈ K, 0 < y p ∧ x p = r * y p := by
  obtain ⟨a,b,hb,ha,ha',hc,hc'⟩ := (outer_arc_iff hx hy up miss).mp he
  refine ⟨connectedComponent a,isClosed_connectedComponent.isCompact,
    isConnected_connectedComponent,⟨a,mem_connectedComponent,ha,ha'⟩,⟨b,hb,hc,hc'⟩,?_⟩
  intro r
  obtain ⟨p,hp,eq⟩ := isConnected_connectedComponent.isPreconnected.intermediate_value₂
    mem_connectedComponent hb hx.continuousOn (continuous_const.mul hy).continuousOn
    (show x a ≤ r * y a by simpa [ha] using ha'.le)
    (show r * y b ≤ x b by simpa [hc] using hc'.le)
  refine ⟨p,hp,lt_of_le_of_ne (up p) ?_,eq⟩
  intro h
  exact miss p h.symm (by simpa [← h] using eq)

end SquarePeg.OuterArc
