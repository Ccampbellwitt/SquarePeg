import SquarePeg.EqualHeight
import SquarePeg.StripCrossing
import SquarePeg.AnchorRotation

/-!
# Pairs of marks on one height level

A turn in the angular coordinate gives a connected sweep of ordered
pairs at equal height. The two marks together obstruct a common lift,
even after dividing both coordinates by any common moving phase.
-/

namespace SquarePeg.Exchange

open Set Real RelativePhase
open scoped unitInterval

/-- Split a loop of winding one at a lowest and a highest point.
The two arcs are parametrized from low to high. Their angular lifts
are in turns. No monotonicity or uniqueness of extrema is required. -/
theorem paired_arc_sweep (f g u v : I → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hu : Continuous u) (hv : Continuous v)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hF : ∀ t, f t ∈ Icc (f 0) (f 1)) (hG : ∀ t, g t ∈ Icc (g 0) (g 1))
    (lo : v 0 - u 0 = 0) (hi : v 1 - u 1 = 1) :
    ∃ P : Set (I × I), IsCompact P ∧ IsConnected P ∧
      (∃ p ∈ P, v p.2 - u p.1 = 0) ∧ (∃ p ∈ P, v p.2 - u p.1 = 1) ∧
      ∀ p ∈ P, f p.1 = g p.2 ∧ v p.2 - u p.1 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨K,hk,ht,ha,hb,he⟩ := equal_height f g hf hg h0 h1 hF hG
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp ht
  let d := fun p : K => v p.val.2 - u p.val.1
  have hd : Continuous d := ((hv.comp continuous_snd).sub
    (hu.comp continuous_fst)).comp continuous_subtype_val
  obtain ⟨S,hs,hc,⟨x,hx,ex⟩,⟨y,hy,ey⟩,h⟩ :=
    strip_crossing hd zero_lt_one ⟨_,ha⟩ ⟨_,hb⟩ lo.le hi.ge
  refine ⟨Subtype.val '' S,hs.image continuous_subtype_val,
    hc.image _ continuous_subtype_val.continuousOn,⟨_,⟨x,hx,rfl⟩,ex⟩,⟨_,⟨y,hy,rfl⟩,ey⟩,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨he _ p.property,h p hp⟩

variable {P X : Type*} [TopologicalSpace P] [PreconnectedSpace P] [TopologicalSpace X]
  {x y : P → X} {r : P → ℝ} {F : X → Circle}

/-- A single lift on the union of the two images is impossible. Only
the ratio is specified, so a moving common reference cancels. -/
theorem pair_essential (hx : Continuous x) (hy : Continuous y) (hr : Continuous r)
    (he : ∀ p, F (y p) / F (x p) = Circle.exp (2 * π * r p))
    (a b : P) (ha : x a = y a) (hb : x b = y b) (ra : r a = 0) (rb : r b = 1) :
    Essential ∅ F := by
  rintro ⟨l,hl,h,_⟩
  let d := fun p => 2 * π * r p - (l (y p) - l (x p))
  have hd : Continuous d := (continuous_const.mul hr).sub ((hl.comp hy).sub (hl.comp hx))
  have h0 : d a = 0 := by simp [d,ha,ra]
  have h1 : d b = 2 * π := by simp [d,hb,rb]
  obtain ⟨p,_,hp⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b)
    hd.continuousOn (show π ∈ Icc (d a) (d b) by rw [h0,h1]; constructor <;> linarith [pi_pos])
  apply Circle.exp_pi_ne_one
  rw [← hp]
  unfold d
  rw [Circle.exp_sub,Circle.exp_sub,h,h,he,div_self']

/-- When the two marks are circle parameters they jointly cover the
circle, even if one of the two individual projections is constant. -/
theorem pair_covers {x y : P → Circle} (hx : Continuous x) (hy : Continuous y)
    (hr : Continuous r) (he : ∀ p, y p / x p = Circle.exp (2 * π * r p))
    (a b : P) (ha : x a = y a) (hb : x b = y b) (ra : r a = 0) (rb : r b = 1)
    (z : Circle) : ∃ p, x p = z ∨ y p = z := by
  let S := range x ∪ range y
  let f : P → S := fun p => ⟨x p, Or.inl ⟨p,rfl⟩⟩
  let g : P → S := fun p => ⟨y p, Or.inr ⟨p,rfl⟩⟩
  have hf : Continuous f := hx.subtype_mk _
  have hg : Continuous g := hy.subtype_mk _
  have h := pair_essential (F := fun u : S => u.val / antipode z) hf hg hr
    (fun p => by simpa only [div_div_div_cancel_right] using he p)
    a b (Subtype.ext ha) (Subtype.ext hb) ra rb
  have hn : z / antipode z ≠ 1 := by
    rw [Ne,div_eq_one]
    intro e
    have e' : (z : ℂ) = -(z : ℂ) := congrArg (fun u : Circle => (u : ℂ)) e
    exact z.coe_ne_zero ((neg_eq_self ℝ ℂ).mp e'.symm)
  obtain ⟨u,hu⟩ := hit h (continuous_subtype_val.div' continuous_const)
    (fun _ h => h.elim) _ hn
  have eq : u.val = z := div_left_injective hu
  rcases u.property with ⟨p,hp⟩ | ⟨p,hp⟩
  · exact ⟨p,Or.inl (hp.trans eq)⟩
  · exact ⟨p,Or.inr (hp.trans eq)⟩

/-- A full turn of pairs cannot escape to one fixed admissible anchor on
a square-free curve. Either endpoint may carry the right angle. -/
theorem square_of_fixed_pair {x y : P → Circle} (hx : Continuous x) (hy : Continuous y)
    (hr : Continuous r) (he : ∀ p, y p / x p = Circle.exp (2 * π * r p))
    (a b : P) (ha : x a = y a) (hb : x b = y b) (ra : r a = 0) (rb : r b = 1)
    {γ : Circle → ℂ} (hc : Continuous γ) (hin : Function.Injective γ)
    (z : Circle) {J : ℂ} (hJ : J ^ 2 = -1) (hj : J.re = 0)
    (had : ∀ p, ∀ t : Circle, x p = t ∨ y p = t →
      γ z + J * (γ t - γ z) ∈ range γ ∨ γ t + J * (γ t - γ z) ∈ range γ) :
    ∃ v : ℂ, v ≠ 0 ∧ γ z + v ∈ range γ ∧ γ z + J * v ∈ range γ ∧
      γ z - v ∈ range γ ∧ γ z - J * v ∈ range γ := by
  have hn : γ (antipode z) ≠ γ z := by
    intro h
    have e : -(z : ℂ) = (z : ℂ) := congrArg (fun u : Circle => (u : ℂ)) (hin h)
    exact z.coe_ne_zero ((neg_eq_self ℝ ℂ).mp e)
  apply square_of_fixed_anchor (isCompact_range hc) (mem_range_self z)
    ⟨_,mem_range_self (antipode z),hn⟩ hJ hj
  rintro _ ⟨t,rfl⟩
  obtain ⟨p,hp⟩ := pair_covers hx hy hr he a b ha hb ra rb t
  exact had p t hp

end SquarePeg.Exchange
