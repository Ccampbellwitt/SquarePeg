import SquarePeg.AlignedIncidence
import SquarePeg.DegreeComponent

/-!
# A normalized argument for marked exchange

Normalize Q,C,B to 0,1,i. The mark w approaches B along the arc
from C to B. Use the reverse subarc from B to w as the homotopy,
so even a whole set of mergers has the same real lift zero.
-/

noncomputable section
namespace SquarePeg.MarkedEscape
open Set RelativePhase AlignedIncidence
open scoped unitInterval

def ratio (w : ℂ) : ℂ :=
  (1 - Complex.I) * ((w - (1 + Complex.I)) / (w - 1))

private theorem factor : (1 : ℂ) - Complex.I ≠ 0 := by
  intro e
  have := congrArg Complex.re e
  simp at this

theorem ratio_B : ratio Complex.I = 1 := by
  unfold ratio
  have h : Complex.I - 1 ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.mpr factor
  field_simp

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- P is the family of reverse subarcs B to Y. No choice of a
triangle label or of an argument on the entire Jordan curve is needed. -/
theorem mark_lift (P : X × I → ℂ)
    (hc : Continuous P) (hB : ∀ x, P (x,0) = Complex.I)
    (hC : ∀ p, P p ≠ 1) (hA : ∀ p, P p ≠ 1 + Complex.I)
    (merger : ∀ x, P (x,1) = Complex.I → ∀ t, P (x,t) = Complex.I) :
    ∃ θ : X × I → ℝ, Continuous θ ∧
      (∀ p, Circle.exp (θ p) = bearing (ratio (P p))) ∧
      (∀ x, θ (x,0) = 0) ∧ ∀ x, P (x,1) = Complex.I → θ (x,1) = 0 := by
  let D := fun p => ratio (P p)
  have hd : Continuous D := continuous_const.mul
    ((hc.sub continuous_const).div (hc.sub continuous_const)
      (fun p => sub_ne_zero.mpr (hC p)))
  have nd (p) : D p ≠ 0 := mul_ne_zero factor
    (div_ne_zero (sub_ne_zero.mpr (hA p)) (sub_ne_zero.mpr (hC p)))
  let Z := {p : X × I | p.2 = 0 ∨ P (p.1,1) = Complex.I}
  let stretch := fun p : I × (X × I) => (p.2.1,p.1 * p.2.2)
  have hs : Continuous stretch := (continuous_fst.comp continuous_snd).prodMk (by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  have hi : ¬ Essential Z (fun p => bearing (D p)) := by
    intro bad
    have h : Essential Z (fun _ => Circle.exp 0) :=
      essential_homotopy bad _ ((continuous_bearing hd nd).comp hs) 1 0
        (fun x => by simp [stretch])
        (fun x => by simp [D,stretch,hB,ratio_B,bearing])
        (by
          rintro t ⟨x,u⟩ (hu | hm)
          · change u = 0 at hu
            simp [D,stretch,hu,hB]
          · simp [D,stretch,merger x hm])
    exact h ⟨fun _ => 0,continuous_const,fun _ => rfl,fun _ _ => rfl⟩
  obtain ⟨θ,ht,he,hz⟩ := not_not.mp hi
  exact ⟨θ,ht,he,fun x => hz (x,0) (.inl rfl),fun x hx => hz (x,1) (.inr hx)⟩

/-- The lifted edge direction is exactly the direction of i−1.
On that ray the prescribed CY distance is strictly below the leg. -/
theorem edge_of_direction {w : ℂ} (hc : w ≠ 1) (ha : w ≠ 1 + Complex.I)
    (he : bearing (ratio w) = bearing (Complex.I - 1)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ w = 1 + t * Complex.I ∧ ‖w - 1‖ = t := by
  have hn : ratio w ≠ 0 := mul_ne_zero factor
    (div_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hc))
  have hj : Complex.I - 1 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr factor
  let r := ‖ratio w‖ / ‖Complex.I - 1‖
  have hr : 0 < r := div_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hj)
  have radial (z : ℂ) : (‖z‖ : ℂ) * (bearing z : ℂ) = z :=
    Complex.norm_mul_exp_arg_mul_I z
  have eq : ratio w = (r : ℂ) * (Complex.I - 1) := by
    calc
      _ = (‖ratio w‖ : ℂ) * (bearing (ratio w) : ℂ) := (radial _).symm
      _ = (r : ℂ) * ((‖Complex.I - 1‖ : ℂ) * (bearing (Complex.I - 1) : ℂ)) := by
        rw [he, ← mul_assoc, ← Complex.ofReal_mul]
        unfold r
        rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hj)]
      _ = _ := by rw [radial]
  have heq : (w - (1 + Complex.I)) / (w - 1) = -(r : ℂ) := by
    apply mul_left_cancel₀ factor
    change ratio w = _
    rw [eq]; ring
  rw [div_eq_iff (sub_ne_zero.mpr hc)] at heq
  let t := 1 / (1 + r)
  have ht : 0 < t := by unfold t; positivity
  have hlt : t < 1 := by unfold t; exact (div_lt_one (by linarith)).mpr (by linarith)
  have hwt : w = 1 + t * Complex.I := by
    unfold t
    push_cast
    have hr' : (1 : ℂ) + r ≠ 0 := by
      exact_mod_cast (show (1:ℝ) + r ≠ 0 by linarith)
    field_simp
    linear_combination heq
  refine ⟨t,ht,hlt,hwt,?_⟩
  rw [hwt,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]


theorem direction_ne_zero {a : ℝ}
    (h : Circle.exp a = bearing (Complex.I - 1)) : a ≠ 0 := by
  intro he
  rw [he,Circle.exp_zero] at h
  have hr : (‖Complex.I - 1‖ : ℂ) * (bearing (Complex.I - 1) : ℂ) = Complex.I - 1 :=
    Complex.norm_mul_exp_arg_mul_I _
  rw [← h] at hr
  have := congrArg Complex.im hr
  simp at this

/-- The closed side of the angular level away from the merger. -/
def side (θ : X → ℝ) (a : ℝ) := {x | a * a ≤ a * θ x}

omit [CompactSpace X] in
theorem closed_side {θ : X → ℝ} (hc : Continuous θ) (a : ℝ) :
    IsClosed (side θ a) := isClosed_le continuous_const (continuous_const.mul hc)

/-- Remaining degree input on a compact side. The edge and the two
other faces are permitted in the abstract boundary identity. Only the
edge is assumed to carry nonzero total degree. -/
structure BoundaryIndex {S : Type*} [TopologicalSpace S] (edge low merge : Set S)
    {R : Type*} [AddZeroClass R] (d : Set S → R) : Prop where
  empty : d ∅ = 0
  odd : d univ ≠ 0
  add : ∀ V W, IsClopen V → IsClopen W → Disjoint V W → d (V ∪ W) = d V + d W
  support : ∀ V, IsClopen V → Disjoint V edge → d V = 0
  boundary : ∀ V, IsClopen V → Disjoint V low → Disjoint V merge → d V = 0

/-- X is the compact truncated configuration space including possible
Y=B mergers. L is the triangle leg, w is the normalized mark, and CY=e.
A localized boundary index gives a connected family in X with no
mergers, crossing from the open edge to leg δ. In particular the same
component attains every leg length from δ through e. -/
theorem escape (w : X → ℂ) (L θ : X → ℝ) {e δ a : ℝ}
    (hl : Continuous L) (ht : Continuous θ) (hδ : δ ≤ e)
    (pos : ∀ x, 0 < L x) (length : ∀ x, L x * ‖w x - 1‖ = e)
    (hc : ∀ x, w x ≠ 1) (ha : ∀ x, w x ≠ 1 + Complex.I)
    (lift : ∀ x, Circle.exp (θ x) = bearing (ratio (w x)))
    (merger : ∀ x, w x = Complex.I → θ x = 0)
    (ray : Circle.exp a = bearing (Complex.I - 1))
    {R : Type*} [AddZeroClass R] (d : Set ↥(side θ a) → R)
    (idx : BoundaryIndex {x : ↥(side θ a) | θ x = a}
      {x | L x = δ} {x | w x = Complex.I} d) :
    ∃ S : Set X, IsCompact S ∧ IsConnected S ∧ S ⊆ side θ a ∧
      (∀ x ∈ S, w x ≠ Complex.I) ∧
      (∃ x ∈ S, θ x = a ∧ e < L x ∧
        ∃ t : ℝ, 0 < t ∧ t < 1 ∧ w x = 1 + t * Complex.I) ∧
      (∃ y ∈ S, L y = δ) ∧ (∃ y ∈ S, L y = e) ∧ Icc δ e ⊆ L '' S := by
  have free (x : ↥(side θ a)) : w x ≠ Complex.I := by
    intro eq
    have hx : a * a ≤ a * θ x := x.property
    rw [merger x eq,mul_zero] at hx
    exact not_lt_of_ge hx (by simpa [sq] using sq_pos_of_ne_zero (direction_ne_zero ray))
  letI : CompactSpace ↥(side θ a) :=
    isCompact_iff_compactSpace.mp (closed_side ht a).isCompact
  obtain ⟨x,hx⟩ := LocalDegree.hits_all_closed d idx.empty idx.odd idx.add
  obtain ⟨u,hu,eu⟩ := hx _ (isClosed_eq (ht.comp continuous_subtype_val) continuous_const)
    idx.support
  obtain ⟨v,hv,ev⟩ := hx {y | L y = δ}
    (isClosed_eq (hl.comp continuous_subtype_val) continuous_const) (by
      intro V hV hv'
      exact idx.boundary V hV hv' (disjoint_left.mpr fun y _ hy => free y hy))
  change θ u = a at eu
  change L v = δ at ev
  obtain ⟨t,ht0,ht1,ew,en⟩ := edge_of_direction (hc u) (ha u)
    ((lift u).symm.trans (by rw [eu]; exact ray))
  have large : e < L u := by
    rw [← length u,en]
    exact mul_lt_of_lt_one_right (pos u) ht1
  let S : Set X := Subtype.val '' connectedComponent x
  have hS : IsConnected S := isConnected_connectedComponent.image _
    continuous_subtype_val.continuousOn
  have us : u.val ∈ S := ⟨u,hu,rfl⟩
  have vs : v.val ∈ S := ⟨v,hv,rfl⟩
  refine ⟨S,isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    hS,?_,?_,⟨u,us,eu,large,t,ht0,ht1,ew⟩,⟨v,vs,ev⟩,?_,?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · rintro _ ⟨y,_,rfl⟩
    exact free y
  · exact hS.isPreconnected.intermediate_value vs us hl.continuousOn
      ⟨ev.trans_le hδ, large.le⟩
  · intro z hz
    exact hS.isPreconnected.intermediate_value vs us hl.continuousOn
      ⟨ev.trans_le hz.1, hz.2.trans large.le⟩

end SquarePeg.MarkedEscape
