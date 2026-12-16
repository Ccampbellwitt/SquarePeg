import SquarePeg.MarkedEscape
import SquarePeg.RootProjection
import SquarePeg.StripCrossing

/-! The angular crossing retains a second actual point on the missing
edge at all protected lengths through the exact exchange level. -/

namespace SquarePeg.MarkedEscape
open Set AlignedIncidence Exchange
open scoped unitInterval

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- On the selected side of an edge level, the angular equation
has a connected family of interior hits on the reverse arcs.
Each parent in the base is retained. -/
theorem edge_cover [ConnectedSpace X] (P : X × I → ℂ)
    (L : X → ℝ) (θ : X × I → ℝ) {a e : ℝ}
    (ht : Continuous θ) (h0 : ∀ x, θ (x,0) = 0)
    (pos : ∀ x, 0 < L x) (hl : ∀ x, L x ≤ e)
    (eq : ∀ x, L x * ‖P (x,1) - 1‖ = e)
    (hc : ∀ p, P p ≠ 1) (ha : ∀ p, P p ≠ 1 + Complex.I)
    (lift : ∀ p, Circle.exp (θ p) = bearing (ratio (P p)))
    (ray : Circle.exp a = bearing (Complex.I - 1))
    (hs : ∀ x, a * a ≤ a * θ (x,1)) :
    ∃ S : Set (X × I), IsCompact S ∧ IsConnected S ∧
      (∀ x, ∃ t, (x,t) ∈ S) ∧ ∀ p ∈ S, 0 < p.2 ∧ p.2 < 1 ∧ θ p = a ∧
        (∃ r : ℝ, 0 < r ∧ r < 1 ∧ P p = 1 + r * Complex.I) ∧
        L p.1 * ‖P p - 1‖ < L p.1 := by
  have ne := direction_ne_zero ray
  let G := fun p => a * θ p - a * a
  have cg : Continuous G := (continuous_const.mul ht).sub continuous_const
  have root (p) (h : G p = 0) :
      θ p = a ∧ (∃ r : ℝ, 0 < r ∧ r < 1 ∧ P p = 1 + r * Complex.I) ∧
      L p.1 * ‖P p - 1‖ < L p.1 := by
    have hθ : θ p = a := mul_left_cancel₀ ne (sub_eq_zero.mp h)
    obtain ⟨r,hp,hu,hz,en⟩ := edge_of_direction (hc p) (ha p)
      ((lift p).symm.trans (by rw [hθ]; exact ray))
    exact ⟨hθ,⟨r,hp,hu,hz⟩,mul_lt_of_lt_one_right (pos _) (en.trans_lt hu)⟩
  have lo (x) : G (x,0) < 0 := by
    unfold G
    rw [h0,mul_zero]
    exact sub_neg.mpr (mul_self_pos.mpr ne)
  have hi (x) : 0 < G (x,1) := by
    refine lt_of_le_of_ne (sub_nonneg.mpr (hs x)) ?_
    intro h
    have hlt := (root (x,1) h.symm).2.2
    rw [eq] at hlt
    exact not_lt_of_ge (hl x) hlt
  obtain ⟨S,hS,cS,hg,all⟩ := continuum_projection G cg 0 1 lo hi
  refine ⟨S,hS,cS,all,?_⟩
  rintro ⟨x,t⟩ hp
  have hg' := hg (x,t) hp
  refine ⟨?_,?_,root _ hg'⟩
  · refine lt_of_le_of_ne (show (0:I) ≤ t from bot_le) ?_
    intro h
    dsimp only at h
    subst t
    exact (lo x).ne hg'
  · refine lt_of_le_of_ne (show t ≤ (1:I) from le_top) ?_
    intro h
    dsimp only at h
    subst t
    exact (hi x).ne hg'.symm

/-- The localized boundary count is the paper input. Trim to [δ,e]
and produce actual marked parameters with the same real lifted level
and strict order at *every* leg length in that interval. -/
theorem simultaneous (P : X × I → ℂ) (L : X → ℝ)
    (θ : X × I → ℝ) {e δ a : ℝ}
    (hl : Continuous L) (ht : Continuous θ) (hδ : δ < e)
    (h0 : ∀ x, θ (x,0) = 0)
    (pos : ∀ x, 0 < L x) (length : ∀ x, L x * ‖P (x,1) - 1‖ = e)
    (hc : ∀ p, P p ≠ 1) (ha : ∀ p, P p ≠ 1 + Complex.I)
    (lift : ∀ p, Circle.exp (θ p) = bearing (ratio (P p)))
    (merger : ∀ x, P (x,1) = Complex.I → θ (x,1) = 0)
    (ray : Circle.exp a = bearing (Complex.I - 1))
    {R : Type*} [AddZeroClass R] (d : Set ↥(side (fun x => θ (x,1)) a) → R)
    (idx : BoundaryIndex {x : ↥(side (fun x => θ (x,1)) a) | θ (x,1) = a}
      {x | L x = δ} {x | P (x,1) = Complex.I} d) :
    ∃ S : Set (X × I), IsCompact S ∧ IsConnected S ∧
      (fun p => L p.1) '' S = Icc δ e ∧
      ∀ p ∈ S, 0 < p.2 ∧ p.2 < 1 ∧ θ p = a ∧
        P (p.1,1) ≠ Complex.I ∧
        (∃ r : ℝ, 0 < r ∧ r < 1 ∧ P p = 1 + r * Complex.I) ∧
        L p.1 * ‖P p - 1‖ < L p.1 := by
  obtain ⟨V,hV,cV,sv,free,_,⟨u,hu,eu⟩,⟨v,hv,ev⟩,_⟩ :=
    escape (fun x => P (x,1)) L (fun x => θ (x,1)) hl
      (ht.comp (continuous_id.prodMk continuous_const)) hδ.le pos length
      (fun _ => hc _) (fun _ => ha _) (fun _ => lift _) merger ray d idx
  letI : CompactSpace V := isCompact_iff_compactSpace.mp hV
  letI : ConnectedSpace V := isConnected_iff_connectedSpace.mp cV
  obtain ⟨U,hU,cU,⟨x,hx,ex⟩,⟨y,hy,ey⟩,bounds⟩ :=
    strip_crossing (f := fun q : ↥V => L q) (hl.comp continuous_subtype_val)
      hδ ⟨u,hu⟩ ⟨v,hv⟩ eu.le ev.ge
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hU
  letI : ConnectedSpace U := isConnected_iff_connectedSpace.mp cU
  let j := fun q : ↥U => q.val.val
  let k := fun p : ↥U × I => (j p.1,p.2)
  have cj : Continuous j := continuous_subtype_val.comp continuous_subtype_val
  have ck : Continuous k := (cj.comp continuous_fst).prodMk continuous_snd
  obtain ⟨W,hW,cW,cover,prop⟩ := edge_cover (P ∘ k) (L ∘ j) (θ ∘ k)
    (ht.comp ck) (fun q => h0 _) (fun _ => pos _) (fun q => (bounds _ q.property).2)
    (fun _ => length _) (fun _ => hc _) (fun _ => ha _) (fun _ => lift _) ray
    (fun q => sv q.val.property)
  refine ⟨k '' W,hW.image ck,cW.image k ck.continuousOn,?_,?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩
      exact bounds _ p.1.property
    intro z hz
    obtain ⟨q,_,eq⟩ := isPreconnected_univ.intermediate_value
      (mem_univ (⟨x,hx⟩ : ↥U)) (mem_univ (⟨y,hy⟩ : ↥U))
      (hl.comp cj).continuousOn (show z ∈ Icc (L (j ⟨x,hx⟩)) (L (j ⟨y,hy⟩)) from
        ⟨ex.trans_le hz.1, hz.2.trans ey.ge⟩)
    obtain ⟨t,ht'⟩ := cover q
    exact ⟨_,⟨(q,t),ht',rfl⟩,eq⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨a1,a2,a3,a4,a5⟩ := prop _ hp
    exact ⟨a1,a2,a3,free _ p.1.val.property,a4,a5⟩

end SquarePeg.MarkedEscape
