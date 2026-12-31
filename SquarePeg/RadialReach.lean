import SquarePeg.DiagonalFibers

/-! A strict support comparison for a connected family with two extra marks.
The observer reading is needed only off the entire C projection. -/
noncomputable section

namespace SquarePeg.RadialReach
open Set

/-- The endpoints are distinct and the parameter is strictly interior. -/
def Inside (x z y : ℂ) : Prop :=
  x ≠ y ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = x + (t : ℂ) * (y - x)

def StrictSupport (F : ℂ → ℝ) : Prop :=
  ∀ x z y : ℂ, Inside x z y → F z < max (F x) (F y)

/-- The positive quadratic correction is essential when the endpoints
have the same distance from the origin. -/
theorem norm_sq_strict : StrictSupport (fun z => ‖z‖ ^ 2) := by
  rintro x z y ⟨ne,t,ht,hu,rfl⟩
  have iden : ‖x + (t : ℂ) * (y - x)‖ ^ 2 =
      (1-t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t * (1-t) * ‖y-x‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have pos : 0 < ‖y-x‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)) 2
  have left := mul_le_mul_of_nonneg_left (le_max_left (‖x‖ ^ 2) (‖y‖ ^ 2))
    (sub_nonneg.mpr hu.le)
  have right := mul_le_mul_of_nonneg_left (le_max_right (‖x‖ ^ 2) (‖y‖ ^ 2)) ht.le
  change ‖x + (t : ℂ) * (y - x)‖ ^ 2 < max (‖x‖ ^ 2) (‖y‖ ^ 2)
  rw [iden]
  linarith only [left, right, mul_pos (mul_pos ht (sub_pos.mpr hu)) pos]

variable {K : Type*} [MetricSpace K]

/-- A value of V at an observer equal to C can be assigned arbitrarily.
It is never used in the comparison. -/
structure Passage (K : Type*) [MetricSpace K] where
  A : K → ℂ
  C : K → ℂ
  S : K → ℂ
  P : K → ℂ
  Q : K → ℂ
  ca : Continuous A
  cc : Continuous C
  cs : Continuous S
  cp : Continuous P
  cq : Continuous Q
  middle : ∀ k, Inside (A k) (C k) (S k)
  low : K
  V : ℂ → K → ℝ
  cont : ∀ R, R ∉ range C → Continuous (V R)
  high : ∀ R, R ∉ range C → ∀ k, A k = R ∨ S k = R ∨ P k = R → 180 < V R k
  hit : ∀ R, R ∉ range C → ∀ k, V R k = 180 → Inside (C k) R (Q k)

def marks (d : Passage K) : Set ℂ :=
  range d.A ∪ (range d.C ∪ (range d.S ∪ range d.P))

/-- A maximizing observer cannot equal C at any configuration. -/
theorem avoids_C (d : Passage K) {F : ℂ → ℝ} (strict : StrictSupport F)
    {R : ℂ} (top : ∀ z ∈ marks d, F z ≤ F R) : R ∉ range d.C := by
  rintro ⟨k,rfl⟩
  have a := top (d.A k) (Or.inl (mem_range_self k))
  have s := top (d.S k) (Or.inr (Or.inr (Or.inl (mem_range_self k))))
  exact (not_lt_of_ge (max_le a s)) (strict _ _ _ (d.middle k))

variable [CompactSpace K] [PreconnectedSpace K]

/-- A single prediction strictly exceeds the support of all four marks.
Neither a path in K nor a continuously chosen maximizer is required. -/
theorem strict_reach (d : Passage K) {F : ℂ → ℝ} (cf : Continuous F)
    (strict : StrictSupport F) {b : ℝ}
    (start : ∀ R, b < F R → R ∉ range d.C → d.V R d.low < 180)
    (above : ∃ z ∈ marks d, b < F z) :
    ∃ k, ∀ z ∈ marks d, F z < F (d.Q k) := by
  obtain ⟨w,hw,large⟩ := above
  have compact : IsCompact (marks d) :=
    (isCompact_range d.ca).union ((isCompact_range d.cc).union
      ((isCompact_range d.cs).union (isCompact_range d.cp)))
  obtain ⟨R,hR,best⟩ := compact.exists_isMaxOn ⟨w,hw⟩ cf.continuousOn
  have top : ∀ z ∈ marks d, F z ≤ F R := fun _ hz => best hz
  have away := avoids_C d strict top
  have witness : ∃ k, d.A k = R ∨ d.S k = R ∨ d.P k = R := by
    change R ∈ range d.A ∨ R ∈ range d.C ∨ R ∈ range d.S ∨ R ∈ range d.P at hR
    rcases hR with ha | hc | hs | hp
    · obtain ⟨k,hk⟩ := ha
      exact ⟨k,Or.inl hk⟩
    · exact (away hc).elim
    · obtain ⟨k,hk⟩ := hs
      exact ⟨k,Or.inr (Or.inl hk)⟩
    · obtain ⟨k,hk⟩ := hp
      exact ⟨k,Or.inr (Or.inr hk)⟩
  obtain ⟨j,hj⟩ := witness
  have lo := start R (large.trans_le (top w hw)) away
  have hi := d.high R away j hj
  obtain ⟨k,eq⟩ := intermediate_value_univ d.low j (d.cont R away)
    (show (180 : ℝ) ∈ Icc _ _ from ⟨lo.le,hi.le⟩)
  have lt := strict _ _ _ (d.hit R away k eq)
  have bound := top (d.C k) (Or.inr (Or.inl (mem_range_self k)))
  have gain : F R < F (d.Q k) := by
    by_contra! h
    exact (not_lt_of_ge (max_le bound h)) lt
  exact ⟨k, fun z hz => (top z hz).trans_lt gain⟩

/-- In coordinates centered at the return point the prediction reaches
strictly farther than every genuine mark in the comparison. -/
theorem norm_sq_reach (d : Passage K) {b : ℝ}
    (start : ∀ R : ℂ, b < ‖R‖ ^ 2 → R ∉ range d.C → d.V R d.low < 180)
    (above : ∃ z ∈ marks d, b < ‖z‖ ^ 2) :
    ∃ k, ∀ z ∈ marks d, ‖z‖ ^ 2 < ‖d.Q k‖ ^ 2 := by
  have cf : Continuous (fun z : ℂ => ‖z‖ ^ 2) := by fun_prop
  exact strict_reach d cf norm_sq_strict start above

/-- The branch with Q strictly between C and P cannot reach the high side. -/
theorem no_outer_P (d : Passage K) {F : ℂ → ℝ} (cf : Continuous F)
    (strict : StrictSupport F) {b : ℝ}
    (start : ∀ R, b < F R → R ∉ range d.C → d.V R d.low < 180)
    (above : ∃ z ∈ marks d, b < F z)
    (outer : ∀ k, Inside (d.C k) (d.Q k) (d.P k)) : False := by
  obtain ⟨k,hi⟩ := strict_reach d cf strict start above
  have c := hi (d.C k) (Or.inr (Or.inl (mem_range_self k)))
  have p := hi (d.P k) (Or.inr (Or.inr (Or.inr (mem_range_self k))))
  exact (not_lt_of_ge (max_le c.le p.le)) (strict _ _ _ (outer k))

end SquarePeg.RadialReach


namespace SquarePeg.RadialReach
open Set LocalDegree
open scoped unitInterval

/-- On the observer arc after A take f = V - 180 and g equal to the
reading at C minus the desired angle. One section distinguishes the
two branches of the minimum over the entire connected lift. -/
theorem ray_lift {B : Type*} [MetricSpace B] [CompactSpace B] [PreconnectedSpace B]
    (a : B) {f g : B × I → ℝ} (cf : Continuous f) (cg : Continuous g)
    (start : ∀ b, 0 < f (b,0) ∧ 0 < g (b,0)) (stop : ∀ b, f (b,1) < 0)
    (separate : ∀ x, f x = 0 → g x ≠ 0)
    (witness : ∀ t, f (a,t) = 0 → g (a,t) < 0) :
    ∃ S : Set (B × I), IsCompact S ∧ IsConnected S ∧ Prod.fst '' S = univ ∧
      ∀ x ∈ S, g x = 0 ∧ 0 < f x := by
  let r (x : B × I) := min (f x) (g x)
  have cr : Continuous r := cf.min cg
  obtain ⟨T,ct,kt,all⟩ := DiagonalFibers.connected_lift a cr
    (fun b => lt_min (start b).1 (start b).2)
    (fun b => lt_of_le_of_lt (min_le_left _ _) (stop b))
  let S : Set (B × I) := Subtype.val '' T
  have full : Prod.fst '' S = univ := by unfold S; rw [image_image]; exact all
  have kS : IsConnected S := kt.image _ continuous_subtype_val.continuousOn
  have zero (x) (hx : x ∈ S) : min (f x) (g x) = 0 := by
    obtain ⟨z,_,rfl⟩ := hx
    exact z.property
  obtain ⟨⟨b,t⟩,hbt,he⟩ := (show a ∈ Prod.fst '' S by rw [full]; trivial)
  change b = a at he
  subst b
  have atA : g (a,t) ≤ f (a,t) := by
    by_contra! h
    have m := zero _ hbt
    rw [min_eq_left h.le] at m
    exact (not_lt_of_ge (m.ge.trans h.le)) (witness t m)
  refine ⟨S,ct.image continuous_subtype_val,kS,full,fun x hx => ?_⟩
  have h : g x < f x := by
    by_contra! bad
    obtain ⟨y,hy,eq⟩ := kS.isPreconnected.intermediate_value₂ hbt hx
      cg.continuousOn cf.continuousOn atA bad
    have m := zero y hy
    rw [eq,min_self] at m
    exact separate y m (eq.trans m)
  have m := zero x hx
  rw [min_eq_right h.le] at m
  exact ⟨m,m.ge.trans_lt h⟩

end SquarePeg.RadialReach
