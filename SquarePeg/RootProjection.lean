import SquarePeg.PhaseLocalization

/-! A continuous scalar equation on a family of intervals has a connected
component over the whole base when the endpoint signs are weakly opposed. -/

namespace SquarePeg.Exchange
open Set RelativePhase
open scoped Real unitInterval

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]

variable {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]

private theorem turn_between (u : Y → ℝ) (hu : Continuous u) (c d : Y)
    (hc : u c = 0) (hd : u d = 1) :
    Essential ({c,d} : Set Y) (fun s => Circle.exp (2 * π * u s)) := by
  rintro ⟨l, hl, he, hz⟩
  let v : Y → ℝ := fun s => 2 * π * u s - l s
  have hv : Continuous v := (continuous_const.mul hu).sub hl
  have h0 : v c = 0 := by simp [v, hc, hz c (by simp)]
  have h1 : v d = 2 * π := by simp [v, hd, hz d (by simp)]
  obtain ⟨s, _, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ c)
    (mem_univ d) hv.continuousOn (show π ∈ Icc (v c) (v d) by
      rw [h0, h1]; constructor <;> linarith [Real.pi_pos])
  apply Circle.exp_pi_ne_one
  rw [← hs]
  unfold v
  rw [Circle.exp_sub, he, div_self']

/-- A strict crossing supports the relative turn, since the two branches
of the argument can switch precisely on the zero set. -/
theorem continuum_root_component [CompactSpace Y] (G : X × Y → ℝ) (hc : Continuous G)
    (c d : Y) (h0 : ∀ x, G (x,c) < 0) (h1 : ∀ x, 0 < G (x,d)) :
    ∃ b : {p | G p = 0}, ∀ x : X, ∃ y ∈ connectedComponent b, y.val.1 = x := by
  let B := {p | G p = 0}
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  let u := fun y => (G (a,y) - G (a,c)) / (G (a,d) - G (a,c))
  have hu : Continuous u :=
    ((hc.comp (continuous_const.prodMk continuous_id)).sub continuous_const).div_const _
  have huc : u c = 0 := by simp [u]
  have hud : u d = 1 := div_self (sub_pos.mpr ((h0 a).trans (h1 a))).ne'
  let θ := fun p : X × Y => 2 * π * u p.2
  have hθ : Continuous θ := continuous_const.mul (hu.comp continuous_snd)
  let f := fun p => if G p ≤ 0 then θ p else θ p - 2 * π
  have hf : ContinuousOn f Bᶜ := by
    apply continuousOn_iff_continuous_restrict.mpr
    have hv : Continuous (fun p : ↥(Bᶜ) => θ p.val) := hθ.comp continuous_subtype_val
    exact continuous_if_le (hc.comp continuous_subtype_val) continuous_const hv.continuousOn
      (hv.sub continuous_const).continuousOn (fun p he => (p.property he).elim)
  refine spanning_component (a := a) (Z := {c,d}) (B := B)
    ((finite_singleton d).insert c).isClosed (isClosed_eq hc continuous_const)
    (Circle.exp.continuous.comp hθ) (turn_between u hu c d huc hud) f hf ?_ ?_
  · intro p _
    unfold f
    split
    · rfl
    · rw [Circle.exp_sub, Circle.exp_two_pi, div_one]
      rfl
  · rintro ⟨x,s⟩ hs
    change s ∈ ({c,d} : Set Y) at hs
    rcases hs with rfl | h
    · exact ⟨(h0 x).ne, by simp [f, θ, huc, (h0 x).le]⟩
    · rw [show s = d from h]
      exact ⟨(h1 x).ne', by simp [f, θ, hud, not_le.mpr (h1 x)]⟩

/-- A parameter-dependent scalar test on any compact connected fiber.
Two fixed witnesses of strict opposite signs suffice, even if no path
in the fiber connects them. -/
theorem continuum_projection [CompactSpace Y] (G : X × Y → ℝ) (hc : Continuous G)
    (c d : Y) (h0 : ∀ x, G (x,c) < 0) (h1 : ∀ x, 0 < G (x,d)) :
    ∃ S : Set (X × Y), IsCompact S ∧ IsConnected S ∧
      (∀ p ∈ S, G p = 0) ∧ ∀ x : X, ∃ y : Y, (x,y) ∈ S := by
  obtain ⟨b,hb⟩ := continuum_root_component G hc c d h0 h1
  letI : CompactSpace {p | G p = 0} :=
    isCompact_iff_compactSpace.mp (isClosed_eq hc continuous_const).isCompact
  refine ⟨Subtype.val '' connectedComponent b,
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn, ?_, ?_⟩
  · rintro _ ⟨p,_,rfl⟩
    exact p.property
  · intro x
    obtain ⟨p,hp,rfl⟩ := hb x
    exact ⟨p.val.2,p,hp,rfl⟩

/-- Strict crossing on intervals. -/
theorem strict_root_component (G : X × I → ℝ) (hc : Continuous G)
    (h0 : ∀ x, G (x,0) < 0) (h1 : ∀ x, 0 < G (x,1)) :
    ∃ b : {p | G p = 0}, ∀ x : X, ∃ y ∈ connectedComponent b, y.val.1 = x :=
  continuum_root_component G hc 0 1 h0 h1

/-- Weak endpoint inequalities suffice. Extend the interval by two collars,
then project the extended roots back to the original zero set. -/
theorem root_component (G : X × I → ℝ) (hc : Continuous G)
    (h0 : ∀ x, G (x,0) ≤ 0) (h1 : ∀ x, 0 ≤ G (x,1)) :
    ∃ b : {p | G p = 0}, ∀ x : X, ∃ y ∈ connectedComponent b, y.val.1 = x := by
  let u := fun s : I => 3 * s.val - 1
  have hu : Continuous u := (continuous_const.mul continuous_subtype_val).sub continuous_const
  let k : I → I := fun s => ⟨max 0 (min 1 (u s)),
    le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hk : Continuous k :=
    (continuous_const.max (continuous_const.min hu)).subtype_mk _
  let P := fun p : X × I => (p.1, k p.2)
  have hp : Continuous P := continuous_fst.prodMk (hk.comp continuous_snd)
  let F := fun p : X × I => G (P p) + (u p.2 - (k p.2).val)
  have hf : Continuous F := (hc.comp hp).add ((hu.comp continuous_snd).sub
    (continuous_subtype_val.comp (hk.comp continuous_snd)))
  have k0 (s : I) (h : u s ≤ 0) : k s = 0 := by
    apply Subtype.ext
    exact max_eq_left (le_trans (min_le_right _ _) h)
  have k1 (s : I) (h : 1 ≤ u s) : k s = 1 := by
    apply Subtype.ext
    change max 0 (min 1 (u s)) = 1
    rw [min_eq_left h, max_eq_right zero_le_one]
  have lo (x : X) : F (x,0) < 0 := by
    have h : u 0 < 0 := by simp [u]
    change G (x,k 0) + (u 0 - (k 0).val) < 0
    rw [k0 0 h.le, show (0 : I).val = 0 from rfl]
    linarith [h0 x]
  have hi (x : X) : 0 < F (x,1) := by
    have h : 1 < u 1 := by norm_num [u]
    change 0 < G (x,k 1) + (u 1 - (k 1).val)
    rw [k1 1 h.le, show (1 : I).val = 1 from rfl]
    linarith [h1 x]
  have proj : ∀ p : {p | F p = 0}, G (P p.val) = 0 := by
    rintro ⟨⟨x,s⟩,h⟩
    change G (x,k s) + (u s - (k s).val) = 0 at h
    change G (x,k s) = 0
    rcases lt_or_ge (u s) 0 with hl | hl
    · rw [k0 s hl.le, show (0 : I).val = 0 from rfl] at h
      linarith [h0 x]
    rcases lt_or_ge 1 (u s) with hr | hr
    · rw [k1 s hr.le, show (1 : I).val = 1 from rfl] at h
      linarith [h1 x]
    have he : (k s).val = u s := by
      change max 0 (min 1 (u s)) = u s
      rw [min_eq_right hr, max_eq_right hl]
    rwa [he, sub_self, add_zero] at h
  let q : {p | F p = 0} → {p | G p = 0} := fun p => ⟨P p.val, proj p⟩
  have hq : Continuous q := (hp.comp continuous_subtype_val).subtype_mk proj
  obtain ⟨b,hb⟩ := strict_root_component F hf lo hi
  have hs : q '' connectedComponent b ⊆ connectedComponent (q b) :=
    (isConnected_connectedComponent.image q hq.continuousOn).subset_connectedComponent
      ⟨b,mem_connectedComponent,rfl⟩
  refine ⟨q b, fun x => ?_⟩
  obtain ⟨p,hp',he⟩ := hb x
  exact ⟨q p, hs ⟨p,hp',rfl⟩, he⟩

/-- A compact connected root family over every base point, with no
assumption of uniqueness, regularity or a continuous selection. -/
theorem root_projection (G : X × I → ℝ) (hc : Continuous G)
    (h0 : ∀ x, G (x,0) ≤ 0) (h1 : ∀ x, 0 ≤ G (x,1)) :
    ∃ S : Set (X × I), IsCompact S ∧ IsConnected S ∧
      (∀ p ∈ S, G p = 0) ∧ ∀ x : X, ∃ s : I, (x,s) ∈ S := by
  obtain ⟨b,hb⟩ := root_component G hc h0 h1
  letI : CompactSpace {p | G p = 0} :=
    isCompact_iff_compactSpace.mp (isClosed_eq hc continuous_const).isCompact
  refine ⟨Subtype.val '' connectedComponent b,
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn, ?_, ?_⟩
  · rintro _ ⟨p,_,rfl⟩
    exact p.property
  · intro x
    obtain ⟨p,hp,rfl⟩ := hb x
    exact ⟨p.val.2,p,hp,rfl⟩

end SquarePeg.Exchange
