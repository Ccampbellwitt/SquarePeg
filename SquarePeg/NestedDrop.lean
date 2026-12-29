import SquarePeg.NestedChain

/-! # Downward rays over a connected part of the inner shield

The wall certificate belongs to the full inner set. Restrict the signed
test only after obtaining its two strict signs on the full set.
-/

noncomputable section
namespace SquarePeg.Nested
open Set SidePasting Transport Exchange
open scoped unitInterval

private theorem restricted_hits {X Y Z : Type*} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [MetricSpace Y] [CompactSpace Y] [ConnectedSpace Y]
    [MetricSpace Z] [CompactSpace Z] [ConnectedSpace Z]
    {g : X → ℂ} {f : Y → ℂ} (s : Shields g f) {i : Z → X} (ci : Continuous i) :
    ∃ S : Set (Z × Y), Projects S ∧
      ∀ p ∈ S, Beyond (g (i p.1)) (f p.2) (-Complex.I) := by
  let w : X → ℂ := fun _ => -Complex.I
  have t : Continuous w := continuous_const
  have d (x) : 0 ≤ (w x).re := by simp [w]
  have n (x) : w x ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  obtain ⟨a,m⟩ := s.wall
  have r : ∀ x ∈ range f, 0 ≤ x.re := by rintro _ ⟨x,rfl⟩; exact s.fy _
  have k := isCompact_range s.outer
  have c := isConnected_range s.outer
  obtain ⟨N,L⟩ := far k c s.inner t d n
  obtain ⟨b,p,l,F,cf,neg,pos,zero⟩ := distance k c r s.inner s.gx s.clear m N
  let B := fun v : X × I => g v.1 + (b:ℂ) * blend w v
  have cb : Continuous B := (s.inner.comp continuous_fst).add (continuous_const.mul (blend_cont t))
  have j (v) : 0 ≤ (B v).re := by
    simpa [B,Complex.mul_re] using add_nonneg (s.gx v.1) (mul_nonneg p.le (blend_pos d v))
  have nz (v) : F (B v) ≠ 0 := fun e => L b l p v (zero _ (j v) e)
  have ir := SidePasting.fixed_sign isConnected_univ (cf.comp cb).continuousOn (fun x _ => nz x)
  let R := ray (g ∘ i) (w ∘ i) b
  have cr : Continuous R := ray_cont (s.inner.comp ci) (t.comp ci) b
  have e (x) : 0 < F (R (x,1)) := by
    have p₀ : 0 < F (B (i x,0)) := by simpa [B,blend] using pos (i x)
    have b₁ := ir.resolve_left (fun z => not_lt.mpr p₀.le (z (i x,0) (mem_univ _)))
    simpa [B,blend,R,ray] using b₁ (i x,1) (mem_univ _)
  obtain ⟨A,ka,ca,v,z⟩ := continuum_projection _ (cf.comp cr) 0 1
    (fun x => by simpa [R,ray] using neg (i x)) e
  have hit (y : A) : R y ∈ range f := by
    apply zero _ _ (v _ y.property)
    simpa [R,ray,w,Complex.mul_re] using s.gx (i y.val.1)
  choose H eq using hit
  have u : Continuous H := by
    apply (s.outer.isClosedEmbedding s.injective).isEmbedding.isInducing.continuous_iff.mpr
    rw [show f ∘ H = R ∘ Subtype.val from funext eq]
    exact cr.comp continuous_subtype_val
  let M := fun x : A => (x.val.1,H x)
  have cm : Continuous M := (continuous_fst.comp continuous_subtype_val).prodMk u
  letI : CompactSpace A := isCompact_iff_compactSpace.mp ka
  letI : ConnectedSpace A := isConnected_iff_connectedSpace.mp ca
  refine ⟨range M,⟨isCompact_range cm,isConnected_range cm,?_⟩,?_⟩
  · intro x
    obtain ⟨y,h⟩ := z x
    exact ⟨_,⟨(x,y),h⟩,rfl⟩
  rintro _ ⟨x,rfl⟩
  have pp : 0 < (x.val.2 : ℝ) := by
    refine lt_of_le_of_ne x.val.2.property.1 ?_
    intro h
    apply s.clear (i x.val.1)
    simpa [R,ray,← h] using (show R x ∈ range f from ⟨H x,eq x⟩)
  exact ⟨_,mul_pos pp p,eq x⟩

variable {γ : ℝ → ℂ} {a : Sectors γ} {j o : Test} {K L : Set Plane} {e : ℝ}

theorem Layer.drop (f : Layer a e j o K L) (h : Calibrated a)
    {A : Set Plane} (sub : A ⊆ K)
    (k : IsCompact A) (conn : IsConnected A) :
    ∃ B ⊆ L, IsCompact B ∧ IsConnected B ∧ base o '' B = base j '' A ∧
      ∀ q ∈ B, ∃ p ∈ A, base j p = base o q ∧ acuteGap a o q < acuteGap a j p := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp f.inner.compact
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp f.inner.connected
  letI : CompactSpace L := isCompact_iff_compactSpace.mp f.outer.compact
  letI : ConnectedSpace L := isConnected_iff_connectedSpace.mp f.outer.connected
  letI : CompactSpace A := isCompact_iff_compactSpace.mp k
  letI : ConnectedSpace A := isConnected_iff_connectedSpace.mp conn
  obtain ⟨d,s⟩ := f.shield h
  let i : A → K := fun x => ⟨x.val,sub x.property⟩
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  obtain ⟨S,t,r⟩ := restricted_hits s ci
  let out : A × L → Plane := fun x => x.2.val
  have co : Continuous out := continuous_subtype_val.comp continuous_snd
  have pair (x : A × L) (hx : x ∈ S) :
      base j x.1.val = base o (out x) ∧ acuteGap a o (out x) < acuteGap a j x.1.val := by
    obtain ⟨u,up,eq⟩ := r x hx
    have ne : e ≠ 0 := by rcases f.sign with rfl|rfl <;> norm_num
    have eb : base j x.1.val = base o (out x) := by
      apply equal_base (x := i x.1) (y := x.2) (a := a) (d := d) ne
      rw [eq]
      simp [Complex.mul_re]
    have y := congrArg Complex.im eq
    simp [project,i,Complex.mul_im] at y
    refine ⟨eb,?_⟩
    unfold acuteGap
    rw [eb]
    unfold out
    linarith
  refine ⟨out '' S,?_,t.compact.image co,t.connected.image _ co.continuousOn,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.2.property
  · ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,x.1.property,(pair x hx).1⟩
    rintro ⟨p,hp,rfl⟩
    obtain ⟨q,hq⟩ := t.onto ⟨p,hp⟩
    exact ⟨_,⟨_,hq,rfl⟩,(pair _ hq).1.symm⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,x.1.property,pair x hx⟩

end SquarePeg.Nested
end
