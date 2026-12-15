import SquarePeg.ArcSeparation
import Mathlib.Tactic.Linarith

namespace SquarePeg.ArcGauge
open Set

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- If connected crossings survive arbitrarily close to the zero fiber,
one connected crossing survives on the fiber itself. -/
theorem limit_crossing {e t : X → ℝ} (he : Continuous e) (ht : Continuous t)
    (hn : ∀ x, 0 ≤ e x) {a b : ℝ}
    (near : ∀ δ : ℝ, 0 < δ → ∃ S : Set X, IsConnected S ∧
      (∀ x ∈ S, e x < δ) ∧ (∃ x ∈ S, t x = a) ∧ (∃ y ∈ S, t y = b)) :
    ∃ S : Set X, IsCompact S ∧ IsConnected S ∧ (∀ x ∈ S, e x = 0) ∧
      Icc a b ⊆ t '' S := by
  let Z := {x | e x = 0}
  have hz : IsClosed Z := isClosed_eq he continuous_const
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hz.isCompact
  let L := {x : Z | t x = a}
  let R := {x : Z | t x = b}
  have hl : IsClosed L := isClosed_eq (ht.comp continuous_subtype_val) continuous_const
  have hr : IsClosed R := isClosed_eq (ht.comp continuous_subtype_val) continuous_const
  by_cases h : ∀ x ∈ L, Disjoint (connectedComponent x) R
  · obtain ⟨C,hc,hL,hR⟩ := (OuterArc.clopen_separation_iff hl hr).mpr h
    have hd : Disjoint (Subtype.val '' C) (Subtype.val '' Cᶜ : Set X) := by
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
      exact hy ((Subtype.ext hyx : y = x).symm ▸ hx)
    obtain ⟨U,V,hu,hv,hU,hV,hdv⟩ := normal_separation
      (hc.isClosed.isCompact.image continuous_subtype_val).isClosed
      (hc.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed hd
    let A := U ∩ {x | t x ≠ b}
    let B := V ∩ {x | t x ≠ a}
    have ha : IsOpen A := hu.inter (isClosed_eq ht continuous_const).isOpen_compl
    have hb : IsOpen B := hv.inter (isClosed_eq ht continuous_const).isOpen_compl
    have cover : Z ⊆ A ∪ B := by
      intro x hx
      by_cases mem : (⟨x,hx⟩ : Z) ∈ C
      · exact Or.inl ⟨hU ⟨_,mem,rfl⟩,fun eq => disjoint_left.mp hR mem eq⟩
      · exact Or.inr ⟨hV ⟨⟨x,hx⟩,mem,rfl⟩,fun eq => mem (hL eq)⟩
    obtain ⟨δ,hδ,sub⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x, e x < δ → x ∈ A ∪ B := by
      by_cases hh : (A ∪ B)ᶜ.Nonempty
      · obtain ⟨x,hx,hm⟩ := (ha.union hb).isClosed_compl.isCompact.exists_isMinOn hh
          he.continuousOn
        exact ⟨e x,lt_of_le_of_ne (hn x) (fun eq => hx (cover eq.symm)),
          fun y hy => by_contra fun no => (not_le_of_gt hy) (hm no)⟩
      · exact ⟨1,one_pos,fun x _ => by_contra fun no => hh ⟨x,no⟩⟩
    obtain ⟨S,hs,heS,⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := near δ hδ
    have inc : S ⊆ A ∪ B := fun z hz' => sub z (heS z hz')
    obtain ⟨_,_,hu',hv'⟩ := hs.isPreconnected A B ha hb inc
      ⟨x,hx,(inc hx).resolve_right fun m => m.2 ex⟩
      ⟨y,hy,(inc hy).resolve_left fun m => m.2 ey⟩
    exact (disjoint_left.mp hdv hu'.1 hv'.1).elim
  · push_neg at h
    obtain ⟨x,hx,hn'⟩ := h
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hn'
    have conn := (show IsConnected (connectedComponent x) from isConnected_connectedComponent).image (Subtype.val : Z → X)
      continuous_subtype_val.continuousOn
    refine ⟨_,isClosed_connectedComponent.isCompact.image continuous_subtype_val,conn,?_,?_⟩
    · rintro _ ⟨z,_,rfl⟩
      exact z.property
    · have sub := conn.isPreconnected.intermediate_value
        (show x.val ∈ Subtype.val '' connectedComponent x from ⟨x,mem_connectedComponent,rfl⟩)
        (show y.val ∈ Subtype.val '' connectedComponent x from ⟨y,hy,rfl⟩) ht.continuousOn
      rw [show t x = a from hx, show t y = b from hy'] at sub
      exact sub

/-- The diameter of an actual subarc plus a positive multiple of its
parameter gap is strictly increasing under strict interval inclusion. -/
theorem strict_arc_gauge {Y : Type*} [MetricSpace Y] (γ : ℝ → Y) (hc : Continuous γ)
    {u v x y ε : ℝ} (hε : 0 < ε) (hx : x ≤ u) (hy : v ≤ y)
    (h : x < u ∨ v < y) :
    Metric.diam (γ '' Icc u v) + ε * (v-u) <
    Metric.diam (γ '' Icc x y) + ε * (y-x) := by
  have hg : v-u < y-x := by rcases h with h|h <;> linarith
  exact add_lt_add_of_le_of_lt (Metric.diam_mono (image_mono (Icc_subset_Icc hx hy))
    (isCompact_Icc.image hc).isBounded) (mul_lt_mul_of_pos_left hg hε)

/-- X is the compact ambient space of labelled quartets, including
the perturbation coefficient e and target t. Equality of both
endpoints of different labels is excluded on this protected space. -/
theorem matched_arc_diameters {Y : Type*} [MetricSpace Y] (γ : ℝ → Y)
    (u v : Fin 4 → X → ℝ) (hu : ∀ i, Continuous (u i)) (hv : ∀ i, Continuous (v i))
    (hd : ∀ i, Continuous (fun x => Metric.diam (γ '' Icc (u i x) (v i x))))
    {e t : X → ℝ} (he : Continuous e) (ht : Continuous t) (hn : ∀ x, 0 ≤ e x)
    (sep : ∀ x i j, i < j → u i x = u j x → v i x ≠ v j x)
    {a b : ℝ}
    (near : ∀ δ : ℝ, 0 < δ → ∃ S : Set X, IsConnected S ∧
      (∀ x ∈ S, e x < δ ∧
        (∀ i, Metric.diam (γ '' Icc (u i x) (v i x)) + e x * (v i x-u i x) = t x) ∧
        (∀ i j, i < j → u i x < u j x ∧ v i x < v j x)) ∧
      (∃ x ∈ S, t x = a) ∧ (∃ y ∈ S, t y = b)) :
    ∃ S : Set X, IsCompact S ∧ IsConnected S ∧ Icc a b ⊆ t '' S ∧
      ∀ x ∈ S, e x = 0 ∧
        (∀ i, Metric.diam (γ '' Icc (u i x) (v i x)) = t x) ∧
        (∀ i j, i < j → u i x ≤ u j x ∧ v i x ≤ v j x ∧
          (u i x < u j x ∨ v i x < v j x)) := by
  let Z := {x : X | (∀ i, Metric.diam (γ '' Icc (u i x) (v i x)) +
      e x * (v i x-u i x) = t x) ∧
      (∀ i j, i < j → u i x ≤ u j x ∧ v i x ≤ v j x)}
  have hz : IsClosed Z := by
    dsimp [Z]
    simp only [setOf_and, setOf_forall]
    exact (isClosed_iInter fun i => isClosed_eq
      ((hd i).add (he.mul ((hv i).sub (hu i)))) ht).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        (isClosed_le (hu i) (hu j)).inter (isClosed_le (hv i) (hv j)))
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hz.isCompact
  have approx : ∀ δ : ℝ, 0 < δ → ∃ S : Set Z, IsConnected S ∧
      (∀ x ∈ S, e x < δ) ∧ (∃ x ∈ S, t x = a) ∧ (∃ y ∈ S, t y = b) := by
    intro δ hδ
    obtain ⟨S,hs,hS,⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := near δ hδ
    let f : S → Z := fun z => ⟨z.val,(hS _ z.property).2.1,fun i j hij =>
      let l := (hS _ z.property).2.2 i j hij
      ⟨l.1.le,l.2.le⟩⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    letI : ConnectedSpace S := isConnected_iff_connectedSpace.mp hs
    refine ⟨range f,isConnected_range hf,?_,⟨_,mem_range_self (f := f) ⟨x,hx⟩,ex⟩,
      ⟨_,mem_range_self (f := f) ⟨y,hy⟩,ey⟩⟩
    rintro _ ⟨z,rfl⟩
    exact (hS _ z.property).1
  obtain ⟨S,hs,hc,heS,cover⟩ := limit_crossing (he.comp continuous_subtype_val)
    (ht.comp continuous_subtype_val) (fun z : Z => hn z) approx
  refine ⟨Subtype.val '' S,hs.image continuous_subtype_val,
    hc.image _ continuous_subtype_val.continuousOn,?_,?_⟩
  · rw [image_image]
    exact cover
  · rintro _ ⟨z,hz',rfl⟩
    have ez : e z = 0 := heS z hz'
    refine ⟨ez,fun i => ?_,fun i j hij => ?_⟩
    · simpa [ez] using z.property.1 i
    · obtain ⟨h1,h2⟩ := z.property.2 i j hij
      exact ⟨h1,h2,h1.lt_or_eq.imp_right (fun eq => lt_of_le_of_ne h2 (sep z i j hij eq))⟩


omit [CompactSpace X] in
/-- On reversing either endpoint order, a collision occurs. The
shorter parameter interval must then have at least as long a chord.
Here p is the endpoint being compared and q the remaining endpoint,
in increasing coordinates for a left collision or negated, exchanged
coordinates for a right collision. -/
theorem reversed_order {p q p' q' L L' t : X → ℝ}
    (hp : Continuous p) (hp' : Continuous p')
    {S : Set X} (hc : IsConnected S) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (hstart : p x < p' x) (hend : p' y ≤ p y)
    (mix : ∀ z ∈ S, t z ∈ Icc (0:ℝ) 1 ∧
      (1-t z) * (q z-p z) + t z * L z =
        (1-t z) * (q' z-p' z) + t z * L' z)
    (sep : ∀ z ∈ S, p z = p' z → q z ≠ q' z) :
    ∃ z ∈ S, p z = p' z ∧ 0 < t z ∧
      (q z - q' z) * (L z - L' z) ≤ 0 ∧
      (t z < 1 → (q z - q' z) * (L z - L' z) < 0) := by
  obtain ⟨z,hz,h⟩ := hc.isPreconnected.intermediate_value hy hx
    (hp'.sub hp).continuousOn (show (0:ℝ) ∈ Icc (p' y - p y) (p' x - p x)
      from ⟨sub_nonpos.mpr hend,sub_nonneg.mpr hstart.le⟩)
  have eq : p z = p' z := (sub_eq_zero.mp h).symm
  obtain ⟨⟨tn,tu⟩,hm⟩ := mix z hz
  rw [eq] at hm
  have tp : 0 < t z := by
    refine lt_of_le_of_ne tn fun ht => sep z hz eq ?_
    rw [← ht] at hm
    linarith
  have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr (sep z hz eq))
  have id : t z * ((q z-q' z) * (L z-L' z)) = -(1-t z) * (q z-q' z)^2 := by
    have aux := congrArg (fun a : ℝ => (q z-q' z)*a) hm
    dsimp at aux
    linarith
  refine ⟨z,hz,eq,tp,?_,fun lt => ?_⟩
  · exact nonpos_of_mul_nonpos_right (id.le.trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr tu)) pos.le)) tp
  · exact neg_of_mul_neg_right (id.trans_lt
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr lt)) pos)) tp.le

/-- Moving subarcs have continuous diameter, including when the
parameter interval collapses. Take the supremum on a fixed square. -/
theorem continuous_arc_diameter {T Y : Type*} [TopologicalSpace T] [MetricSpace Y]
    {γ : ℝ → Y} (hc : Continuous γ) {u v : T → ℝ}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ x, u x ≤ v x) :
    Continuous (fun x => Metric.diam (γ '' Icc (u x) (v x))) := by
  let I := Icc (0:ℝ) 1
  let p (x : T) (s : ℝ) := u x + s * (v x - u x)
  let f (x : T) (z : ℝ × ℝ) := dist (γ (p x z.1)) (γ (p x z.2))
  have hk : IsCompact (I ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f p
    fun_prop
  refine (hk.continuous_sSup (f := f) hf).congr ?_
  intro x
  have hp (s : ℝ) (hs : s ∈ I) : p x s ∈ Icc (u x) (v x) := by
    have hh := sub_nonneg.mpr (h x)
    unfold p
    exact ⟨le_add_of_nonneg_right (mul_nonneg hs.1 hh),
      by linarith [mul_le_mul_of_nonneg_right hs.2 hh]⟩
  have cover : Icc (u x) (v x) ⊆ p x '' I := by
    have hpp : Continuous (p x) := by unfold p; fun_prop
    simpa [p,I] using intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
      hpp.continuousOn
  have hne : I.Nonempty := ⟨0,le_rfl,zero_le_one⟩
  have bd := (isCompact_Icc.image (s := Icc (u x) (v x)) hc).isBounded
  apply le_antisymm
  · refine csSup_le ((hne.prod hne).image (f x)) ?_
    rintro _ ⟨z,hz,rfl⟩
    exact Metric.dist_le_diam_of_mem bd ⟨_,hp _ hz.1,rfl⟩ ⟨_,hp _ hz.2,rfl⟩
  · refine Metric.diam_le_of_forall_dist_le_of_nonempty
      ((nonempty_Icc.mpr (h x)).image γ) ?_
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    obtain ⟨a,ha,rfl⟩ := cover hs
    obtain ⟨b,hb,rfl⟩ := cover ht
    have hf' : Continuous (f x) := by unfold f p; fun_prop
    exact le_csSup (hk.image hf').bddAbove ⟨(a,b),⟨ha,hb⟩,rfl⟩

end SquarePeg.ArcGauge
