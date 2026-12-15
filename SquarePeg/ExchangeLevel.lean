import SquarePeg.ExchangeIntersection
import SquarePeg.SwapSelector

/-!
# An exact exchange level

The band is the closed ordered-chord cylinder, with angular coordinate
the midpoint of the forward parameter arc. Its two ends have length zero.
An exchange-invariant continuum exists on a single positive level of any
continuous exchange-even length positive on the middle circle.
-/

noncomputable section

namespace SquarePeg.Exchange

open Set RelativePhase AlignedIncidence

abbrev Band := unitInterval × Circle

def flip (p : Band) : Band := (unitInterval.symm p.1, antipode p.2)

theorem flip_flip (p : Band) : flip (flip p) = p :=
  Prod.ext (unitInterval.symm_symm _) (Circle.ext (neg_neg (p.2 : ℂ)))

theorem continuous_flip : Continuous flip := by
  have h : Continuous antipode := by
    apply (continuous_induced_rng (f := fun z : Circle => (z : ℂ)) (g := antipode)).2
    have hv : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    exact hv.neg
  exact (unitInterval.continuous_symm.comp continuous_fst).prodMk (h.comp continuous_snd)

def Carrier (K : Set Band) : Prop :=
  IsCompact K ∧ IsConnected K ∧ ∀ x ∈ K, flip x ∈ K

/-- The coordinate embedding preserves the involution. -/
theorem band_intersection {K L : Set Band} (hk : IsConnected K)
    (hs : ∀ x ∈ K, flip x ∈ K) (hl : Carrier L) :
    (K ∩ L).Nonempty := by
  let j : Band → Cylinder := fun p => (p.2, p.1.val - 1 / 2)
  have hj : Continuous j := continuous_snd.prodMk
    ((continuous_subtype_val.comp continuous_fst).sub continuous_const)
  have eq (p : Band) : swap (j p) = j (flip p) := by
    refine Prod.ext rfl ?_
    simp only [swap,j,flip,unitInterval.coe_symm_eq]
    ring
  have st {S : Set Band} (hs : ∀ x ∈ S, flip x ∈ S) : ∀ y ∈ j '' S, swap y ∈ j '' S := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hs _ hx,(eq x).symm⟩
  obtain ⟨_,⟨x,hx,rfl⟩,y,hy,he⟩ := exchange_intersection
    (hk.image j hj.continuousOn) (hl.2.1.image j hj.continuousOn)
    (hl.1.image hj) (st hs) (st hl.2.2)
  have h : y = x := Prod.ext (Subtype.ext (sub_left_injective (b := (1:ℝ)/2) (congrArg Prod.snd he)))
    (congrArg Prod.fst he)
  exact ⟨x,hx,h ▸ hy⟩

theorem carrier_intersection {K L : Set Band} (hk : Carrier K) (hl : Carrier L) :
    (K ∩ L).Nonempty := band_intersection hk.2.1 hk.2.2 hl

/-- Either a closed invariant set contains a carrier, or a single odd
continuous real function on the band is nonzero on the set. -/
theorem carrier_or_sign {S : Set Band} (hc : IsClosed S) (hi : ∀ x ∈ S, flip x ∈ S) :
    (∃ K, Carrier K ∧ K ⊆ S) ∨
    ∃ f : Band → ℝ, Continuous f ∧ (∀ p, f (flip p) = - f p) ∧ ∀ p ∈ S, f p ≠ 0 := by
  let s : S → S := fun p => ⟨flip p,hi _ p.property⟩
  by_cases h : ∀ x : S, s x ∉ connectedComponent x
  · exact Or.inr (swap_selector_closed flip continuous_flip flip_flip hc hi h)
  push_neg at h
  obtain ⟨x,hx⟩ := h
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc.isCompact
  have hs : Continuous s := (continuous_flip.comp continuous_subtype_val).subtype_mk _
  left
  refine ⟨Subtype.val '' connectedComponent x,
    ⟨isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,?_⟩,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨s y, (connectedComponent_eq hx).symm ▸ hs.mapsTo_connectedComponent x hy,rfl⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property

def mid : unitInterval := ⟨1/2, by constructor <;> norm_num⟩

private theorem mid_fixed : unitInterval.symm mid = mid := by
  apply Subtype.ext
  rw [unitInterval.coe_symm_eq]
  change 1 - (1:ℝ)/2 = 1/2
  norm_num

/-- A continuous odd function constant and nonzero at the bottom has a
whole invariant continuum of zeros. The proof rules out a disjoint odd
zero set by the nonliftability of the equatorial inverse square. -/
theorem zero_carrier {f : Band → ℝ} (hf : Continuous f)
    (ha : ∀ p, f (flip p) = -f p) {c : ℝ} (hc : c ≠ 0) (h0 : ∀ z, f (0,z) = c) :
    ∃ K, Carrier K ∧ ∀ p ∈ K, f p = 0 := by
  let S := {p | f p = 0}
  have hs : ∀ p ∈ S, flip p ∈ S := by
    intro p hp
    show f (flip p) = 0
    rw [ha,show f p = 0 from hp,neg_zero]
  rcases carrier_or_sign (isClosed_eq hf continuous_const) hs with h | ⟨g,hg,hga,hgn⟩
  · exact h.imp (fun _ h => ⟨h.1, fun _ hp => h.2 hp⟩)
  exfalso
  let w := fun p : Band => (f p : ℂ) + ((p.1.val * g p : ℝ) : ℂ) * Complex.I
  have hw : Continuous w := (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp ((continuous_subtype_val.comp continuous_fst).mul hg)).mul
      continuous_const)
  have hn (p : Band) : w p ≠ 0 := by
    intro h
    have e : f p = 0 := by simpa [w] using congrArg Complex.re h
    have e' : p.1.val * g p = 0 := by simpa [w] using congrArg Complex.im h
    have ht := (mul_eq_zero.mp e').resolve_right (hgn p e)
    have hzero : p.1 = 0 := Subtype.ext ht
    exact hc ((h0 p.2).symm.trans (by rw [← hzero]; exact e))
  have hb := continuous_bearing hw hn
  haveI : ConnectedSpace Circle :=
    Function.Surjective.connectedSpace (f := Circle.exp)
      (fun z => ⟨_,Circle.exp_arg z⟩) Circle.exp.continuous
  have hanti : Continuous antipode := by
    apply (continuous_induced_rng (f := fun z : Circle => (z : ℂ)) (g := antipode)).2
    have hv : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    exact hv.neg
  have neq (z : Circle) : bearing (w (mid,antipode z)) ≠ bearing (w (mid,z)) := by
    have hm : flip (mid,z) = (mid,antipode z) := Prod.ext mid_fixed rfl
    have eq : w (mid,antipode z) = - w (mid,z) := by
      have a := ha (mid,z)
      have b := hga (mid,z)
      rw [hm] at a b
      simp only [w,a,b,mul_neg,Complex.ofReal_neg,neg_mul,neg_add]
    rw [eq]
    exact bearing_neg_ne (hn _)
  have e := inverse_square_essential antipode hanti
    (fun z => Circle.ext (neg_neg (z : ℂ)))
    (hb.comp (continuous_const (y := mid) |>.prodMk continuous_id)) neq
  let F := fun p => (bearing (w p))⁻¹ / bearing (w p)
  have hF : Continuous F := hb.inv.div' hb
  let d := (bearing c)⁻¹ / bearing c
  have bad : Essential (∅ : Set Circle) (fun _ => d) := by
    refine essential_homotopy e F hF mid 0 (fun _ => rfl) ?_ (fun _ _ h => h.elim)
    intro z
    simp [F,w,h0,d]
  exact bad ⟨fun _ => Complex.arg (d : ℂ),continuous_const,
    fun _ => Circle.exp_arg d,fun _ h => h.elim⟩

/-- The height is odd and vanishes precisely on the middle circle. -/
def height (p : Band) : ℝ := 2 * p.1.val - 1

theorem continuous_height : Continuous height :=
  (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const

theorem height_flip (p : Band) : height (flip p) = -height p := by
  simp only [height,flip,unitInterval.coe_symm_eq]
  ring

/-- The common value is positive, attained on a whole carrier, and
belongs to the length image of every other carrier. -/
theorem exact_exchange_level {L : Band → ℝ} (hl : Continuous L)
    (heven : ∀ p, L (flip p) = L p) (h0 : ∀ z, L (0,z) = 0)
    (hpos : ∀ p, height p = 0 → 0 < L p) :
    ∃ e : ℝ, 0 < e ∧ (∃ K, Carrier K ∧ ∀ p ∈ K, L p = e) ∧
      ∀ D, Carrier D → ∃ p ∈ D, L p = e := by
  let bounds := {d : ℝ | ∃ K, Carrier K ∧ ∀ x ∈ K, d ≤ L x}
  let e := sSup bounds
  have hb : BddAbove bounds := by
    obtain ⟨m,hm⟩ := (isCompact_univ.image hl).bddAbove
    refine ⟨m,?_⟩
    rintro d ⟨K,hk,h⟩
    obtain ⟨x,hx⟩ := hk.2.1.nonempty
    exact le_trans (h x hx) (hm (mem_image_of_mem L (mem_univ x)))
  obtain ⟨C,hc,ht⟩ := zero_carrier continuous_height height_flip
    (c := -1) (by norm_num) (fun z => by simp [height])
  obtain ⟨x,hx,hmin⟩ := hc.1.exists_isMinOn hc.2.1.nonempty hl.continuousOn
  have hmem : L x ∈ bounds := ⟨C,hc,fun _ h => hmin h⟩
  have ep : 0 < e := lt_of_lt_of_le (hpos x (ht x hx)) (le_csSup hb hmem)
  have hit (K) (hk : Carrier K) : ∃ y ∈ K, L y = e := by
    obtain ⟨a,ha,hlo⟩ := hk.1.exists_isMinOn hk.2.1.nonempty hl.continuousOn
    obtain ⟨b,hb',hhi⟩ := hk.1.exists_isMaxOn hk.2.1.nonempty hl.continuousOn
    have hlow : L a ≤ e := le_csSup hb (show L a ∈ bounds from ⟨K,hk,fun _ h => hlo h⟩)
    have hhigh : e ≤ L b := by
      apply csSup_le (show bounds.Nonempty from ⟨_,hmem⟩)
      rintro d ⟨D,hd,h⟩
      obtain ⟨y,hy,hy'⟩ := carrier_intersection hk hd
      exact le_trans (h _ hy') (hhi hy)
    exact hk.2.1.isPreconnected.intermediate_value ha hb' hl.continuousOn ⟨hlow,hhigh⟩
  refine ⟨e,ep,?_,hit⟩
  have hclosed := isClosed_eq hl (continuous_const (y := e))
  rcases carrier_or_sign hclosed (fun p h => (heven p).trans h) with h | ⟨g,hg,hga,hgn⟩
  · exact h.imp (fun _ h => ⟨h.1, fun _ hp => h.2 hp⟩)
  let f := fun p => L p * g p + (e - L p) * height p
  have hf : Continuous f := (hl.mul hg).add ((continuous_const.sub hl).mul continuous_height)
  have ha (p : Band) : f (flip p) = -f p := by
    simp only [f,heven,hga,height_flip,mul_neg,neg_add]
  have hf0 (z : Circle) : f (0,z) = -e := by simp [f,h0,height]
  obtain ⟨K,hk,hz⟩ := zero_carrier hf ha (neg_ne_zero.mpr ep.ne') hf0
  obtain ⟨y,hy,he⟩ := hit K hk
  have eq := hz _ hy
  simp only [f,he,sub_self,zero_mul,add_zero] at eq
  exact (mul_ne_zero ep.ne' (hgn y he) eq).elim

end SquarePeg.Exchange
