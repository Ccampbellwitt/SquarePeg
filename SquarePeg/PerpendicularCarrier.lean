import SquarePeg.QuarterPair
import SquarePeg.ExchangeChord

/-!
# Two perpendicular directed chords in the same exact carrier

The input is any continuous injection of the circle. No exclusion of
squares, differentiability, smooth approximation or transversality
is used. The family is invariant under shifting the four marks. The
two chords on it are nondegenerate but may share an endpoint. The
harmonic test below forces all four endpoints distinct in one pair.
-/

noncomputable section
namespace SquarePeg.Exchange
open Set AlignedIncidence
open scoped ComplexConjugate

def vector (γ : Circle → ℂ) (p : Band) := γ (endpoint p) - γ (endpoint (flip p))

def shiftPair (p : Band × Band) := (p.2,flip p.1)

theorem vector_flip (γ : Circle → ℂ) (p : Band) : vector γ (flip p) = -vector γ p := by
  simp [vector,flip_flip]

theorem vector_norm (γ : Circle → ℂ) (p : Band) : ‖vector γ p‖ = chordLength γ p := by
  rw [vector,← dist_eq_norm,dist_comm,chordLength]

theorem vector_cont {γ : Circle → ℂ} (h : Continuous γ) : Continuous (vector γ) :=
  (h.comp continuous_endpoint).sub (h.comp (continuous_endpoint.comp continuous_flip))

def Perpendicular (γ : Circle → ℂ) (K : Set Band) (S : Set (Band × Band)) : Prop :=
  IsCompact S ∧ IsConnected S ∧ S ⊆ K ×ˢ K ∧
    (∀ p ∈ S, vector γ p.2 = Complex.I * vector γ p.1) ∧ ∀ p ∈ S, shiftPair p ∈ S

/-- Both diagonals of each member have length e on the very same
carrier, and the family is invariant under the cyclic step. -/
theorem perpendicular_on {γ : Circle → ℂ} (hc : Continuous γ) {K : Set Band}
    (hk : Carrier K) {e : ℝ} (he : 0 < e) (level : ∀ p ∈ K, chordLength γ p = e) :
    ∃ S, Perpendicular γ K S := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk.1
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp hk.2.1
  let s := fun p : K => (⟨flip p,hk.2.2 p p.property⟩ : K)
  let v := fun p : K => vector γ p / (e : ℂ)
  have hs : Continuous s := (continuous_flip.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Involutive s := fun p => Subtype.ext (flip_flip _)
  have hv : Continuous v := ((vector_cont hc).comp continuous_subtype_val).div_const _
  have unit (p : K) : ‖v p‖ = 1 := by
    unfold v
    rw [norm_div,vector_norm,level _ p.property,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos he,div_self he.ne']
  have odd (p : K) : v (s p) = -v p := by
    change vector γ (flip p) / (e:ℂ) = -(vector γ p / (e:ℂ))
    rw [vector_flip,neg_div]
  obtain ⟨S,k,c,per,rot⟩ := Quarter.quarter_pairs s hs hi v hv unit odd
  let F := fun p : K × K => (p.1.val,p.2.val)
  have hf : Continuous F := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  refine ⟨F '' S,k.image hf,c.image F hf.continuousOn,?_,?_,?_⟩
  · rintro _ ⟨p,_,rfl⟩
    exact ⟨p.1.property,p.2.property⟩
  · rintro _ ⟨p,hp,rfl⟩
    have eq := per p hp
    unfold v at eq
    rw [← mul_div_assoc] at eq
    exact (div_left_inj' (Complex.ofReal_ne_zero.mpr he.ne')).mp eq
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,rot p hp,rfl⟩

/-- No input carrier or length is needed. -/
theorem exact_perpendicular_carrier {γ : Circle → ℂ} (hc : Continuous γ)
    (hin : Function.Injective γ) :
    ∃ (e : ℝ) (K : Set Band) (S : Set (Band × Band)), 0 < e ∧ Carrier K ∧
      (∀ p ∈ K, chordLength γ p = e) ∧ Perpendicular γ K S := by
  obtain ⟨e,he,⟨K,hk,level⟩,_⟩ := exact_chord_length hc hin
  obtain ⟨S,hS⟩ := perpendicular_on hc hk he level
  exact ⟨e,K,S,he,hk,level,hS⟩

/-- A continuous real reading can be balanced across a single step
on this family. -/
theorem Perpendicular.balance {γ : Circle → ℂ} {K : Set Band} {S : Set (Band × Band)}
    (hs : Perpendicular γ K S) (f : Band × Band → ℝ) (hf : Continuous f)
    (neg : ∀ p ∈ S, f (shiftPair p) = - f p) :
    ∃ p ∈ S, f p = 0 := by
  obtain ⟨p,hp⟩ := hs.2.1.nonempty
  have hq := hs.2.2.2.2 p hp
  rcases le_total (f p) 0 with h|h
  · exact hs.2.1.isPreconnected.intermediate_value hp hq hf.continuousOn
      (show (0:ℝ) ∈ Icc (f p) (f (shiftPair p)) from ⟨h,by rw [neg p hp]; linarith⟩)
  · exact hs.2.1.isPreconnected.intermediate_value hq hp hf.continuousOn
      (show (0:ℝ) ∈ Icc (f (shiftPair p)) (f p) from ⟨by rw [neg p hp]; linarith,h⟩)

private theorem circle_product {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    ((a-b)*(c-d))^2 = (↑‖(a-b)*(c-d)‖ : ℂ)^2 * (a*b*c*d) := by
  have aux (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      conj (x-y) * (x*y) = -(x-y) := by
    rw [map_sub,sub_mul,← mul_assoc,Complex.conj_mul',mul_comm x y,← mul_assoc,
      Complex.conj_mul',hx,hy,Complex.ofReal_one]
    ring
  rw [← Complex.mul_conj',map_mul]
  calc
    _ = ((a-b)*(c-d)) * ((-(a-b)) * (-(c-d))) := by ring
    _ = _ := by rw [← aux a b ha hb,← aux c d hc hd]; ring

/-- Balancing the two products gives harmonic division on the
parameter circle. Noncollapsed diagonals exclude the wrong sign. -/
theorem harmonic_identity {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (ac : a ≠ c) (bd : b ≠ d)
    (bal : ‖(a-b)*(c-d)‖ = ‖(b-c)*(d-a)‖) :
    2 * ((a-b)*(c-d)) = (a-c)*(b-d) := by
  have sq : ((a-b)*(c-d))^2 = ((b-c)*(d-a))^2 := by
    rw [circle_product ha hb hc hd,circle_product hb hc hd ha,bal]
    ring
  have e : (a-b)*(c-d) - (b-c)*(d-a) = (a-c)*(b-d) := by ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h
  · rw [h,sub_self] at e
    exact (mul_ne_zero (sub_ne_zero.mpr ac) (sub_ne_zero.mpr bd) e.symm).elim
  · rw [← e,h]
    ring

/-- This particular member has four distinct parameters, even if
other members have shared endpoints. The same connected set S
works for every continuous injective change of circle parameter. -/
theorem Perpendicular.harmonic {γ : Circle → ℂ} {K : Set Band} {S : Set (Band × Band)}
    (hs : Perpendicular γ K S) {e : ℝ} (he : 0 < e) (level : ∀ p ∈ K, chordLength γ p = e)
    (φ : Circle → Circle) (hφ : Continuous φ) (inj : Function.Injective φ) :
    ∃ p ∈ S,
      let a : ℂ := φ (endpoint (flip p.1))
      let b : ℂ := φ (endpoint (flip p.2))
      let c : ℂ := φ (endpoint p.1)
      let d : ℂ := φ (endpoint p.2)
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        2 * ((a-b)*(c-d)) = (a-c)*(b-d) := by
  let z := fun q => ((φ (endpoint q)) : ℂ)
  have hz : Continuous z := continuous_subtype_val.comp (hφ.comp continuous_endpoint)
  let t := fun p : Band × Band => (z (flip p.1) - z (flip p.2)) * (z p.1 - z p.2)
  let u := fun p : Band × Band => (z (flip p.2) - z p.1) * (z p.2 - z (flip p.1))
  have ht : Continuous t := by unfold t; have := continuous_flip; fun_prop
  have hu : Continuous u := by unfold u; have := continuous_flip; fun_prop
  obtain ⟨p,hp,eq⟩ := hs.balance (fun p => ‖t p‖ - ‖u p‖) (ht.norm.sub hu.norm) (by
    intro p _
    simp only [shiftPair,t,u,flip_flip,neg_sub]
    rw [mul_comm (z p.1 - z p.2)])
  have nz (q : Band) (hq : q ∈ K) : z (flip q) ≠ z q := by
    intro h
    have same := inj (Circle.ext h)
    have lev := level q hq
    rw [chordLength,same,dist_self] at lev
    exact he.ne lev
  have ac := nz p.1 (hs.2.2.1 hp).1
  have bd := nz p.2 (hs.2.2.1 hp).2
  have h := harmonic_identity (a := z (flip p.1)) (b := z (flip p.2))
    (c := z p.1) (d := z p.2) (Circle.norm_coe _) (Circle.norm_coe _)
      (Circle.norm_coe _) (Circle.norm_coe _) ac bd (sub_eq_zero.mp eq)
  have nn : t p ≠ 0 := by
    intro zero
    change 2 * t p = _ at h
    rw [zero,mul_zero] at h
    exact mul_ne_zero (sub_ne_zero.mpr ac) (sub_ne_zero.mpr bd) h.symm
  have nu : u p ≠ 0 := norm_ne_zero_iff.mp ((sub_eq_zero.mp eq) ▸ norm_ne_zero_iff.mpr nn)
  unfold t at nn
  unfold u at nu
  have ends := not_or.mp (mt mul_eq_zero.mpr nn)
  have sides := not_or.mp (mt mul_eq_zero.mpr nu)
  exact ⟨p,hp,sub_ne_zero.mp ends.1,ac,(sub_ne_zero.mp sides.2).symm,
    sub_ne_zero.mp sides.1,bd,sub_ne_zero.mp ends.2,h⟩

end SquarePeg.Exchange
