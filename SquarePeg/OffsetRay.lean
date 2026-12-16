import SquarePeg.PerpendicularCarrier

/-!
# The normalized midpoint difference on the perpendicular pair family

Use Q,M on the first chord and C,B on the second. Put
z = (B+C-Q-M)/(M-Q). On each prescribed ray one has either a
centered pair or a strictly positive displacement. The only rays
admitting a shared endpoint are the four through ±1±i.
-/

noncomputable section
namespace SquarePeg.Exchange
open Set RelativePhase AlignedIncidence

def twiceMid (γ : Circle → ℂ) (p : Band) := γ (endpoint p) + γ (endpoint (flip p))

def offset (γ : Circle → ℂ) (p : Band × Band) :=
  (twiceMid γ p.2 - twiceMid γ p.1) / vector γ p.1

def reversePair (p : Band × Band) := (flip p.1,flip p.2)

theorem reverse_cont : Continuous reversePair :=
  (continuous_flip.comp continuous_fst).prodMk (continuous_flip.comp continuous_snd)

theorem offset_reverse (γ : Circle → ℂ) (p : Band × Band) :
    offset γ (reversePair p) = - offset γ p := by
  simp only [offset,reversePair,twiceMid,flip_flip,vector_flip,div_neg]
  rw [add_comm (γ (endpoint (flip p.2))),add_comm (γ (endpoint (flip p.1)))]

variable {γ : Circle → ℂ} {K : Set Band} {S : Set (Band × Band)}

theorem Perpendicular.reverse_mem (hs : Perpendicular γ K S)
    {p} (hp : p ∈ S) : reversePair p ∈ S :=
  hs.2.2.2.2 _ (hs.2.2.2.2 p hp)

theorem Perpendicular.offset_cont (hs : Perpendicular γ K S)
    (hc : Continuous γ) (nz : ∀ p ∈ K, chordLength γ p ≠ 0) :
    ContinuousOn (offset γ) S := by
  have ht : Continuous (twiceMid γ) :=
    (hc.comp continuous_endpoint).add (hc.comp (continuous_endpoint.comp continuous_flip))
  refine ((ht.comp continuous_snd).sub (ht.comp continuous_fst)).continuousOn.div
    ((vector_cont hc).comp continuous_fst).continuousOn ?_
  intro p hp
  exact norm_ne_zero_iff.mp ((vector_norm γ p.1).symm ▸ nz _ (hs.2.2.1 hp).1)

/-- If the two midpoints never agree on this family, the angle of
their difference relative to the first chord has no continuous lift. -/
theorem Perpendicular.offset_essential (hs : Perpendicular γ K S)
    (hc : Continuous γ) (nz : ∀ p ∈ K, chordLength γ p ≠ 0)
    (miss : ∀ p ∈ S, twiceMid γ p.2 ≠ twiceMid γ p.1) :
    Essential (∅ : Set ↥S) (fun p => bearing (offset γ p)) := by
  letI : ConnectedSpace S := isConnected_iff_connectedSpace.mp hs.2.1
  let r : S → S := fun p => ⟨reversePair p,hs.reverse_mem p.property⟩
  have hr : Continuous r := (reverse_cont.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Involutive r := by
    intro p
    apply Subtype.ext
    exact Prod.ext (flip_flip _) (flip_flip _)
  have hn (p : S) : offset γ p ≠ 0 := by
    apply div_ne_zero (sub_ne_zero.mpr (miss _ p.property))
    apply norm_ne_zero_iff.mp
    rw [vector_norm]
    exact nz _ (hs.2.2.1 p.property).1
  have h := inverse_square_essential r hr hi
    (continuous_bearing (continuousOn_iff_continuous_restrict.mp (hs.offset_cont hc nz)) hn)
    (by
      intro p
      change bearing (offset γ (reversePair p)) ≠ bearing (offset γ p)
      rw [offset_reverse]
      exact bearing_neg_ne (hn p))
  rintro ⟨g,hg,eg,_⟩
  apply h
  refine ⟨fun p => -g p - g p,hg.neg.sub hg,?_,fun _ hp => hp.elim⟩
  intro p
  rw [Circle.exp_sub,Circle.exp_neg,eg]
  rfl

/-- Every direction is attained on the very same compact family.
The antipodal step also allows a zero, which is already a square. -/
theorem Perpendicular.offset_ray (hs : Perpendicular γ K S)
    (hc : Continuous γ) (nz : ∀ p ∈ K, chordLength γ p ≠ 0)
    {w : ℂ} (hw : w ≠ 0) :
    ∃ p ∈ S, ∃ t : ℝ, 0 ≤ t ∧ offset γ p = t * w := by
  let f := fun p => (offset γ p / w).im
  have hf : ContinuousOn f S :=
    Complex.continuous_im.comp_continuousOn ((hs.offset_cont hc nz).div_const w)
  have flipf (p) : f (reversePair p) = - f p := by simp [f,offset_reverse,neg_div]
  obtain ⟨a,ha⟩ := hs.2.1.nonempty
  have pair : ∃ p ∈ S, f p = 0 := by
    rcases le_total (f a) 0 with h|h
    · exact hs.2.1.isPreconnected.intermediate_value ha (hs.reverse_mem ha) hf
        (show (0:ℝ) ∈ Icc (f a) (f (reversePair a)) from ⟨h,by rw [flipf]; linarith⟩)
    · exact hs.2.1.isPreconnected.intermediate_value (hs.reverse_mem ha) ha hf
        (show (0:ℝ) ∈ Icc (f (reversePair a)) (f a) from ⟨by rw [flipf]; linarith,h⟩)
  obtain ⟨p,hp,h⟩ := pair
  let t := (offset γ p / w).re
  have eq : offset γ p = t * w := (div_eq_iff hw).mp
    (Complex.ext rfl (show (offset γ p / w).im = (t : ℂ).im from h))
  rcases le_total 0 t with pos|neg
  · exact ⟨p,hp,t,pos,eq⟩
  · exact ⟨reversePair p,hs.reverse_mem hp,-t,neg_nonneg.mpr neg,
      by rw [offset_reverse,eq,Complex.ofReal_neg,neg_mul]⟩

/-- In the unit diagonal frame a shared endpoint forces one of
exactly four displacements. -/
theorem corner_offset {Q C M B : ℂ} (nz : M - Q ≠ 0)
    (per : B-C = Complex.I * (M-Q))
    (touch : C = M ∨ B = M ∨ C = Q ∨ B = Q) :
    let z := (B+C-(M+Q)) / (M-Q)
    z = 1 + Complex.I ∨ z = 1 - Complex.I ∨
    z = -1 + Complex.I ∨ z = -1 - Complex.I := by
  dsimp
  rcases touch with h|h|h|h
  · left
    apply (div_eq_iff nz).mpr
    rw [← h,add_mul,one_mul,← show B-C = Complex.I * (C-Q) by simpa [← h] using per]
    ring
  · right; left
    apply (div_eq_iff nz).mpr
    rw [sub_mul,one_mul,← per,h]
    ring
  · right; right; left
    apply (div_eq_iff nz).mpr
    rw [add_mul,neg_one_mul,← per,h]
    ring
  · right; right; right
    apply (div_eq_iff nz).mpr
    rw [sub_mul,neg_one_mul,← per,h]
    ring

/-- Excluding the four corner directions gives two chords with
four distinct endpoints on each prescribed ray, even if other
members of the family share endpoints. -/
theorem Perpendicular.genuine_ray (hs : Perpendicular γ K S)
    (hc : Continuous γ) (nz : ∀ p ∈ K, chordLength γ p ≠ 0)
    {w : ℂ} (away : w.re^2 ≠ w.im^2) :
    ∃ p ∈ S, ∃ t : ℝ, 0 ≤ t ∧ offset γ p = t * w ∧
      ∀ a ∈ ({p.1,flip p.1} : Set Band), ∀ b ∈ ({p.2,flip p.2} : Set Band),
        γ (endpoint a) ≠ γ (endpoint b) := by
  have hw : w ≠ 0 := by rintro rfl; simp at away
  obtain ⟨p,hp,t,ht,eq⟩ := hs.offset_ray hc nz hw
  have fnz : vector γ p.1 ≠ 0 := by
    rw [← norm_ne_zero_iff,vector_norm]
    exact nz _ (hs.2.2.1 hp).1
  refine ⟨p,hp,t,ht,eq,?_⟩
  intro a ha b hb e
  have touch : γ (endpoint (flip p.2)) = γ (endpoint p.1) ∨
      γ (endpoint p.2) = γ (endpoint p.1) ∨
      γ (endpoint (flip p.2)) = γ (endpoint (flip p.1)) ∨
      γ (endpoint p.2) = γ (endpoint (flip p.1)) := by
    simp only [mem_insert_iff,mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> tauto
  have c := corner_offset fnz (hs.2.2.2.1 p hp) touch
  change offset γ p = _ ∨ offset γ p = _ ∨ offset γ p = _ ∨ offset γ p = _ at c
  have bal : (offset γ p).re^2 = (offset γ p).im^2 ∧ (offset γ p).re^2 = 1 := by
    rcases c with h|h|h|h <;> rw [h] <;> norm_num
  rw [eq,Complex.re_ofReal_mul,Complex.im_ofReal_mul,mul_pow,mul_pow] at bal
  have hn : t^2 ≠ 0 := by intro h; simp [h] at bal
  exact away (mul_left_cancel₀ hn bal.1)

end SquarePeg.Exchange
