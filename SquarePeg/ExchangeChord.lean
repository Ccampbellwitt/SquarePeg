import SquarePeg.ExchangeLevel

/-!
# Exact chord length on a Jordan parametrization

The two arguments of the chord are the endpoints of the parameter arc
with given midpoint longitude and offset. A connected sweep from end
to end must meet each exact carrier.
-/

noncomputable section
namespace SquarePeg.Exchange

open Set Real

def endpoint (p : Band) : Circle := p.2 * Circle.exp (π * p.1.val)

theorem continuous_endpoint : Continuous endpoint :=
  continuous_snd.mul (Circle.exp.continuous.comp
    (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))

def chordLength (γ : Circle → ℂ) (p : Band) : ℝ :=
  dist (γ (endpoint (flip p))) (γ (endpoint p))

theorem chordLength_flip (γ : Circle → ℂ) (p : Band) :
    chordLength γ (flip p) = chordLength γ p := by
  simp only [chordLength,flip_flip,dist_comm]

theorem chordLength_zero (γ : Circle → ℂ) (z : Circle) : chordLength γ (0,z) = 0 := by
  apply dist_eq_zero.mpr
  apply congrArg γ
  apply Circle.ext
  simp [endpoint,flip,unitInterval.coe_symm_eq,Circle.coe_exp,Complex.exp_pi_mul_I]

theorem chordLength_middle {γ : Circle → ℂ} (hin : Function.Injective γ)
    (p : Band) (hm : height p = 0) : 0 < chordLength γ p := by
  have he : (flip p).1 = p.1 := by
    apply Subtype.ext
    rw [show (flip p).1 = unitInterval.symm p.1 from rfl,unitInterval.coe_symm_eq]
    unfold height at hm
    linarith
  apply dist_pos.mpr
  intro h
  have eq := hin h
  unfold endpoint at eq
  rw [he] at eq
  have hn : -(p.2 : ℂ) = (p.2 : ℂ) := congrArg (fun z : Circle => (z : ℂ)) (mul_right_cancel eq)
  exact p.2.coe_ne_zero ((neg_eq_self ℝ ℂ).mp hn)

/-- There is a positive length shared by an entire carrier of genuine
chords. Every carrier attains the same length somewhere. -/
theorem exact_chord_length {γ : Circle → ℂ} (hc : Continuous γ) (hin : Function.Injective γ) :
    ∃ e : ℝ, 0 < e ∧ (∃ K, Carrier K ∧ ∀ p ∈ K, chordLength γ p = e) ∧
      ∀ D, Carrier D → ∃ p ∈ D, chordLength γ p = e :=
  exact_exchange_level
    ((hc.comp (continuous_endpoint.comp continuous_flip)).dist (hc.comp continuous_endpoint))
    (chordLength_flip γ) (chordLength_zero γ) (chordLength_middle hin)

/-- A connected set meeting the two end circles crosses every invariant
carrier away from the ends. No path selection or compactness of the
crossing set is needed. -/
theorem sweep_meets_carrier {K S : Set Band} (hk : Carrier K)
    (ho : ∀ z, (0,z) ∉ K) (hs : IsConnected S) {u v : Circle}
    (hu : (0,u) ∈ S) (hv : (1,v) ∈ S) : (S ∩ K).Nonempty := by
  haveI : ConnectedSpace Circle :=
    Function.Surjective.connectedSpace (f := Circle.exp)
      (fun z => ⟨_,Circle.exp_arg z⟩) Circle.exp.continuous
  let B := Set.range fun z : Circle => ((0,z) : Band)
  have hb : IsConnected B := isConnected_range (continuous_const.prodMk continuous_id)
  let T := S ∪ B
  have ht : IsConnected T := hs.union ⟨_,hu,u,rfl⟩ hb
  have ht' : IsConnected (T ∪ flip '' T) := by
    have he : flip (1,v) = (0,antipode v) := by
      refine Prod.ext (Subtype.ext ?_) rfl
      simp [flip,unitInterval.coe_symm_eq]
    exact ht.union ⟨_, Or.inr ⟨antipode v,rfl⟩, (1,v),Or.inl hv,he⟩
      (ht.image _ continuous_flip.continuousOn)
  have hi : ∀ p ∈ T ∪ flip '' T, flip p ∈ T ∪ flip '' T := by
    rintro p (h | ⟨x,h,rfl⟩)
    · exact Or.inr ⟨p,h,rfl⟩
    · exact Or.inl (by simpa only [flip_flip] using h)
  have hit : ((T ∪ flip '' T) ∩ K).Nonempty :=
    band_intersection ht' hi hk
  have aux (p : Band) (htp : p ∈ T) (hkp : p ∈ K) : (S ∩ K).Nonempty := by
    rcases htp with h | ⟨z,rfl⟩
    · exact ⟨p,h,hkp⟩
    · exact (ho z hkp).elim
  obtain ⟨p,(h | ⟨q,h,rfl⟩),hp⟩ := hit
  · exact aux p h hp
  · exact aux q h (by simpa only [flip_flip] using hk.2.2 _ hp)

end SquarePeg.Exchange
