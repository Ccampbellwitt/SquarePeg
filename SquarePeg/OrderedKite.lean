import SquarePeg.OrderedPerpendicular
import Mathlib.Tactic.LinearCombination

/-!
# A cyclically ordered kite and a connected family of deformations

Both perpendicular chords keep their common length throughout.
All four coordinates refer to actual curve points. The central
slope gives an equal-diagonal kite, allowing concavity or a flat
angle. The displacement can be positive, even at the central slope.
-/

noncomputable section
namespace SquarePeg.Exchange
open Set Real ChordAngle

variable {γ : Circle → ℂ} {K : Set Band} {S : Set (Band × Band)}

/-- The normalized affine frame on a pair of actual perpendicular chords. -/
theorem pair_frame (hs : Perpendicular γ K S)
    {p} (hp : p ∈ S) {e : ℝ} (he : 0 < e) (level : ∀ q ∈ K, chordLength γ q = e) :
    ∃ Z V : ℂ, V ≠ 0 ∧ 2*‖V‖ = e ∧
      γ (start p.1) = Z-V ∧ γ (endpoint p.1) = Z+V ∧
      γ (start p.2) = Z+(offset γ p-Complex.I)*V ∧
      γ (endpoint p.2) = Z+(offset γ p+Complex.I)*V := by
  have l : ‖vector γ p.1‖ = e := (vector_norm γ _).trans (level _ (hs.2.2.1 hp).1)
  have ne : vector γ p.1 ≠ 0 := norm_ne_zero_iff.mp (l.trans_ne he.ne')
  have off : offset γ p * vector γ p.1 = twiceMid γ p.2 - twiceMid γ p.1 :=
    div_mul_cancel₀ _ ne
  have per := hs.2.2.2.1 p hp
  refine ⟨twiceMid γ p.1 / 2,vector γ p.1 / 2,div_ne_zero ne (by norm_num),?_,?_,?_,?_,?_⟩
  · rw [norm_div,l]
    norm_num
    ring
  · unfold start twiceMid vector
    ring
  · unfold twiceMid vector
    ring
  · unfold twiceMid vector at off per
    unfold start twiceMid vector
    linear_combination -off / 2 - per / 2
  · unfold twiceMid vector at off per
    unfold twiceMid vector
    linear_combination -off / 2 + per / 2

/-- Under the strict parameter inequalities all six pairs of curve
parameters are distinct, independently of the geometry of the image. -/
theorem CyclicMarks.distinct {m : ℝ} (hm : m = 1 ∨ m = -1) {p : Band × Band}
    (order : CyclicMarks m p) :
    start p.1 ≠ start p.2 ∧ start p.1 ≠ endpoint p.1 ∧ start p.1 ≠ endpoint p.2 ∧
      start p.2 ≠ endpoint p.1 ∧ start p.2 ≠ endpoint p.2 ∧ endpoint p.1 ≠ endpoint p.2 := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,sum,ea,eb,ec,ed⟩ := order
  have neq (s : Circle) (x : ℝ) (h : 0 < x) (k : x < 2*π) :
      s ≠ s * Circle.exp (m*x) := by
    intro e
    have bad : Circle.exp (m*x) = 1 := mul_left_cancel (e.symm.trans (mul_one s).symm)
    have ne : Circle.exp x ≠ 1 := by simpa using apart h (by linarith)
    rcases hm with rfl|rfl
    · exact ne (by simpa using bad)
    · exact ne (by simpa [Circle.exp_neg] using bad)
  refine ⟨ea.symm ▸ ?_,?_,?_,?_,?_,?_⟩
  · exact neq _ _ ha (by linarith)
  · rw [eb,ea,mul_assoc,← Circle.exp_add,← mul_add]
    exact neq _ _ (by linarith) (by linarith)
  · exact (ed.symm ▸ neq (endpoint p.2) _ hd (by linarith)).symm
  · rw [eb]
    exact neq _ _ hb (by linarith)
  · rw [ec,eb,mul_assoc,← Circle.exp_add,← mul_add]
    exact neq _ _ (by linarith) (by linarith)
  · rw [ec]
    exact neq _ _ hc (by linarith)

/-- A positive length, carrier, orientation and connected ordered subset
work simultaneously for every slope. In the centered case a singleton
already works for all slopes. -/
theorem exact_ordered_family (hc : Continuous γ) (hin : Function.Injective γ) :
    ∃ (e m : ℝ) (K : Set Band) (S U : Set (Band × Band)),
      0 < e ∧ (m = 1 ∨ m = -1) ∧ Carrier K ∧
      (∀ q ∈ K, chordLength γ q = e) ∧ Perpendicular γ K S ∧
      U ⊆ S ∧ IsConnected U ∧ (∀ p ∈ U, CyclicMarks m p) ∧
      ∀ k : ℝ, -1 < k → k < 1 → ∃ p ∈ U, ∃ a : ℝ, 0 ≤ a ∧
        offset γ p = a * (1 + k * Complex.I) := by
  obtain ⟨e,K,S,he,hk,level,hs⟩ := exact_perpendicular_carrier hc hin
  obtain ⟨m,hm,h⟩ := hs.center_or_sector hc hin (fun q hq => (level q hq).trans_ne he.ne')
  rcases h with ⟨p,hp,c,eq⟩|⟨U,sub,cu,good,hit⟩
  · exact ⟨e,m,K,S,{p},he,hm,hk,level,hs,singleton_subset_iff.mpr hp,isConnected_singleton,
      by rintro q h; rw [show q = p from h]; exact c,
      fun _ _ _ => ⟨p,rfl,0,le_rfl,by simp [offset,eq]⟩⟩
  refine ⟨e,m,K,S,U,he,hm,hk,level,hs,sub,cu,fun p hp => (good p hp).1,?_⟩
  intro k lo hi
  obtain ⟨p,hp,slope⟩ := hit k lo hi
  refine ⟨p,hp,(offset γ p).re,(abs_nonneg _).trans (good p hp).2.le,?_⟩
  apply Complex.ext <;> simp [slope,mul_comm]

/-- Four actual points of every Jordan image form an ordered kite
with equal nonzero perpendicular diagonals. The horizontal shift a
is nonnegative. We have a square precisely at a = 0. -/
theorem ordered_kite (hc : Continuous γ) (hin : Function.Injective γ) :
    ∃ (m : ℝ) (p : Band × Band) (Z V : ℂ) (a : ℝ),
      (m = 1 ∨ m = -1) ∧ CyclicMarks m p ∧ V ≠ 0 ∧ 0 ≤ a ∧
      γ (start p.1) = Z-V ∧ γ (endpoint p.1) = Z+V ∧
      γ (start p.2) = Z+(a-Complex.I)*V ∧
      γ (endpoint p.2) = Z+(a+Complex.I)*V := by
  obtain ⟨e,m,K,S,U,he,hm,_,level,hs,sub,_,order,hit⟩ := exact_ordered_family hc hin
  obtain ⟨p,hp,a,ha,eq⟩ := hit 0 (by norm_num) (by norm_num)
  obtain ⟨Z,V,ne,_,q,r,c,b⟩ := pair_frame hs (sub hp) he level
  simp only [Complex.ofReal_zero,zero_mul,add_zero,mul_one] at eq
  rw [eq] at c b
  exact ⟨m,p,Z,V,a,hm,order p hp,ne,ha,q,r,c,b⟩

end SquarePeg.Exchange
