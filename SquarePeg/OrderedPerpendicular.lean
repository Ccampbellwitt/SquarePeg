import SquarePeg.DirectedChordDegree
import SquarePeg.OffsetRay
import SquarePeg.OrderedSector

/-!
# Perpendicular chords in the strict cyclic order

The carrier and the perpendicular family can be specified in
advance. If there is no ordered centered pair there, one connected subset
uses four marks strictly in order and sweeps the open right sector.
The orientation is the sign of the chord degree of the given curve.
-/

noncomputable section
namespace SquarePeg.Exchange
open Set Real ChordAngle AlignedIncidence

/-- The successive increments are positive, add up to one turn,
and give the actual parameters in the indicated orientation. -/
def CyclicMarks (m : ℝ) (p : Band × Band) : Prop :=
  ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a+b+c+d = 2*π ∧
    start p.2 = start p.1 * Circle.exp (m*a) ∧
    endpoint p.1 = start p.2 * Circle.exp (m*b) ∧
    endpoint p.2 = endpoint p.1 * Circle.exp (m*c) ∧
    start p.1 = endpoint p.2 * Circle.exp (m*d)

theorem shiftPair_cont : Continuous shiftPair :=
  continuous_snd.prodMk (continuous_flip.comp continuous_fst)

theorem shiftPair_four (p) : shiftPair (shiftPair (shiftPair (shiftPair p))) = p := by
  simp [shiftPair,flip_flip]

variable {γ : Circle → ℂ} {K : Set Band} {S : Set (Band × Band)}

theorem offset_step {p : Band × Band} (per : vector γ p.2 = Complex.I * vector γ p.1) :
    offset γ (shiftPair p) = Complex.I * offset γ p := by
  have eq : twiceMid γ (flip p.1) = twiceMid γ p.1 := by simp [twiceMid,flip_flip,add_comm]
  simp only [offset,shiftPair,eq,per,div_eq_mul_inv,mul_inv,Complex.inv_I]
  ring

private theorem start_touch {p : Band × Band}
    (per : vector γ p.2 = Complex.I * vector γ p.1)
    (ne : vector γ p.1 ≠ 0) (e : start p.2 = start p.1) :
    offset γ p ^ 2 = -2 * Complex.I := by
  have eq : offset γ p = -1 + Complex.I := by
    apply (div_eq_iff ne).mpr
    rw [add_mul,neg_one_mul,← per]
    change endpoint (flip p.2) = endpoint (flip p.1) at e
    simp only [twiceMid,vector,e]
    ring
  rw [eq,add_sq,Complex.I_sq]
  ring

private theorem quarter_bearing {w : ℂ} (hn : w ≠ 0) :
    bearing (Complex.I * w) = Circle.exp (π/2) * bearing w := by
  apply Circle.ext
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
  rw [Circle.coe_mul,Circle.coe_exp,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I,mul_left_comm _ Complex.I,radial]
  simpa only [norm_mul,Complex.norm_I,one_mul] using radial (Complex.I*w)

private theorem increment {b : Band → ℝ} {m : ℝ} (hm : m = 1 ∨ m = -1)
    (phase : ∀ p ∈ genuine, ∀ s, Circle.exp s = start p →
      Circle.exp (m*s+b p) = bearing (vector γ p))
    {p q : Band} (hp : p ∈ genuine) (hq : q ∈ genuine)
    (hn : vector γ p ≠ 0) (per : vector γ q = Complex.I * vector γ p) :
    start q = start p * Circle.exp (m*(π/2+b p-b q)) := by
  let s := Complex.arg (start p : ℂ)
  let t := Complex.arg (start q : ℂ)
  have es : Circle.exp s = start p := Circle.exp_arg _
  have et : Circle.exp t = start q := Circle.exp_arg _
  have eq : Circle.exp (m*t+b q) = Circle.exp (π/2+(m*s+b p)) := by
    rw [phase q hq t et,per,quarter_bearing hn,Circle.exp_add,phase p hp s es]
  have h : Circle.exp (m*(t-s)) = Circle.exp (π/2+b p-b q) := by
    rw [show m*(t-s) = m*t+b q-(m*s+b q) by ring,Circle.exp_sub,eq,
      ← Circle.exp_sub]
    congr 1
    ring
  have e : Circle.exp (t-s) = Circle.exp (m*(π/2+b p-b q)) := by
    rcases hm with rfl|rfl
    · simpa using h
    · simpa [Circle.exp_neg] using congrArg Inv.inv h
  rw [← et,← es,← e,Circle.exp_sub,mul_div_cancel]

/-- Either four positively ordered marks give a square on this very
family, or one strictly ordered connected subset traverses the full
open right sector of midpoint displacements. -/
theorem Perpendicular.center_or_sector (hs : Perpendicular γ K S)
    (hc : Continuous γ) (hin : Function.Injective γ)
    (nonzero : ∀ p ∈ K, chordLength γ p ≠ 0) :
    ∃ m : ℝ, (m = 1 ∨ m = -1) ∧
      ((∃ p ∈ S, CyclicMarks m p ∧ twiceMid γ p.2 = twiceMid γ p.1) ∨
      ∃ U : Set (Band × Band), U ⊆ S ∧ IsConnected U ∧
        (∀ p ∈ U, CyclicMarks m p ∧ |(offset γ p).im| < (offset γ p).re) ∧
        ∀ k : ℝ, -1 < k → k < 1 → ∃ p ∈ U, (offset γ p).im = k * (offset γ p).re) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hs.1
  letI : ConnectedSpace S := isConnected_iff_connectedSpace.mp hs.2.1
  let r := fun p : S => (⟨shiftPair p,hs.2.2.2.2 p p.property⟩ : S)
  let z := fun p : S => offset γ p
  have hr : Continuous r := (shiftPair_cont.comp continuous_subtype_val).subtype_mk _
  have four (p) : r (r (r (r p))) = p := Subtype.ext (shiftPair_four _)
  have hz : Continuous z :=
    continuousOn_iff_continuous_restrict.mp (hs.offset_cont hc nonzero)
  have per (p : S) : vector γ p.val.2 = Complex.I * vector γ p.val.1 :=
    hs.2.2.2.1 p p.property
  have rot (p) : z (r p) = Complex.I * z p := offset_step (per p)
  have ne (p : S) : vector γ p.val.1 ≠ 0 := by
    rw [← norm_ne_zero_iff,vector_norm]
    exact nonzero _ (hs.2.2.1 p.property).1
  have gp (p : S) : p.val.1 ∈ genuine :=
    genuine_of_ne (nonzero _ (hs.2.2.1 p.property).1)
  obtain ⟨m,b,hm,hb,phase,law⟩ := angle_correction hc hin
  let d := fun p : S => π/2+b p.val.1-b p.val.2
  have hd : Continuous d :=
    (continuous_const.add (hb.comp_continuous (continuous_fst.comp continuous_subtype_val)
      gp)).sub (hb.comp_continuous (continuous_snd.comp continuous_subtype_val)
        (fun p => gp (r p)))
  have sum (p) : d p + d (r p) = π - m*(π-gap p.val.1) := by
    change π/2+b p.val.1-b p.val.2 + (π/2+b p.val.2-b (flip p.val.1)) = _
    rw [law _ (gp p)]
    ring
  have adj (p) : 0 < d p + d (r p) := by
    rw [sum]
    rcases hm with e|e <;> rw [e] <;> linarith [(gp p).1,(gp p).2]
  have inc (p : S) : start p.val.2 = start p.val.1 * Circle.exp (m*d p) :=
    increment hm phase (gp p) (gp (r p)) (ne p) (per p)
  have corner (p) (h : d p = 0) : z p ^ 2 = -2 * Complex.I :=
    start_touch (per p) (ne p) (by simpa [h] using inc p)
  have order (p) (a₀ : 0 < d p) (a₁ : 0 < d (r p)) (a₂ : 0 < d (r (r p)))
      (a₃ : 0 < d (r (r (r p)))) : CyclicMarks m p.val := by
    refine ⟨d p,d (r p),d (r (r p)),d (r (r (r p))),a₀,a₁,a₂,a₃,?_,inc p,?_,?_,?_⟩
    · rw [add_assoc (d p + d (r p)),sum,sum]
      change π - m*(π-gap p.val.1) + (π - m*(π-gap (flip p.val.1))) = _
      rw [gap_flip]
      ring
    · have e := inc (r p)
      change start (flip p.val.1) = start p.val.2 * _ at e
      rwa [start_flip] at e
    · have e := inc (r (r p))
      change start (flip p.val.2) = start (flip p.val.1) * _ at e
      rwa [start_flip,start_flip] at e
    · have e := inc (r (r (r p)))
      change start (flip (flip p.val.1)) = start (flip p.val.2) * _ at e
      rwa [flip_flip,start_flip] at e
  refine ⟨m,hm,?_⟩
  by_cases h : ∃ p ∈ S, CyclicMarks m p ∧ twiceMid γ p.2 = twiceMid γ p.1
  · exact Or.inl h
  right
  have nz (p) : 0 < d p → 0 < d (r p) → 0 < d (r (r p)) →
      0 < d (r (r (r p))) → z p ≠ 0 := fun a b c e =>
    div_ne_zero (sub_ne_zero.mpr (fun eq => h ⟨p,p.property,order p a b c e,eq⟩)) (ne p)
  obtain ⟨T,ct,inside,all⟩ := Quarter.ordered_sweep hr four hz rot d hd nz adj corner
  refine ⟨Subtype.val '' T,?_,ct.image _ continuous_subtype_val.continuousOn,?_,?_⟩
  · rintro _ ⟨p,_,rfl⟩
    exact p.property
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨a₀,a₁,a₂,a₃,left⟩ := inside p hp
    exact ⟨order p a₀ a₁ a₂ a₃,left⟩
  · intro k lo hi
    obtain ⟨p,hp,e⟩ := all k lo hi
    exact ⟨_,⟨p,hp,rfl⟩,e⟩

end SquarePeg.Exchange
