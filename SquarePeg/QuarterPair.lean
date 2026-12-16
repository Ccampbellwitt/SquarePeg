import SquarePeg.QuarterLift
import SquarePeg.QuarterSelector

/-!
# Exact pairs on a connected family with an involution

A continuous odd unit direction on a compact connected space admits
one invariant continuum of pairs a quarter-turn apart. The argument
uses both directions of a pair, with no assumption that the original
space is a loop or locally connected.
-/

noncomputable section
namespace SquarePeg.Quarter
open Set AlignedIncidence Exchange
open scoped ComplexConjugate

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]

private theorem bearing_neg {z : ℂ} (nz : z ≠ 0) :
    bearing (-z) = antipode 1 * bearing z := by
  apply Circle.ext
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz))
  rw [Circle.coe_mul,antipode_val,Circle.coe_one,neg_one_mul,mul_neg,radial]
  simpa only [norm_neg] using radial (-z)

/-- Every alternating scalar has a zero on a positively oriented
perpendicular pair. -/
theorem quarter_zero (s : X → X) (hs : Continuous s) (hi : Function.Involutive s)
    (v : X → ℂ) (hv : Continuous v) (unit : ∀ x, ‖v x‖ = 1)
    (odd : ∀ x, v (s x) = -v x) (g : X × X → ℝ) (hg : Continuous g)
    (alt : ∀ x y, g (y,s x) = -g (x,y)) :
    ∃ x y, v y = Complex.I * v x ∧ g (x,y) = 0 := by
  let q := fun p : X × X => v p.2 * conj (v p.1)
  have hq : Continuous q := (hv.comp continuous_snd).mul
    (Complex.continuous_conj.comp (hv.comp continuous_fst))
  have q1 (x : X) : q (x,x) = 1 := by
    simp [q,Complex.mul_conj,Complex.normSq_eq_norm_sq,unit]
  have qT (x y : X) : q (y,x) = conj (q (x,y)) := by
    simp [q,mul_comm]
  have qR (x y : X) : q (y,s x) = -q (y,x) := by
    simp only [q,odd,neg_mul]
  let A := fun p : X × X => max (q p).im 0 * g p
  have ha : Continuous A :=
    ((Complex.continuous_im.comp hq).max continuous_const).mul hg
  let T := fun p : X × X => (⟨(q p).re,A p - A p.swap⟩ : ℂ)
  have ht : Continuous T := continuous_complex_pair.comp
    ((Complex.continuous_re.comp hq).prodMk (ha.sub (ha.comp continuous_swap)))
  have tT (x y : X) : T (y,x) = conj (T (x,y)) := by
    apply Complex.ext <;> simp [T,qT x y]
  have tR (x y : X) : T (y,s x) = -T (x,y) := by
    have a : A (y,s x) = -A (x,y) := by
      simp [A,qR,qT x y,alt]
    have b : A (s x,y) = -A (y,x) := by
      have h : A (y,x) = -A (s x,y) := by
        have qt : q (y,x) = -conj (q (s x,y)) := by rw [← qT, qR]; simp [hi x]
        have e := alt (s x) y
        rw [hi x] at e
        simp [A,qt,e]
      rw [h,neg_neg]
    apply Complex.ext <;> simp [T,a,b,qR,qT x y]
    ring
  by_contra! miss
  have plus (x y : X) (h : q (x,y) = Complex.I) : T (x,y) ≠ 0 := by
    have eq : v y = Complex.I * v x := by
      rw [← h]
      change v y = v y * conj (v x) * v x
      rw [mul_assoc,mul_comm (conj (v x)),show v x * conj (v x) = 1 from q1 x,mul_one]
    intro z
    apply miss x y eq
    have im := congrArg Complex.im z
    simpa [T,A,qT x y,h] using im
  have nz (p) : T p ≠ 0 := by
    rintro z
    obtain ⟨x,y⟩ := p
    have re : (q (x,y)).re = 0 := congrArg Complex.re z
    have sq := Complex.normSq_eq_norm_sq (q (x,y))
    have n : ‖q (x,y)‖ = 1 := by simp [q,norm_mul,unit]
    rw [Complex.normSq_apply,n,re] at sq
    rcases sq_eq_one_iff.mp (show (q (x,y)).im^2 = 1 by nlinarith) with ep|em
    · exact plus x y (Complex.ext re ep) z
    · apply plus y x
      · rw [qT]
        exact Complex.ext re (by simp [em])
      · rw [tT,z,map_zero]
  let H := fun p => bearing (T p)
  have hh : Continuous H := continuous_bearing ht nz
  have diag (x : X) : H (x,x) = 1 := by
    have h : T (x,x) = 1 := by apply Complex.ext <;> simp [T,q1]
    simp [H,h,bearing]
  have rev (x y : X) : H (y,x) = (H (x,y))⁻¹ := by
    unfold H
    rw [tT,bearing_conj (nz _)]
  have step (x y : X) : H (y,s x) = antipode 1 * H (x,y) := by
    unfold H
    rw [tR,bearing_neg (nz _)]
  have absurd := multiplier_one s hs hi H hh diag rev _ step
  have val := congrArg (fun w : Circle => (w:ℂ)) absurd
  norm_num at val

/-- One compact connected set of perpendicular pairs is invariant
under taking the second vector as the first and reversing the first. -/
theorem quarter_pairs (s : X → X) (hs : Continuous s) (hi : Function.Involutive s)
    (v : X → ℂ) (hv : Continuous v) (unit : ∀ x, ‖v x‖ = 1)
    (odd : ∀ x, v (s x) = -v x) :
    ∃ S : Set (X × X), IsCompact S ∧ IsConnected S ∧
      (∀ p ∈ S, v p.2 = Complex.I * v p.1) ∧ ∀ p ∈ S, (p.2,s p.1) ∈ S := by
  let A := {p : X × X | v p.2 = Complex.I * v p.1}
  have cl : IsClosed A :=
    isClosed_eq (hv.comp continuous_snd) (continuous_const.mul (hv.comp continuous_fst))
  let r := fun p : X × X => (p.2,s p.1)
  have cr : Continuous r := continuous_snd.prodMk (hs.comp continuous_fst)
  have four (p) : r (r (r (r p))) = p := by simp [r,hi _]
  have stable : ∀ p ∈ A, r p ∈ A := by
    intro p h
    change v p.2 = Complex.I * v p.1 at h
    change v (s p.1) = Complex.I * v p.2
    rw [odd,h,← mul_assoc,Complex.I_mul_I,neg_one_mul]
  obtain ⟨S,k,c,sub,rot⟩ := invariant_continuum r cr four cl stable (by
    intro g hg ha
    obtain ⟨x,y,h,e⟩ := quarter_zero s hs hi v hv unit odd g hg (fun x y => ha (x,y))
    exact ⟨(x,y),h,e⟩)
  exact ⟨S,k,c,fun _ h => sub h,rot⟩

end SquarePeg.Quarter
