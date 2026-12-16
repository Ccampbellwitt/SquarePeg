import SquarePeg.DepthTrack
import SquarePeg.FiveMarks

/-!
# An additional return of the prescribed sign

The barrier already has three genuine corners. Obtain a further
mark X with the same support depth as C, on the ray from P
through Q. For one of the two transverse signs all five curve
points are distinct. The prospective fourth corner P is exterior.
-/

namespace SquarePeg.Support
open Set Spokes Exchange RelativePhase
open scoped unitInterval

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {rev : Bool}
  {n : Circle} {Q : ℂ} {C : I → ℂ} {W : ℝ} {K : Set Mark}

theorem Barrier.equal_depth (h : Barrier γ ρ rev n Q C W K) (d : Defining γ ρ)
    (hγ : Continuous γ) (inj : Function.Injective γ) {q : ℝ} (nz : q ≠ 0) :
    ∃ p ∈ K, ∃ X ∈ range γ, ∃ Z ∈ range γ, 0 < depth n (p.1 - Q) ∧ p.2 ∈ Ioo (0:I) 1 ∧
      depth n (X - Q) = depth n (C p.2 - Q) ∧
      depth n (Z - Q) = depth n (C p.2 - Q) ∧
      q * (outward n Q Z).im < q * (outward n Q (C p.2)).im ∧
      q * (outward n Q (C p.2)).im < q * (outward n Q X).im ∧
      depth n (p.1 - Q) • outward n Q X = depth n (X - Q) • outward n Q p.1 := by
  let F := fun z : I × Mark × ℂ × ℂ => (outward n Q z.2.2.1).im
  obtain ⟨S,_,_,ret,full⟩ := h.track d hγ inj nz F
    (Complex.continuous_im.comp ((outward_cont n Q).comp continuous_snd.snd.fst))
  obtain ⟨⟨p,X,Z⟩,m⟩ := full 0
  obtain ⟨hp,hx,hz,pos,inside,eq,ez,high,low,line⟩ := ret _ m
  refine ⟨p,hp,X,hx,Z,hz,pos,inside,eq,ez,low,high,?_⟩
  apply Complex.ext
  · simp only [Complex.smul_re,smul_eq_mul]
    exact mul_comm _ _
  · simp only [Complex.smul_im,smul_eq_mul]
    exact line.trans ((congrArg ((outward n Q p.1).im * ·) eq.symm).trans (mul_comm _ _))

/-- Simultaneous genuine contacts on the very same member of K. -/
theorem Barrier.five (h : Barrier γ ρ rev n Q C W K) (d : Defining γ ρ)
    (hγ : Continuous γ) (inj : Function.Injective γ) :
    ∃ p ∈ K, ∃ X ∈ range γ, ∃ Z ∈ range γ, 0 < depth n (p.1 - Q) ∧ p.2 ∈ Ioo (0:I) 1 ∧
      depth n (X - Q) = depth n (C p.2 - Q) ∧
      depth n (Z - Q) = depth n (C p.2 - Q) ∧
      sideSign rev * (outward n Q Z).im < sideSign rev * (outward n Q (C p.2)).im ∧
      sideSign rev * (outward n Q (C p.2)).im < sideSign rev * (outward n Q X).im ∧
      depth n (p.1 - Q) • outward n Q X = depth n (X - Q) • outward n Q p.1 ∧
      [Q,X,C p.2,cornerB rev p.1 (C p.2),cornerM rev p.1 (C p.2)].Nodup ∧
      sideSign rev * (outward n Q p.1).im < 0 := by
  have nz : sideSign rev ≠ 0 := by cases rev <;> simp [sideSign]
  obtain ⟨p,hp,X,hx,Z,hz,pos,inside,eq,ez,low,high,line⟩ := h.equal_depth d hγ inj nz
  exact ⟨p,hp,X,hx,Z,hz,pos,inside,eq,ez,low,high,line,
    five_marks pos (h.width _) (h.strip _ ((d.zero _).mpr (h.corners _ hp).1).ge).2 eq high line⟩

end SquarePeg.Support
