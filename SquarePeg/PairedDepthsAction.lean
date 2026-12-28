import SquarePeg.PairedDepthsRecord
/-! Necessary sign conditions and the scalar equations used in degree reduction. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
variable {f g : ℝ → ℝ} {s r t x D h : ℝ}

theorem record_mark_sign
    (p : 0 < x) (cut : x < t)
    (best : ∀ y ∈ Icc 0 t, g y ≤ g t)
    (inside : g t + (t-s) < g x) : t-s < 0 := by
  linarith [best x ⟨p.le,cut.le⟩]

theorem mark_to_shift
    (hx : x = t-h) (hd : D = t-s) (hh : h = f s + g t)
    (root : s + f s - f (s-h) - t = 0) :
    armShift f t x D = 0 ∧ axisGap f g t x D = 0 ∧
    endGap f g t x D = g t + (t-s) - g x := by
  have p : t-D = s := by linarith
  have q : x-D = s-h := by linarith
  unfold armShift axisGap endGap
  rw [p,q]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem shift_to_mark
    (d : armShift f t x D = 0) (e : axisGap f g t x D = 0) :
    let s := t-D
    let h := f s + g t
    t-h = x ∧ s-h = x-D ∧ s+f s-f (s-h)-t = 0 ∧
    g t+(t-s)-g (t-h) = endGap f g t x D := by
  unfold armShift at d
  unfold axisGap at e
  unfold endGap
  dsimp
  have h : t-(f (t-D)+g t) = x := by linarith
  have j : t-D-(f (t-D)+g t) = x-D := by linarith
  rw [h,j]
  exact ⟨rfl,rfl,by linarith,by linarith⟩

/-- For fixed h, the s equation increases with the same margin. -/
theorem mark_order {a b : ℝ} (sf : SlopeRange f a b)
    (ab : a+b < 1) (t h : ℝ) :
    StrictMono (fun s => s + f s - f (s-h) - t) := by
  intro u v e
  have m := unique_shift sf ab t (t-h) (show t-v < t-u by linarith)
  unfold armShift at m
  rw [sub_sub_cancel,sub_sub_cancel,show t-h-(t-v) = v-h by ring,
      show t-h-(t-u) = u-h by ring] at m
  dsimp
  linarith

/-- A south contact cannot lie on or above the upper graph when the
two available secants have product greater than -1. -/
theorem upper_clearance {p q : ℝ}
    (pos : 0 < h) (sec : D = p*h) (sec' : f x - f r = q*(x-r))
    (de : x = r+D) (prod : -1 < p*q) : -f x < h-f r := by
  rw [show x-r = D by linarith,sec] at sec'
  linarith only [sec',mul_pos (show 0 < 1+p*q by linarith) pos]

/-- First variation before eliminating D. The coefficients u,y,v,w are
the heights of the two graphs. No derivative of an arm appears. -/
theorem first_variation (u y v w t x D dt dx dD : ℝ) :
    v*dt-w*dx + u*(dt-dD)-y*(dx-dD) - (t-x)*(dt-dx)+D*dD =
    (v+u-(t-x))*dt + (t-x-y-w)*dx + (D-u+y)*dD := by ring

theorem wedge_boundary {p q : ℝ} (pn : p < 0) (qp : 0 < q) :
    p-q < 0 ∧ 0 < 2*q ∧ p-3*q < 0 := by
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Flow of angles on one reflected octant, in units of π/4. -/
theorem octant_total (k : ℤ) :
    8*((-1+8*(k:ℝ))-4)/8 = -5 + 8*(k:ℝ) := by ring

theorem turning_obstruction
    (hf : InCone f) (hg : InCone g)
    (lip : ∀ u v, |f u - f v| ≤ |u-v|)
    {σ : ℝ} (xp : 0 < x) (last : x ≤ σ)
    (best : ∀ y ∈ Icc 0 x, g y ≤ g x)
    (φ : ℝ → ℝ → ℝ)
    (vert : ContinuousOn (fun z => φ z x) (Icc x σ))
    (horiz : ∀ z ∈ Icc x σ, ContinuousOn (φ z) (Icc (-z) x))
    (start : ∀ z ∈ Icc x σ, 0 < φ z (-z))
    (finish : -6 < φ σ x)
    (north : ∀ z ∈ Icc x σ, φ z x = -6 →
      ∃ d, armShift f z x d = 0 ∧ axisGap f g z x d = 0 ∧ 0 < endGap f g z x d)
    (south : ∀ z ∈ Icc x σ, ∀ y ∈ Icc (-z) x, φ z y = -2 →
      ∃ d, armShift f z y d = 0 ∧ axisGap f g z y d = 0 ∧ endGap f g z y d < 0)
    (k : ℤ) (diag : φ x x = -1+8*(k:ℝ))
    (indexBound : 8*((-1+8*(k:ℝ))-4)/8 ≤ 1) :
    k = 0 := by
  exact index_zero diag
    (negative_turn_impossible hf hg lip xp last best φ vert horiz start finish north south)
    (octant_total k) indexBound

end SquarePeg.ArcReturn.PairedDepths
