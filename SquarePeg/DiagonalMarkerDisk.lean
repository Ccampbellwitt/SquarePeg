import SquarePeg.MarkerComplement

/-! Sharp squared-radius bound for a disk tangent to an interior point
of the diagonal of a square, with all four vertices outside its open
interior. Coordinates are normalized by the positive side length. -/

namespace SquarePeg.DiagonalMarkerDisk

theorem polygon_bound {l u v : ℝ} (hl : 0 < l) (hr : l < 1)
    (lo : -l ≤ u) (hi : u ≤ 1-l)
    (vp : (1-2*l)*u+v ≤ l^2+(1-l)^2)
    (vm : (1-2*l)*u-v ≤ l^2+(1-l)^2) :
    u^2+v^2 ≤ l^2+(1-l)^2 := by
  let t := u+l
  let z := (1-t)*(1-l)+t*l
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht' : t ≤ 1 := by dsimp [t]; linarith
  have ze : z = l^2+(1-l)^2-(1-2*l)*u := by dsimp [z,t]; ring
  have zu : v ≤ z := by rw [ze]; linarith only [vp]
  have zv : -v ≤ z := by rw [ze]; linarith only [vm]
  have hsq : v^2 ≤ z^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr zu)
      (show 0 ≤ z+v by linarith only [zv])
    nlinarith only [hp]
  have hco : 0 ≤ 1+(2*l-1)^2 := by positivity
  have hp : 0 ≤ (1+(2*l-1)^2)*t*(1-t) :=
    mul_nonneg (mul_nonneg hco ht) (sub_nonneg.mpr ht')
  have id : l^2+(1-l)^2-(u^2+z^2) =
      (1+(2*l-1)^2)*t*(1-t) := by dsimp [z,t]; ring
  calc
    u^2+v^2 ≤ u^2+z^2 := by linarith only [hsq]
    _ ≤ l^2+(1-l)^2 := by linarith only [id,hp]

/-- If (x,y) is the normalized displacement from the tangent point
(l,l) to the disk center, the four squared distance comparisons give
the sharp diagonal disk bound, with no angular or smoothness assumptions. -/
theorem squared_radius_bound {l x y : ℝ} (hl : 0 < l) (hr : l < 1)
    (ha : 2*(x*(-l)+y*(-l)) ≤ 2*l^2)
    (hq : 2*(x*(1-l)+y*(1-l)) ≤ 2*(1-l)^2)
    (hb : 2*(x*(1-l)+y*(-l)) ≤ l^2+(1-l)^2)
    (hc : 2*(x*(-l)+y*(1-l)) ≤ l^2+(1-l)^2) :
    2*(x^2+y^2) ≤ l^2+(1-l)^2 := by
  let u := x+y
  let v := x-y
  have hlo : -l ≤ u := by
    by_contra! h
    have e := mul_pos hl (sub_pos.mpr h)
    dsimp [u] at e
    nlinarith only [ha,e]
  have hhi : u ≤ 1-l := by
    by_contra! h
    have e := mul_pos (sub_pos.mpr hr) (sub_pos.mpr h)
    dsimp [u] at e
    nlinarith only [hq,e]
  have hvp : (1-2*l)*u+v ≤ l^2+(1-l)^2 := by
    dsimp [u,v]
    nlinarith only [hb]
  have hvm : (1-2*l)*u-v ≤ l^2+(1-l)^2 := by
    dsimp [u,v]
    nlinarith only [hc]
  calc
    2*(x^2+y^2) = u^2+v^2 := by dsimp [u,v]; ring
    _ ≤ l^2+(1-l)^2 := polygon_bound hl hr hlo hhi hvp hvm

theorem uniform_squared_radius {l x y : ℝ} (hl : 0 < l) (hr : l < 1)
    (ha : 2*(x*(-l)+y*(-l)) ≤ 2*l^2)
    (hq : 2*(x*(1-l)+y*(1-l)) ≤ 2*(1-l)^2)
    (hb : 2*(x*(1-l)+y*(-l)) ≤ l^2+(1-l)^2)
    (hc : 2*(x*(-l)+y*(1-l)) ≤ l^2+(1-l)^2) :
    2*(x^2+y^2) < 1 := by
  have h := squared_radius_bound hl hr ha hq hb hc
  have hp := mul_pos hl (sub_pos.mpr hr)
  nlinarith only [h,hp]

end SquarePeg.DiagonalMarkerDisk
