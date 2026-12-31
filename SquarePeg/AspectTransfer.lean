import Mathlib

/-! Scalar and affine identities for support-row aspect deformations
and the finite signed-area defect. Geometric compactness, winding and
ordinary degree are stated separately in the paper notes. -/
namespace SquarePeg.AspectTransfer
open Complex

theorem support_t_lt_one {x y z m t : ℝ}
    (hy : y < m) (hx : x < m) (hz : z < m)
    (h : x+z=2*y+2*t*(m-y)) : t < 1 := by
  by_contra! ht
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hy.le)]

theorem exposed_average {x z m : ℝ}
    (hx : x ≤ m) (hz : z ≤ m) (h : x+z=2*m) :
    x=m ∧ z=m := by constructor <;> linarith

theorem halfturn_rhombus {X Y Z M k : ℂ}
    (hx : X=Y+((1+k*I)/2)*(M-Y))
    (hz : Z=Y+((1-k*I)/2)*(M-Y)) :
    Z=M+((1+k*I)/2)*(Y-M) ∧
      X=M+((1-k*I)/2)*(Y-M) := by
  rw [hx,hz]
  constructor <;> ring

theorem halfturn_kite {X Y Z M t h : ℂ}
    (hx : X=Y+(t+h*I)*(M-Y))
    (hz : Z=Y+(t-h*I)*(M-Y)) :
    Z=M+((1-t)+h*I)*(Y-M) ∧
      X=M+((1-t)-h*I)*(Y-M) := by
  rw [hx,hz]
  constructor <;> ring

theorem shape_rows {A B t h : ℂ}
    (hs : A+B=2*t) (hd : A-B=2*h*I) :
    A=t+h*I ∧ B=t-h*I := by
  constructor
  · linear_combination (1/2:ℂ)*hs+(1/2:ℂ)*hd
  · linear_combination (1/2:ℂ)*hs-(1/2:ℂ)*hd

theorem reciprocal_labels {a b nx nz nx' nz' : ℤ}
    (hab : a+b=0) (hn : nx+nz=0)
    (hx : nx'=b-nz) (hz : nz'=a-nx) :
    nx'= -nz' ∧ (nz' = 0 ↔ nx=a) := by omega

theorem both_aspect_parity {low high middle : ℤ}
    (hm : middle%2=1) (hl : (low+middle)%2=0)
    (hh : (high+middle)%2=0) :
    low%2=1 ∧ high%2=1 := by omega

theorem nearer_collapse {a b d : ℝ} (h : a ≤ b)
    (hs : a ≤ d ∨ b ≤ d) : a ≤ d := by
  rcases hs with ha | hb <;> linarith

noncomputable def first (u r : ℝ × ℝ) : ℝ × ℝ :=
  ((u.1-u.2+r.1+r.2)/2, (u.1+u.2-r.1+r.2)/2)

noncomputable def second (u r : ℝ × ℝ) : ℝ × ℝ :=
  ((u.1+u.2+r.1-r.2)/2, (-u.1+u.2+r.1+r.2)/2)

noncomputable def det (u v : ℝ × ℝ) : ℝ := u.1*v.2-u.2*v.1

/-- The right-angle affine completion is unitary for each oriented
polygon edge. Summation gives exact signed polygon area balance. -/
theorem unitary_area_step (u r v s : ℝ × ℝ) :
    det (first u r) (first v s) + det (second u r) (second v s) =
      det u v + det r s := by
  rcases u with ⟨ux,uy⟩
  rcases r with ⟨rx,ry⟩
  rcases v with ⟨vx,vy⟩
  rcases s with ⟨sx,sy⟩
  simp only [first,second,det]
  ring

theorem area_deficit {a b c missing collar area f g : ℝ}
    (h : f+g=0) (hf : area-collar-a ≤ f)
    (hg : -(area-missing)-b-c ≤ g) :
    missing-collar ≤ a+b+c := by linarith

end SquarePeg.AspectTransfer
