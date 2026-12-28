import SquarePeg.PairedDepthsSouthSum

/-!
# A grid count for a variable scalar equation with a sign restriction

The complex value has already been rotated clockwise by a quarter turn.
Its imaginary part and a scalar N form the two equations. Its negative
real part selects the south contacts. The count is invariant on all
sufficiently fine grids along a homotopy with the stated exclusions.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Real Grid Filter Finset AlignedIncidence
open scoped unitInterval

abbrev Face := I × I

def signedGrid (V : Face → ℂ) (N : Face → ℝ) (n : ℕ) : ℝ :=
  maskedFaceFlux (fun p => coords (V p.2).im (N p.2)) (fun p => (V p.2).re) n 0

def Interior (p : Face) : Prop := p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1

theorem grid_invariant {V : Cube → ℂ} {N : Cube → ℝ} (cv : Continuous V)
    (cn : Continuous N) (inside : ∀ p, N p = 0 → (V p).im = 0 → Interior p.2)
    (nz : ∀ p, N p = 0 → V p ≠ 0) :
    ∀ᶠ n : ℕ in atTop, signedGrid (fun p => V (0,p)) (fun p => N (0,p)) n =
      signedGrid (fun p => V (1,p)) (fun p => N (1,p)) n := by
  let G := fun p => coords (V p).im (N p)
  have cg : Continuous G := coords_cont (Complex.continuous_im.comp cv) cn
  have both (p) (h : G p = 0) : N p = 0 ∧ (V p).im = 0 :=
    ⟨by simpa [G] using congrArg Complex.im h,by simpa [G] using congrArg Complex.re h⟩
  have sep (p) (h : G p = 0) : (V p).re ≠ 0 := fun e =>
    nz p (both p h).1 (Complex.ext e (both p h).2)
  filter_upwards [masked_cube_flux cg (Complex.continuous_re.comp cv)
    (fun p h => inside p (both p h).1 (both p h).2) sep] with n hn
  exact hn.1

def rowHeight (u : I) : ℝ := u.val - 1/2

theorem odd_row {n k : ℕ} (hn : Odd n) (hk : k ≤ n) :
    rowHeight (node n k) ≠ 0 := by
  have pos : 0 < n := hn.pos
  unfold rowHeight
  rw [node_val pos hk]
  intro eq
  have e : (k:ℝ)*2 = n := by
    have j := (div_eq_iff (show (n:ℝ) ≠ 0 by positivity)).mp (sub_eq_zero.mp eq)
    linarith
  have d : k*2 = n := by exact_mod_cast e
  obtain ⟨m,hm⟩ := hn
  omega

theorem odd_row_step {n k : ℕ} (hn : Odd n) (hk : k < n) :
    rowHeight (node n k) ≤ rowHeight (node n (k+1)) := by
  unfold rowHeight
  rw [node_val hn.pos hk.le,node_val hn.pos hk]
  gcongr
  omega

theorem column_curl {n : ℕ} (hn : Odd n) (x u : ℝ) :
    ∑ k ∈ range n, faceChange
      (coords x (rowHeight (node n k))) (coords u (rowHeight (node n k)))
      (coords x (rowHeight (node n (k+1)))) (coords u (rowHeight (node n (k+1)))) =
        jump x - jump u := by
  let d := fun k => correction u (rowHeight (node n k)) - correction x (rowHeight (node n k))
  calc
    _ = ∑ k ∈ range n, (d (k+1) - d k) := by
      apply sum_congr rfl
      intro k hk
      have kl := mem_range.mp hk
      exact rectangle_curl (odd_row hn kl.le) (odd_row hn kl) (odd_row_step hn kl) _ _
    _ = _ := by
      rw [sum_range_sub]
      unfold d
      rw [node_last hn.pos,node_zero]
      norm_num [correction,rowHeight]

theorem flat_count {v : I → ℂ} {φ : I → ℝ}
    (cv : Continuous v) (nz : ∀ t, v t ≠ 0)
    (cφ : Continuous φ) (lift : ∀ t, Circle.exp (φ t) = bearing (v t)) :
    ∀ᶠ n : ℕ in atTop, Odd n →
      signedGrid (fun p => v p.1) (fun p => rowHeight p.2) n =
        southCount v φ 0 - southCount v φ 1 := by
  obtain ⟨d,dp,step⟩ := south_increment cv nz cφ lift
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds dp)]
    with n small
  intro hn
  let C := fun j => southCount v φ (node n j)
  unfold signedGrid maskedFaceFlux
  calc
    _ = ∑ j ∈ range n, (C j - C (j+1)) := by
      apply sum_congr rfl
      intro j hj
      have jl := mem_range.mp hj
      have dist : dist (node n j) (node n (j+1)) < d := by
        rw [dist_comm,node_step hn.pos jl]
        exact small
      dsimp only
      rw [← Finset.mul_sum]
      exact (congrArg (fun y => (if (v (node n j)).re < 0 then (1:ℝ) else 0)*y)
        (column_curl hn (v (node n j)).im (v (node n (j+1))).im)).trans (step _ _ dist)
    _ = _ := by
      rw [sum_range_sub']
      simp [C,node_last hn.pos]

theorem odd_compare {u v : ℝ} (agree : ∀ᶠ n : ℕ in atTop, Odd n → u = v) : u = v := by
  obtain ⟨m,h⟩ := eventually_atTop.1 agree
  exact h (2*m+1) (by omega) ⟨m,rfl⟩

end SquarePeg.ArcReturn.PairedDepths
end
