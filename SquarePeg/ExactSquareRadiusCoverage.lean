import SquarePeg.FluxRecurrenceAudit

namespace SquarePeg

/-! Algebraic certificates only. No Jordan separation, angle lifting,
Miranda theorem, or general winding extraction is formalized here. -/

theorem radiusCoverage_square_diagonals (x y r : ℝ) :
    (x+y+r)/2+(x-y-r)/2=x ∧
    (y-r-x)/2+(y-r+x)/2=y-r ∧
    (x+y+r)/2-(x-y-r)/2=y+r ∧
    (y-r-x)/2-(y-r+x)/2= -x := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem radiusCoverage_norm_A (x y r : ℝ) :
    ((x+y+r)/2)^2+((y-r-x)/2)^2 =
      (x^2+y^2+r^2+2*x*r)/2 := by ring

theorem radiusCoverage_norm_C (x y r : ℝ) :
    ((x-y-r)/2)^2+((y-r+x)/2)^2 =
      (x^2+y^2+r^2-2*x*r)/2 := by ring

theorem radiusCoverage_prescribed (x y r m n : ℝ)
    (h1 : x^2+y^2+r^2=m+n) (h2 : 2*x*r=m-n) :
    ((x+y+r)/2)^2+((y-r-x)/2)^2=m ∧
    ((x-y-r)/2)^2+((y-r+x)/2)^2=n ∧
    x^2+y^2=m+n-r^2 := by
  rw [radiusCoverage_norm_A, radiusCoverage_norm_C, h1, h2]
  constructor
  · ring
  constructor
  · ring
  · linarith only [h1]

theorem radiusCoverage_transfer_faces (a b c e f g E m n : ℝ)
    (hm : a-e ≤ m ∧ m ≤ a+e)
    (hn : c-g ≤ n ∧ n ≤ c+g)
    (h : e+f+g < E) :
    b+f < m+n-(a+c-b-E) ∧
    m+n-(a+c-b+E) < b-f := by
  constructor <;> linarith [hm.1,hm.2,hn.1,hn.2]

theorem radiusCoverage_width_choice (e f g : ℝ)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) :
    (101/100:ℝ)*e+f+(101/100:ℝ)*g < (103/100:ℝ)*(e+f+g) := by
  linarith

theorem radiusCoverage_box_bounds (a b c e E m n r : ℝ)
    (ha : 97/100 ≤ a ∧ a ≤ 103/100)
    (hb : 97/100 ≤ b ∧ b ≤ 103/100)
    (hc : 97/100 ≤ c ∧ c ≤ 103/100)
    (he : 0 ≤ e ∧ e ≤ 1/500)
    (hE : 0 ≤ E ∧ E ≤ 1/100)
    (hm : a-e ≤ m ∧ m ≤ a+e)
    (hn : c-e ≤ n ∧ n ≤ c+e)
    (hr : a+c-b-E ≤ r ∧ r ≤ a+c-b+E) :
    (4/5 ≤ m ∧ m ≤ 6/5) ∧
    (4/5 ≤ n ∧ n ≤ 6/5) ∧
    (4/5 ≤ r ∧ r ≤ 6/5) ∧
    (4/5 ≤ m+n-r ∧ m+n-r ≤ 6/5) := by
  rcases ha with ⟨ha1,ha2⟩
  rcases hb with ⟨hb1,hb2⟩
  rcases hc with ⟨hc1,hc2⟩
  rcases he with ⟨he1,he2⟩
  rcases hE with ⟨hE1,hE2⟩
  rcases hm with ⟨hm1,hm2⟩
  rcases hn with ⟨hn1,hn2⟩
  rcases hr with ⟨hr1,hr2⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem radiusCoverage_sqrt_margin (x r b : ℝ)
    (hx : x^2 ≤ 1/16) (hb : 4/5 ≤ b) :
    0 < b-x^2 := by linarith

theorem radiusCoverage_grid_center (s d : ℝ) (i j k : ℤ) :
    (s+(i:ℝ)*d)+(s+(j:ℝ)*d)-(s+(k:ℝ)*d) =
    s+((i+j-k:ℤ):ℝ)*d := by push_cast; ring

theorem radiusCoverage_grid_indices (N t : ℤ) (hN : 0 ≤ N)
    (ht : -N ≤ t ∧ t ≤ 2*N) :
    ∃ i j k : ℤ, 0 ≤ i ∧ i ≤ N ∧ 0 ≤ j ∧ j ≤ N ∧
      0 ≤ k ∧ k ≤ N ∧ t=i+j-k := by
  by_cases h : t < 0
  · exact ⟨0,0,-t,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · by_cases h' : t ≤ N
    · exact ⟨t,0,0,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨N,t-N,0,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem radiusCoverage_barrier_width (lo hi E d c : ℝ)
    (h : 2*E+d < hi-lo) (hc : lo+E ≤ c ∧ c ≤ lo+E+d) :
    lo ≤ c-E ∧ c+E < hi := by
  constructor <;> linarith [hc.1,hc.2]

theorem radiusCoverage_linear_winding (T C : ℝ) (n : ℕ) :
    T-(n:ℝ)*C-C=T-((n+1:ℕ):ℝ)*C := by push_cast; ring

theorem radiusCoverage_spiral_fraction (E e t s : ℝ)
    (hE : 0 < E) (h : 2*E*(t-s) ≤ 2*e) :
    t-s ≤ e/E := by
  apply (le_div_iff₀ hE).2
  nlinarith only [h]

end SquarePeg
