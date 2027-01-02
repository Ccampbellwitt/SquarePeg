import SquarePeg.ActionSquare

/-!
# A conditional scale estimate on the original trace

All constants use the product distance. The input at each mesh size is
a square on an approximating polygon, its action gap and two bounds
on chord-closed signed areas. The output compares the size with the
mesh and locates four nearby points on the compact trace.
-/
noncomputable section
namespace SquarePeg.PegScale
open Set Hollow Metric

variable {S : Set V} {d e r : ℝ} {M : ℝ → ℝ}

def near (S : Set V) (d : ℝ) (x : V) : Prop :=
  ∃ p ∈ S, dist x p ≤ 2*d

structure Frame (S : Set V) (d : ℝ) where
  x : V
  y : V
  z : V
  t : V
  square : Quad x y z t
  x_near : near S d x
  y_near : near S d y
  z_near : near S d z
  t_near : near S d t

def Frame.side (f : Frame S d) : ℝ := dist f.x f.y

theorem Frame.positive (f : Frame S d) : 0 < f.side :=
  dist_pos.mpr f.square.ne

theorem collapse (hc : IsCompact S) (h : ¬ HasSquare S) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ {d : ℝ}, d < c → ∀ f : Frame S d, f.side < r := by
  let U (p : V) := ball p (r/2)
  have hU : S ⊆ ⋃ p, U p := fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (by linarith)⟩
  obtain ⟨W,ho,hw,trap⟩ := localize hc hc (Subset.rfl) (fun _ => isOpen_ball) hU h
  obtain ⟨δ,hδ,inside⟩ := hc.exists_thickening_subset_open ho hw
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro d hd f
  have haveW : ∀ p, near S d p → p ∈ W := by
    rintro p ⟨q,hq,hh⟩
    exact inside (mem_thickening_iff.mpr ⟨q,hq,by linarith⟩)
  obtain ⟨p,hx,hy,_⟩ := trap _ (haveW _ f.x_near) _ (Or.inr (haveW _ f.y_near))
    _ (Or.inr (haveW _ f.z_near)) _ (Or.inr (haveW _ f.t_near)) f.square
  have hx' : dist f.x p < r/2 := hx
  have hy' : dist f.y p < r/2 := hy
  unfold Frame.side
  linarith [dist_triangle_right f.x f.y p]

structure Charged (S : Set V) (d e : ℝ) (M : ℝ → ℝ) extends Frame S d where
  a : ℝ
  b : ℝ
  gap : Gap x y z t a b e
  diameter : dist x y ≤ M (dist x y+d)
  first : |a| ≤ latticeBound (dist x y) d (M (dist x y+d))
  second : |b| ≤ latticeBound (dist x y) d (M (dist x y+d))

def Fades (M : ℝ → ℝ) : Prop :=
  ∀ v : ℝ, 0 < v → ∃ r : ℝ, 0 < r ∧ ∀ u : ℝ, 0 < u → u < r → M u ^ 2 < v

theorem Charged.floor (f : Charged S d e M) (hd : 0 < d)
    (hr : 22 * M (f.side+d)^2 ≤ e) :
    e*d ≤ 16*f.side*M (f.side+d)^2 :=
  f.gap.shrink f.square hd f.diameter f.first f.second hr

theorem mesh_ratio (hc : IsCompact S) (h : ¬HasSquare S) (he : 0 < e)
    (hm : Fades M) (n : ℝ) (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ {d : ℝ}, 0 < d → d < c → ∀ f : Charged S d e M,
      n*d < f.side ∧ e*d ≤ 16*f.side*M (f.side+d)^2 := by
  obtain ⟨r,hr,H⟩ := hm (min (e/22) (e/(16*n))) (by positivity)
  obtain ⟨δ,hδ,small⟩ := collapse hc h (half_pos hr)
  refine ⟨min δ (r/2),by positivity,?_⟩
  intro d hd hsmall f
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hsmall
  have hs := small h₁ f.toFrame
  have hp : 0 < f.side := f.positive
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp (H (f.side+d) (by linarith) (by linarith))
  have bound := f.floor hd (by linarith)
  refine ⟨?_,bound⟩
  have h₅ := mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity : 0 < 16*n)).mp h₄) hp
  apply lt_of_mul_lt_mul_left _ he.le
  linarith [mul_le_mul_of_nonneg_left bound hn.le]

end SquarePeg.PegScale
