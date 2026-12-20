import SquarePeg.RunWhole

/-! Visits give the full open range and a lifted sweep inside the same union. -/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Run Test Exchange Filter Topology

variable {γ : ℝ → ℂ} {a : Sectors γ} {b x y L t : ℝ} {K : Set Plane}

namespace Visits
variable (v : Visits a x y L K)
include v

theorem spans : Ioo 0 1 ⊆ Test.G.span a '' K := by
  intro t m
  let δ := min t (1-t) / 2
  have hd : 0 < δ := half_pos (lt_min m.1 (sub_pos.mpr m.2))
  have e : δ < 1/2 := by unfold δ; linarith [m.2,min_le_left t (1-t)]
  obtain ⟨_,_,_,_,S,s,f⟩ := v δ hd e _ univ_mem _ univ_mem
  exact image_mono s (f.covers ⟨by unfold δ; linarith [m.1,min_le_left t (1-t)],
    by unfold δ; linarith [m.2,min_le_right t (1-t)]⟩)

theorem at_half : ∃ z ∈ K, Test.G.span a z = 1/2 ∧ L ≤ dist (γ z.1) (γ z.2) := by
  obtain ⟨_,_,_,_,_,s,f⟩ := v (1/4) (by norm_num) (by norm_num) _ univ_mem _ univ_mem
  obtain ⟨z,m,e,r⟩ := f.floor
  exact ⟨z,s m,e,r⟩

theorem mark (h : Calibrated a) (l : max x y < t) (r : t < min x y + 1) :
    ∃ z ∈ K, Test.G.mark a z = t ∧ pred γ z = γ t := by
  let δ := min (1/4) (min (t-max x y) (min x y+1-t)) / 2
  have pos := lt_min (show (0:ℝ) < 1/4 by norm_num)
    (lt_min (sub_pos.mpr l) (sub_pos.mpr r))
  have hd : 0 < δ := half_pos pos
  have e : δ < 1/2 := by unfold δ; linarith [min_le_left (1/4:ℝ) (min (t-max x y) (min x y+1-t))]
  let I := Icc (t-1+δ) (t-δ)
  have at' (z : ℝ) (hz : z ∈ Icc (min x y) (max x y)) : I ∈ 𝓝 z := by
    have l₀ : δ < min (t-max x y) (min x y+1-t) :=
      (half_lt_self pos).trans_le (min_le_right ..)
    exact Icc_mem_nhds (by linarith [(lt_min_iff.mp l₀).2,hz.1])
      (by linarith [(lt_min_iff.mp l₀).1,hz.2])
  have m := at' x ⟨min_le_left ..,le_max_left ..⟩
  have n := at' y ⟨min_le_right ..,le_max_right ..⟩
  obtain ⟨u,hu,w,hw,_,s,f⟩ := v δ hd e (I ×ˢ I) (prod_mem_nhds m m)
    (I ×ˢ I) (prod_mem_nhds n n)
  obtain ⟨z,hz,eq⟩ := f.sweep h hu hw (show t ∈ Icc (t-δ+δ) (t-1+δ+1-δ) from
    ⟨by linarith,by linarith⟩)
  exact ⟨z,s hz,eq,by rw [← eq]; exact (f.predicted h hz).symm⟩

end Visits
end SquarePeg.SidePasting.Diagonal
