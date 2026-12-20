import SquarePeg.ClipRadii

/-!
# End margins and strict submaximality at the predicted contact
-/
noncomputable section
namespace SquarePeg.Run
open Set Filter Topology SidePasting Real

variable {γ : ℝ → ℂ} {ρ : ℂ → ℝ} {F : Plane → ℂ} {g : Plane → ℝ}
    {j k : Plane → ℤ} {p q : Plane} {T K : Set Plane}

namespace Scan
variable (h : Scan γ ρ F g k)
include h

theorem lower : ∃ d > 0, ∀ b, d ≤ eccentricity γ b := by
  have ht : ((0,1/2) : Plane) ∈ band 1 := ⟨by norm_num,by norm_num⟩
  exact ⟨_,half_pos (dist_pos.mpr (h.apart _ ht)),fun b => ecc_half h.curve h.per b _ _⟩

theorem margins {ε : ℝ} (e : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 ∧
      (∀ x y : ℝ, x < y → y-x < δ → firstRadius γ x y < ε) ∧
      (∀ x y : ℝ, y < x+1 → x+1-y < δ → otherRadius γ x y < ε) := by
  obtain ⟨t,ht,b⟩ := h.small ε e
  refine ⟨min t 1,lt_min ht zero_lt_one,min_le_right ..,?_,?_⟩
  · intro x y l s
    obtain ⟨u,m,f⟩ := radius_max h.curve x y y
    rw [min_eq_left l.le,max_eq_right l.le] at m
    change radius γ x y y < ε
    rw [← f]
    rcases m.2.eq_or_lt with r|r
    · rwa [r,dist_self]
    exact b (u,y) ⟨sub_pos.mpr r,(sub_le_sub_left m.1 y).trans_lt (lt_min_iff.mp s).1⟩
  intro x y l s
  obtain ⟨u,m,f⟩ := radius_max h.curve (x+1) y y
  rw [min_eq_right l.le,max_eq_left l.le] at m
  change radius γ (x+1) y y < ε
  rw [← f,dist_comm]
  rcases m.1.eq_or_lt with r|r
  · rwa [r,dist_self]
  exact b (y,u) ⟨sub_pos.mpr r,(sub_le_sub_right m.2 y).trans_lt (lt_min_iff.mp s).1⟩

end Scan

namespace Carrier
variable (h : Carrier γ ρ F g j k p q T K)
include h

theorem data {z : Plane} (m : z ∈ K) :
    g z < z.1 ∧ z.1 < z.2 ∧ z.2 < g z + 1 ∧ F z = γ (g z) ∧
    0 < dist (γ (g z)) (γ z.2) ∧
    dist (γ z.1) (γ z.2) = √2 * dist (γ (g z)) (γ z.2) ∧
    dist (γ (g z)) (γ z.2) < dist (γ z.1) (γ z.2) ∧
    dist (γ z.1) (γ z.2) ≤ firstRadius γ (g z) z.2 := by
  obtain ⟨s,e,i⟩ := h.active _ m
  obtain ⟨l,u,f⟩ := h.scan.hit _ s e i
  have a := sub_pos.mp s.1
  have v := dist_pos.mpr (h.scan.apart _ s)
  refine ⟨l,a,u,f,?_,?_,?_,dist_le_radius h.scan.curve _ (t := z.1)
    ⟨(min_le_left ..).trans l.le,a.le.trans (le_max_right ..)⟩⟩
  · rw [← f,h.scan.scale]
    exact mul_pos Diagonal.scale.1 v
  · rw [← f,h.scan.scale,mul_inv_cancel_left₀ (by positivity : √2 ≠ 0)]
    rfl
  rw [← f,h.scan.scale]
  exact mul_lt_of_lt_one_left v Diagonal.scale.2

theorem horizontal {z : Plane} (m : z ∈ K)
    {u : Plane → ℝ} (cu : Continuous u) (a : u z = g z) :
    ∀ᶠ w in 𝓝 z, firstRadius γ (u w) w.2 = firstRadius γ (g z) w.2 := by
  obtain ⟨l,r,_,_,_,_,s,_⟩ := h.data m
  rw [← a] at l s ⊢
  exact eventually_radius h.scan.curve cu continuous_snd (t := z.1)
    ⟨(min_le_left ..).trans_lt l,r.trans_le (le_max_right ..)⟩ s

theorem other_horizontal {z : Plane}
    (r : dist (γ (g z)) (γ z.2) < otherRadius γ (g z) z.2)
    {u : Plane → ℝ} (cu : Continuous u) (a : u z = g z) :
    ∀ᶠ w in 𝓝 z, otherRadius γ (u w) w.2 = otherRadius γ (g z) w.2 := by
  have f : dist (γ (u z + 1)) (γ z.2) < radius γ (u z + 1) z.2 z.2 := by
    rw [a,h.scan.per]
    exact r
  obtain ⟨t,mt,e⟩ := radius_open h.scan.curve f
  rw [← a]
  exact eventually_radius h.scan.curve (cu.add continuous_const) continuous_snd
    (t := t) mt (f.trans_eq e.symm)

end Carrier
end SquarePeg.Run
