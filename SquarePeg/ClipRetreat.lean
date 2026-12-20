import SquarePeg.ClipBounds

/-!
# Strict retreat with complementary maxima fixed

Only the predicted triangle is genuine. The strict inequality
compares a nearby pair with at most one moved mark. Both maxima
use the original center before and after the move.
-/
noncomputable section
namespace SquarePeg.Run
open Set Filter Topology Real

def StrictAt (γ : ℝ → ℂ) (x a b : ℝ) : Prop :=
  ∀ N ∈ 𝓝 (x,a), ∃ u v, (u,v) ∈ N ∧ (u = x ∨ v = a) ∧
    u < v ∧ v < b ∧ b < u+1 ∧ firstRadius γ u b = firstRadius γ x b ∧
    otherRadius γ u b = otherRadius γ x b ∧
    √2 * dist (γ u) (γ b) < dist (γ v) (γ b)

namespace Carrier
variable {γ : ℝ → ℂ} {ρ : ℂ → ℝ} {F : Plane → ℂ} {g : Plane → ℝ}
    {j k : Plane → ℤ} {p q : Plane} {T K : Set Plane}
    (h : Carrier γ ρ F g j k p q T K)
include h

theorem strict {z : Plane} (m : z ∈ K)
    (r : dist (γ (g z)) (γ z.2) < otherRadius γ (g z) z.2)
    (a : ¬ Stationary γ g z) : StrictAt γ (g z) z.1 z.2 := by
  obtain ⟨l,v,w,_,_,eq,b,_⟩ := h.data m
  have e : dist (γ (g z + 1)) (γ z.2) < radius γ (g z + 1) z.2 z.2 := by
    rw [h.scan.per]
    exact r
  obtain ⟨t,mt,te⟩ := radius_open h.scan.curve e
  have same : ∀ᶠ x : Plane in 𝓝 (g z,z.1),
      otherRadius γ x.1 z.2 = otherRadius γ (g z) z.2 :=
    eventually_radius h.scan.curve (continuous_fst.add continuous_const)
      continuous_const (t := t) mt (e.trans_eq te.symm)
  have o : IsOpen {x : Plane | x.1 < x.2 ∧ x.2 < z.2 ∧ z.2 < x.1+1} :=
    (isOpen_lt continuous_fst continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        (isOpen_lt continuous_const (continuous_fst.add continuous_const)))
  intro N n
  obtain ⟨u,y,⟨⟨i,j⟩,s⟩,f,_,_,d,q⟩ := strict_retreat h.scan.curve
    (by positivity : 0 < √2)
    ⟨(min_le_left ..).trans_lt l,v.trans_le (le_max_right ..)⟩ b eq a
    (inter_mem (inter_mem n (o.mem_nhds ⟨l,v,w⟩)) same)
  exact ⟨u,y,i,f,j.1,j.2.1,j.2.2,d,s,q⟩

theorem ratio_gap {z : Plane} (m : z ∈ K) {s : ℝ} (lt : s < √2)
    (e : firstRadius γ (g z) z.2 = s * otherRadius γ (g z) z.2) :
    dist (γ (g z)) (γ z.2) < otherRadius γ (g z) z.2 := by
  obtain ⟨_,_,_,_,p,a,_,b⟩ := h.data m
  have n : 0 ≤ otherRadius γ (g z) z.2 :=
    dist_nonneg.trans (dist_le_radius h.scan.curve _ (t := z.2)
      ⟨min_le_right ..,le_max_right ..⟩)
  by_contra! bad
  have L := a.ge.trans (b.trans e.le)
  have tp := mul_pos (by positivity : 0 < √2) p
  have q : 0 < otherRadius γ (g z) z.2 := lt_of_le_of_ne n (by
    intro e
    rw [← e,mul_zero] at L
    exact not_le.mpr tp L)
  exact not_le.mpr (mul_lt_mul_of_pos_right lt q)
    ((mul_le_mul_of_nonneg_left bad (by positivity : 0 ≤ √2)).trans L)

end Carrier
end SquarePeg.Run
