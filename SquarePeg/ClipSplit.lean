import SquarePeg.ClipSeparation

/-!
# A strict contact with two separated farthest points

The separation applies to every such tie on the curve. In particular
it is independent of the compact comparison and the short strip.
-/
noncomputable section
namespace SquarePeg.Run
open Set SidePasting Real

def Split (γ : ℝ → ℂ) (x b u v : ℝ) : Prop :=
  u ∈ Ioo x b ∧ v ∈ Ioo b (x+1) ∧
    dist (γ u) (γ b) = eccentricity γ b ∧ dist (γ v) (γ b) = eccentricity γ b

def Protects (γ : ℝ → ℂ) (L : ℝ) : Prop :=
  ∀ x b u v : ℝ, Split γ x b u v →
    dist (γ x) (γ b) ≤ (√2)⁻¹ * eccentricity γ b →
    L ≤ dist (γ x) (γ b) ∧ L ≤ dist (γ u) (γ v)

variable {γ : ℝ → ℂ} {ρ : ℂ → ℝ} {F : Plane → ℂ} {g : Plane → ℝ}
    {j k : Plane → ℤ} {p q : Plane} {T K : Set Plane}

theorem Scan.protection (h : Scan γ ρ F g k) : ∃ L > 0, Protects γ L := by
  obtain ⟨d,n,f⟩ := h.lower
  have w := sub_pos.mpr Diagonal.scale.2
  obtain ⟨L,l,e⟩ := h.excursions (mul_pos w n)
  refine ⟨L,l,?_⟩
  rintro x b u v ⟨a,t,c,s⟩ small
  have A := mul_le_mul_of_nonneg_left (f b) w.le
  have R : (1-(√2)⁻¹)*d ≤ eccentricity γ b :=
    A.trans (mul_le_of_le_one_left (n.le.trans (f b)) (sub_le_self _ Diagonal.scale.1.le))
  have U (y : ℝ) (r : dist (γ y) (γ b) = eccentricity γ b) :
      (1-(√2)⁻¹)*d ≤ dist (γ y) (γ x) := by
    linarith [dist_triangle (γ y) (γ x) (γ b)]
  refine ⟨e x b u v a t (R.trans c.ge) (U v s),?_⟩
  apply e u v b (x+1) ⟨a.2,t.1⟩ ⟨t.2,by linarith [a.1]⟩
  · rw [dist_comm,s]
    exact R
  rw [h.per,dist_comm]
  exact U u c

theorem Carrier.split (h : Carrier γ ρ F g j k p q T K) :
    ∃ z ∈ K, StrictAt γ (g z) z.1 z.2 ∧
      dist (γ (g z)) (γ z.2) ≤ (√2)⁻¹ * eccentricity γ z.2 ∧
      ∃ u v, Split γ (g z) z.2 u v := by
  obtain ⟨d,p,l⟩ := h.scan.lower
  obtain ⟨z,m,e,w,s⟩ := h.prescribed (ecc_cont h.scan.curve) p l (fun _ => le_rfl)
  obtain ⟨x,y,t,a,_,_,r,q⟩ := h.data m
  have f := r.trans_le (q.trans e.le)
  have f' : dist (γ (g z + 1)) (γ z.2) < otherRadius γ (g z) z.2 := by
    rw [h.scan.per,w]
    exact f
  obtain ⟨u,m₁,c₁⟩ := radius_open h.scan.curve (f.trans_eq e.symm)
  obtain ⟨v,m₂,c₂⟩ := radius_open h.scan.curve f'
  rw [min_eq_left (x.trans y).le,max_eq_right (x.trans y).le] at m₁
  rw [min_eq_right t.le,max_eq_left t.le] at m₂
  refine ⟨z,m,s,?_,u,v,m₁,m₂,c₁.trans e,c₂.trans w⟩
  rw [← a,h.scan.scale]
  exact mul_le_mul_of_nonneg_left (q.trans e.le) Diagonal.scale.1.le

theorem Carrier.protected_split (h : Carrier γ ρ F g j k p q T K) {L : ℝ} (l : Protects γ L) :
    ∃ z ∈ K, StrictAt γ (g z) z.1 z.2 ∧ L ≤ dist (γ (g z)) (γ z.2) ∧
      ∃ u v, Split γ (g z) z.2 u v ∧ L ≤ dist (γ u) (γ v) := by
  obtain ⟨z,m,t,r,u,v,s⟩ := h.split
  obtain ⟨a,b⟩ := l _ _ _ _ s r
  exact ⟨z,m,t,a,u,v,s,b⟩

end SquarePeg.Run
