import SquarePeg.RunReverse

/-! Undo the reversal with the same center, endpoints, and running radius. -/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Test Filter Topology Real Run

variable {γ : ℝ → ℂ} {a : Sectors γ} {b d : ℝ} {z : Plane} {g : Plane → ℝ}

def Later (γ : ℝ → ℂ) (t d : ℝ) (z : Plane) : Prop :=
  radius γ z.1 t z.1 = d ∧
    ∀ N ∈ 𝓝 (t,z.2), ∃ u v, (u,v) ∈ N ∧ (u = t ∨ v = z.2) ∧
      z.1 < v ∧ v < u ∧ radius γ z.1 u z.1 = d ∧
      √2 * dist (γ u) (γ z.1) < dist (γ v) (γ z.1)

theorem back_radius (γ : ℝ → ℂ) (x y : ℝ) :
    radius γ (-y) (-x) (-y) = radius (backward γ) x y y := by
  unfold radius
  congr 1
  ext r
  constructor
  · rintro ⟨t,m,rfl⟩
    refine ⟨-t,?_,by simp [backward]⟩
    simp only [mem_Icc,min_le_iff,le_max_iff] at *
    rcases m with ⟨l|l,u|u⟩ <;> constructor <;> first | left; linarith | right; linarith
  rintro ⟨t,m,rfl⟩
  refine ⟨-t,?_,rfl⟩
  simp only [mem_Icc,min_le_iff,le_max_iff] at *
  rcases m with ⟨l|l,u|u⟩ <;> constructor <;> first | left; linarith | right; linarith

theorem back_retreat (s : Retreat (backward γ) g (√2)⁻¹ d z) :
    Later γ (-(g z)) d (rev z) := by
  refine ⟨(back_radius _ _ _).trans s.1,?_⟩
  intro N hN
  let f := fun z : Plane => (-z.1,-z.2)
  have cf : Continuous f := continuous_fst.neg.prodMk continuous_snd.neg
  obtain ⟨u,v,m,w,l,b,r,s⟩ := s.2 (f ⁻¹' N) ((cf.tendsto (g z,z.1)) hN)
  rw [inv_inv] at s
  exact ⟨-u,-v,m,w.imp (congrArg Neg.neg) (congrArg Neg.neg),neg_lt_neg b,neg_lt_neg l,
    (back_radius _ _ _).trans r,s⟩

def RightScales (a : Sectors γ) (b : ℝ) (K : Set Plane) :=
  ∃ e > 0, ∀ d : ℝ, 0 < d → d < e →
    ∃ z ∈ K, z ∈ band b ∧ complement a z ≠ 0 ∧
      0 < Test.G.span a z ∧ Test.G.span a z < 1/4 ∧
      ∃ t, z.2 < t ∧ pred γ z = γ t ∧ Later γ t d z

def LeftScales (a : Sectors γ) (b : ℝ) (K : Set Plane) :=
  ∃ g, Continuous g ∧ ∃ e > 0, ∀ d : ℝ, 0 < d → d < e →
    ∃ z ∈ K, z ∈ band b ∧ charge a z ≠ 0 ∧ 3/4 < Test.G.span a z ∧
      g z < z.1 ∧ pred γ z = γ (g z) ∧ Retreat γ g (√2)⁻¹ d z

namespace Short
variable (s : Short a b) (h : Calibrated a) {K : Set Plane} {p q : Plane} {x y : ℝ}
  (l : Outside (r a) (band b) p x) (u : Outside (r a) (band b) q y)
include s h l u

theorem right_scales (cap : Captures (r a) (complement a) p q (band b) K) :
    RightScales a b K := by
  obtain ⟨g,earlier⟩ := s.reverse_setup h
  have c := cap.mirror
  have left := l.mirror
  have right := u.mirror
  rw [rev_band] at c left right
  obtain ⟨e,he,all⟩ := earlier.captured (left.free _) (right.free _) c
  refine ⟨e,he,?_⟩
  intro d hd de
  obtain ⟨v,vk,vt,j,f,predicted,gain⟩ := all d hd de
  have m : rev v ∈ band b := by
    change v ∈ rev ⁻¹' band b
    rwa [rev_band]
  have z : r a (rev v) = 0 := (a.boundary _).mpr ⟨-g v,predicted.symm⟩
  obtain ⟨_,lo,hi⟩ := s.late h m z j
  exact ⟨rev v,vk,m,j,lo,hi,-g v,neg_lt_neg f,predicted,back_retreat gain⟩

theorem left_scales (cap : Captures (r a) (charge a) p q (band b) K) :
    LeftScales a b K := by
  obtain ⟨g,early⟩ := s.setup h
  obtain ⟨e,he,all⟩ := early.captured (l.free _) (u.free _) cap
  refine ⟨g,early.mark,e,he,?_⟩
  intro d hd de
  obtain ⟨v,vk,vt,j,f,predicted,gain⟩ := all d hd de
  have z : r a v = 0 := (a.boundary _).mpr ⟨g v,predicted.symm⟩
  exact ⟨v,vk,vt,j,(s.selected h vt z j).2,f,predicted,gain⟩

end Short
end SquarePeg.SidePasting.Diagonal
