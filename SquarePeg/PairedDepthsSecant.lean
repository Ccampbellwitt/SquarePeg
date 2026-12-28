import SquarePeg.PairedDepthsLift

/-!
# Reflected secants at one fixed mean

A pair of mixed roots with opposite residuals is an explicit input.
Only secants with a balanced endpoint and a mixed endpoint are needed.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Mixed
open Set AlignedIncidence Exchange

def F (f g : ℝ → ℝ) (z u : ℝ) := (f (z+u)+g (z-u))/2
def G (f g : ℝ → ℝ) (z v : ℝ) := (f (z-v)+g (z+v))/2
def back (f g : ℝ → ℝ) (z u : ℝ) := G f g z (F f g z u)
def balance (f g : ℝ → ℝ) (z u : ℝ) :=
  f (z+u)+g (z+F f g z u) - (f (z-F f g z u)+g (z-u))
def slope (f : ℝ → ℝ) (a b : ℝ) := (f b-f a)/(b-a)
def product (f g : ℝ → ℝ) (z a b : ℝ) :=
  let v := F f g z a
  let w := F f g z b
  (slope f (z+a) (z+b) - slope g (z-a) (z-b)) *
  (slope g (z+v) (z+w) - slope f (z-v) (z-w))

variable {f g : ℝ → ℝ} {a b z L u : ℝ}

theorem secant_identity (ab : a < b) (ne : F f g z a ≠ F f g z b) :
    product f g z a b = 4 * (back f g z b - back f g z a) / (b-a) := by
  have e : slope f (z+a) (z+b) - slope g (z-a) (z-b) =
      2 * (F f g z b - F f g z a) / (b-a) := by
    unfold slope F
    rw [show z+b-(z+a) = b-a by ring,show z-b-(z-a) = -(b-a) by ring,div_neg_eq_neg_div]
    ring
  have d (v w : ℝ) : slope g (z+v) (z+w) - slope f (z-v) (z-w) =
      2 * (G f g z w - G f g z v) / (w-v) := by
    unfold slope G
    rw [show z+w-(z+v) = w-v by ring,show z-w-(z-v) = -(w-v) by ring,div_neg_eq_neg_div]
    ring
  simp only [product,back,e,d]
  have hn := sub_ne_zero.mpr ne.symm
  have hp := (sub_pos.mpr ab).ne'
  field_simp
  ring

theorem steep (ab : a < b) (h : b-a < back f g z b - back f g z a) :
    F f g z a ≠ F f g z b ∧ 4 < product f g z a b := by
  have ne : F f g z a ≠ F f g z b := by
    intro eq
    unfold back at h
    rw [eq] at h
    linarith
  refine ⟨ne,?_⟩
  rw [secant_identity ab ne,lt_div_iff₀ (sub_pos.mpr ab)]
  linarith

theorem square_of_balance {Γ : Set ℂ} {o d : ℂ} (nd : d ≠ 0)
    (upper : ∀ y ∈ Ioc 0 L, o+d*coords y (g y) ∈ Γ)
    (lower : ∀ y ∈ Ioc 0 L, o+d*coords y (-f y) ∈ Γ)
    (hf : InCone f) (hg : InCone g) (sz : 2*z ≤ L) (hu : u ∈ Ioo 0 z)
    (fix : back f g z u = u) (bal : balance f g z u = 0) :
    HasCenteredSquare Γ := by
  let v := F f g z u
  have e : 2*v = f (z+u)+g (z-u) := by unfold v F; ring
  have k : f (z-v)+g (z+v) = 2*u := by
    change (f (z-v)+g (z+v))/2 = u at fix
    linarith only [fix]
  have vp : 0 < v := by
    linarith only [e,(hf.2 (z+u) (by linarith [hu.1,hu.2])).1,nonnegative_height hg (z-u)]
  have vz : v < z := by
    linarith only [e,(hf.2 (z+u) (by linarith [hu.1,hu.2])).2,
      (hg.2 (z-u) (sub_pos.mpr hu.2)).2]
  change f (z+u)+g (z+v) - (f (z-v)+g (z-u)) = 0 at bal
  have l : z+u-(u+v) = z-v := by ring
  have r : z+v-(u+v) = z-u := by ring
  apply graph_square (s := z+u) (t := z+v) (h := u+v) nd upper lower
    (by linarith [hu.2]) (by linarith) (add_pos hu.1 vp)
    (lt_min (by linarith) (by linarith [hu.2]))
  · linarith only [e,k,bal]
  · rw [l,r]
    linarith only [e,k,bal]
  unfold leftChange
  rw [l]
  linarith only [e,k,bal]

/-- With opposite signs at mixed roots, each intermediate balance
either solves the problem or makes a steep secant to one of the two
original roots. There is no need to match separately selected means. -/
theorem square_or_steep {Γ : Set ℂ} {o d : ℂ} (nd : d ≠ 0)
    (upper : ∀ y ∈ Ioc 0 L, o+d*coords y (g y) ∈ Γ)
    (lower : ∀ y ∈ Ioc 0 L, o+d*coords y (-f y) ∈ Γ)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (sz : 2*z ≤ L) (ha : 0 < a) (hb : b < z) (ab : a < b)
    (fa : back f g z a = a) (fb : back f g z b = b)
    (opposite : balance f g z a * balance f g z b < 0) :
    HasCenteredSquare Γ ∨
      ((∃ u ∈ Ioo a b, balance f g z u = 0) ∧
        ∀ u ∈ Ioo a b, balance f g z u = 0 →
        (F f g z a ≠ F f g z u ∧ 4 < product f g z a u) ∨
        (F f g z u ≠ F f g z b ∧ 4 < product f g z u b)) := by
  have cb : Continuous (balance f g z) := by unfold balance F; fun_prop
  have hit : ∃ u ∈ Ioo a b, balance f g z u = 0 := by
    have v : 0 ∈ balance f g z '' Icc a b := by
      rcases mul_neg_iff.mp opposite with h|h
      · exact intermediate_value_Icc' ab.le cb.continuousOn ⟨h.2.le,h.1.le⟩
      exact intermediate_value_Icc ab.le cb.continuousOn ⟨h.1.le,h.2.le⟩
    obtain ⟨u,hu,k⟩ := v
    exact ⟨u,⟨hu.1.lt_of_ne (by rintro rfl; simp [k] at opposite),
      hu.2.lt_of_ne (by rintro rfl; simp [k] at opposite)⟩,k⟩
  by_cases hs : HasCenteredSquare Γ
  · exact Or.inl hs
  refine Or.inr ⟨hit,?_⟩
  intro u hu bal
  rcases lt_trichotomy (back f g z u) u with lt|eq|gt
  · exact Or.inr (steep hu.2 (by rw [fb]; linarith))
  · exact (hs (square_of_balance nd upper lower hf hg sz
      ⟨ha.trans hu.1,hu.2.trans hb⟩ eq bal)).elim
  exact Or.inl (steep hu.1 (by rw [fa]; linarith))

end SquarePeg.ArcReturn.PairedDepths.Mixed
end
