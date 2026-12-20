import SquarePeg.TransportPotential

/-! Turn an argument discrepancy into an exact two-color count. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {W : I → ℂ} {d z : ℝ}

theorem charged (h : Calibrated a) (c : Continuous W)
    (p : ∀ x, W x ≠ γ d) (q : ∀ x, W x ≠ γ z)
    (b : 0 < a.ρ (W 0)) (f : 0 < a.ρ (W 1))
    (mz : z ∈ Ioo d (d+1))
    (n : score a W z ≠ score a W d) {y : I → ℝ}
    (m : ∀ x, a.ρ (W x) = 0 → y x ∈ Ioo d (d+1) ∧ W x = γ (y x)) :
    Charged (residual a W) (fun x => y x < z) (fun x => z < y x) := by
  obtain ⟨P,k,j⟩ := evaluate h c p q b.le f.le
  refine ⟨P,?_,?_⟩
  · intro e
    rw [e,Int.cast_zero] at k
    exact n (sub_eq_zero.mp k.symm)
  intro x
  have eq : -a.ρ (W x) = 0 := x.property
  obtain ⟨hy,t⟩ := m x (neg_eq_zero.mp eq)
  rcases difference h mz hy t (q x) with ⟨r,l⟩|⟨r,l⟩
  · left
    exact ⟨by exact_mod_cast (j x).trans r,l⟩
  right
  exact ⟨by exact_mod_cast (j x).trans r,l⟩

end SquarePeg.Transport
