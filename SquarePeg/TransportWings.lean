import SquarePeg.TransportExterior
import SquarePeg.TransportUnit

/-! The two open quarter-turn tests and their reversed parametrization. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {W : I → ℂ} {d z : ℝ}

open Exchange

def Clear (γ : ℝ → ℂ) (w : ℂ) (p q : ℝ) :=
  ∀ t ∈ Ioo p q, w * γ t ∉ range γ

def NoExtra (A : Reading) (b s : ℝ) :=
  Clear A.γ Complex.I b A.r ∧ Clear A.γ (-Complex.I) A.c s

theorem constant_wing {w : ℂ} {p q : ℝ} (h : Calibrated a)
    (pq : p < q) (u : Clear γ w p q) :
    (∀ t ∈ Ioo p q, a.ρ (w * γ t) < 0) ∨ (∀ t ∈ Ioo p q, 0 < a.ρ (w * γ t)) :=
  fixed_sign (isConnected_Ioo pq) (a.cr.comp (continuous_const.mul h.cont)).continuousOn
    (fun t m v => u t m ((a.boundary _).mp v))

theorem wing_end {w : ℂ} {p q t : ℝ}
    (l : w * γ p ∈ range γ) (r : w * γ q ∈ range γ)
    (m : t ∈ Icc p q) : a.ρ (w * γ t) = 0 ∨ t ∈ Ioo p q := by
  rcases m.1.eq_or_lt with e|u
  · exact .inl ((a.boundary _).mpr (e ▸ l))
  rcases m.2.eq_or_lt with e|v
  · exact .inl ((a.boundary _).mpr (e.symm ▸ r))
  exact .inr ⟨u,v⟩

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s : ℝ}

theorem UnitPair.reverse (u : UnitPair A k b s d T) (f : Clear A.γ Complex.I b A.r) :
    Reverse A.γ (seg b A.r) (seg A.c s ∘ σ) d := by
  have e : Complex.I * A.γ b = A.γ A.c := by rw [u.one,A.data.atC,mul_one]
  have v : Complex.I * A.γ A.r = A.γ s := by rw [A.data.atR,u.last_mark]
  obtain ⟨db,rc,sd⟩ := u.axes
  have br := u.br
  have cs := u.cs
  refine ⟨cseg _ _,(cseg _ _).comp unitInterval.continuous_symm,?_,?_,?_,?_,u.origin,?_,?_,?_⟩
  · intro t
    obtain ⟨l,r⟩ := seg_mem br t
    constructor <;> linarith
  · intro t
    obtain ⟨l,r⟩ := seg_mem cs (σ t)
    simp only [Function.comp_apply]
    constructor <;> linarith
  · simpa [begin_seg,end_seg] using br
  · simpa [begin_seg,end_seg] using cs
  · simpa [begin_seg] using e
  · simpa [end_seg] using v
  intro t
  rcases (show (0:I) ≤ t from bot_le).eq_or_lt with p|p
  · rw [← p]
    simpa [begin_seg,end_seg,e] using A.inj _ _ cs (by linarith)
  rcases (show t ≤ (1:I) from le_top).eq_or_lt with y|y
  · rw [y]
    simpa [begin_seg,end_seg,v] using (A.inj _ _ cs (by linarith)).symm
  exact fun a => f _ (seg_strict br ⟨p,y⟩) ⟨_,a.symm⟩

end SquarePeg.Transport
