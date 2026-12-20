import SquarePeg.TransportImages

/-! Small returns form a connected barrier if both transports fail to coincide at a cut. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {d : ℝ}

open Encounter Metric
open scoped ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s : ℝ}

def Mark (A : Reading) (b s : ℝ) (x : ℂ) :=
  ∃ y : ℝ, √2 * ‖A.γ y‖ = ‖x‖ ∧
    ((y ∈ Ioo b A.r ∧ x = P * A.γ y) ∨ (y ∈ Ioo A.c s ∧ x = conj P * A.γ y))

theorem UnitPair.mark (u : UnitPair A k b s d T) {x : ℂ}
    (hx : x ∈ wall A b s d) (l : ‖x‖ ≤ 1) : Mark A b s x := by
  rcases hx with ⟨v,rfl⟩|⟨v,rfl⟩
  · have m := small_point u.start_plus u.finish_plus A.unit l
    have e := plus_seg A.γ d b A.r u.origin v
    exact ⟨seg b A.r v,by rw [e,norm_mul,P_norm],.inl ⟨seg_strict u.br m,e⟩⟩
  have m := small_point u.start_minus u.finish_minus A.unit l
  have e := minus_seg A.γ d A.c s ((u.calibrated.periodic d).trans u.origin) v
  exact ⟨seg A.c s v,by rw [e,norm_mul,RCLike.norm_conj,P_norm],.inr ⟨seg_strict u.cs m,e⟩⟩

def Return (A : Reading) (b s : ℝ) (x : ℂ) :=
  0 < ‖x‖ ∧ ‖x‖ ≤ 1 ∧ (Mark A b s x ∨ Mark A b s (swap A.R x))

def Separates (A : Reading) (b s : ℝ) :=
  ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧ (∀ x ∈ K, Return A b s x) ∧
    Blocks K (closedBall 0 1) 0 Complex.I

theorem UnitPair.alternative (u : UnitPair A k b s d T)
    (miss : ¬ Exchange.HasCenteredSquare (range A.γ)) :
    Both A k b s d ∨ Separates A b s := by
  by_cases g : Both A k b s d
  · exact .inl g
  right
  obtain ⟨K,c,i,m,l⟩ := u.blocks miss g (convex_closedBall (0:ℂ) (1:ℝ))
    (isCompact_closedBall _ _) (by simp) (by simp)
  refine ⟨K,c,i,?_,l⟩
  intro x hx
  obtain ⟨a,e⟩ := m hx
  have r : ‖x‖ ≤ 1 := by simpa using a
  refine ⟨norm_pos_iff.mpr (fun b => u.avoids (b ▸ e)),r,?_⟩
  rcases e with p|p
  · exact .inl (u.mark p r)
  exact .inr (u.mark p (by rwa [swap_norm A.unit]))

end SquarePeg.Transport
