import SquarePeg.ArcReturnRetreat

/-! Direct geometric sufficient conditions, without references to candidates. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {b j : Bool} {r : ℝ}

def NondecreasingArm (γ : Circle → ℂ) (b j : Bool) (r : ℝ) :=
  ∀ w l, side b j w < 0 → side b j l < 0 →
    sizeAt b (γ w) < r → sizeAt b (γ l) < r →
    run b (γ w) < run b (γ l) → |(γ w).im| ≤ |(γ l).im|

def SlopeBand (γ : Circle → ℂ) (b j : Bool) (r p q : ℝ) :=
  ∀ w, side b j w < 0 → sizeAt b (γ w) < r →
    p * run b (γ w) ≤ |(γ w).im| ∧ |(γ w).im| ≤ q * run b (γ w)

theorem monotone_end (rp : 0 < r) (h : NondecreasingArm γ b j r) : EndCondition γ b := by
  right
  refine ⟨j,r,rp,?_⟩
  rintro ⟨l,w,a,c,u,v,los,gain⟩
  exact (not_le.mpr gain) (h w l c a v u (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) los))

theorem slope_end (s : SplitSlab γ) (rp : 0 < r)
    {p q : ℝ} (qp : 0 ≤ q) (g : q * (1-p) ≤ p)
    (h : SlopeBand γ b j r p q) : EndCondition γ b := by
  right
  refine ⟨j,r,rp,?_⟩
  rintro ⟨l,w,a,c,u,v,los,gain⟩
  have e : run b (γ w) ≤ (1-p) * run b (γ l) := by
    linarith [(h l a u).1]
  have eq : |(γ w).im| ≤ |(γ l).im| := calc
    _ ≤ q * run b (γ w) := (h w c v).2
    _ ≤ q * ((1-p) * run b (γ l)) := mul_le_mul_of_nonneg_left e qp
    _ = q * (1-p) * run b (γ l) := (mul_assoc _ _ _).symm
    _ ≤ p * run b (γ l) := mul_le_mul_of_nonneg_right g (run_nonneg s _ _)
    _ ≤ _ := (h l a u).1
  exact (not_le.mpr gain) eq

def SimpleEnd (γ : Circle → ℂ) (b : Bool) :=
  WideAt γ b ∨ ∃ (j : Bool) (r : ℝ), 0 < r ∧
    (NondecreasingArm γ b j r ∨ ∃ p q : ℝ, 0 ≤ q ∧ q * (1-p) ≤ p ∧ SlopeBand γ b j r p q)

theorem simple_end (s : SplitSlab γ) (h : SimpleEnd γ b) : EndCondition γ b := by
  rcases h with w|⟨j,r,rp,a|⟨p,q,qp,hq,t⟩⟩
  · exact .inl w
  · exact monotone_end rp a
  exact slope_end s rp qp hq t

theorem square_of_split_slab (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2))) (s : SplitSlab γ)
    (left : SimpleEnd γ true) (right : SimpleEnd γ false) :
    Exchange.HasCenteredSquare (range γ) :=
  square_of_split_ends c inj cr pos bd wrap s (simple_end s left) (simple_end s right)
end SquarePeg.ArcReturn
