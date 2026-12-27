import SquarePeg.ArcReturnVertical

/-! An exact horizontal translation with *both* endpoints strictly
farther out on the earlier slice. No global graph assumption. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {b : Bool} {r : ℝ}

theorem vertical_hit (c : Continuous γ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) {Q : ℂ} (q : 0 < ρ Q) (b j : Bool) :
    ∃ P ∈ range γ, run b P = run b Q ∧ height b j Q < height b j P := by
  have nz (w) : 0 < ‖Q-γ w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e =>
    q.ne' ((bd _).mpr ⟨w,e.symm⟩)))
  obtain ⟨w,eq⟩ := direction_hit c pos bd q (if b = j then down else axis)
  have a := Exchange.radial (Q-γ w)
  rw [eq] at a
  have u := congrArg Complex.re a
  have v := congrArg Complex.im a
  refine ⟨_,mem_range_self w,?_⟩
  cases b <;> cases j <;> simp [down_coe,axis_coe,run,height] at u v ⊢ <;>
    constructor <;> linarith [nz w]

def Widening (γ : Circle → ℂ) (b : Bool) (r : ℝ) :=
  ∃ (p : Circle × Circle) (L H : ℂ), Directed b p ∧ L ∈ range γ ∧ H ∈ range γ ∧
    run b (γ p.1) = run b (γ p.2) ∧ run b (γ p.1) < r ∧
    0 < height b true (γ p.2) - height b true (γ p.1) ∧
    0 < run b H ∧ run b H = run b L ∧
    run b H = run b (γ p.1) - (height b true (γ p.2) - height b true (γ p.1)) ∧
    height b true L < height b true (γ p.1) ∧ height b true (γ p.2) < height b true H

theorem VerticalPair.widen (h : VerticalPair γ ρ b r) (c : Continuous γ)
    (pos : Positive γ ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (s : SplitSlab γ) :
    Widening γ b r := by
  obtain ⟨p,d,i,eq,near⟩ := h
  have f := (shift_pair s (a := p.1) (v := p.2) d i).1
  have sep : 0 < height b true (γ p.2) - height b true (γ p.1) := by
    by_contra! a
    have v : height b true (γ p.2) = height b true (γ p.1) := by linarith [f.high,f.low]
    have e : γ p.1 = γ p.2 := by
      apply Complex.ext <;> cases b <;> simp [height,run] at eq v ⊢ <;> linarith
    have t := i.1
    rw [third,e,sub_self,mul_zero,add_zero,(bd _).mpr (mem_range_self _)] at t
    exact (lt_irrefl _) t
  obtain ⟨H,hH,xH,yH⟩ := vertical_hit c pos bd f.rin b true
  obtain ⟨L,hL,xL,yL⟩ := vertical_hit c pos bd f.tin b false
  have hn : 0 < run b H := xH.symm ▸ run_in (open_slab c pos bd s) f.rin b
  have lo : height b true L < height b true (third (γ p.1) (γ p.2)) := by
    simpa [height] using yL
  exact ⟨p,L,H,d,hL,hH,eq,near,sep,hn,by linarith [f.xr,f.xt],by linarith [f.xr],
    by linarith [f.yt],by linarith [f.yr]⟩

def GeometricEnd (γ : Circle → ℂ) (b : Bool) :=
  EndCondition γ b ∨ ClearScales γ b ∨ ∃ r : ℝ, 0 < r ∧ ¬Widening γ b r

theorem GeometricEnd.test (h : GeometricEnd γ b) (c : Continuous γ)
    (pos : Positive γ ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (s : SplitSlab γ) : LocalTest γ ρ b := by
  rcases h with a|u|⟨r,p,n⟩
  · exact .inl a
  · exact .inr (.inl u)
  exact .inr (.inr ⟨r,p,fun e => n (e.widen c pos bd s)⟩)

theorem square_of_geometric_ends (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2))) (s : SplitSlab γ)
    (left : GeometricEnd γ true) (right : GeometricEnd γ false) :
    Exchange.HasCenteredSquare (range γ) :=
  square_of_split_tests c inj cr pos bd wrap s (left.test c pos bd s) (right.test c pos bd s)
end SquarePeg.ArcReturn
