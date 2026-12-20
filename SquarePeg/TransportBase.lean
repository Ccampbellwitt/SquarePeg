import SquarePeg.JumpMark

/-! Absolute vertex readings in the lifted strip. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ}

open SidePasting.Test

/-- Use the very same real interval for F on (d−1,x) and E on (x,d). -/
def base (j : Test) (p : Plane) := if j.sign = 1 then p.2 - 1 else p.1

def leg (j : Test) (p : Plane) := if j.sign = 1 then p.1 else p.2

def prediction (j : Test) (γ : ℝ → ℂ) := atPair γ j.Z

def companion (j : Test) (γ : ℝ → ℂ) := atPair γ j.W

def reading (j : Test) (a : Sectors γ) (p : Plane) :=
  base j p + gap a.k (atPair γ j.X p) (prediction j γ p)

def live (j : Test) (γ : ℝ → ℂ) : Set Plane :=
  {p ∈ band 1 | prediction j γ p ∈ range γ}

variable {p : Plane} (j : Test) (h : Calibrated a)

theorem base_cont : Continuous (base j) := by
  unfold base
  by_cases v : j.sign = 1
  · simp only [base,if_pos v]
    exact continuous_snd.sub continuous_const
  simp only [base,if_neg v]
  exact continuous_fst

theorem leg_cont : Continuous (leg j) := by
  unfold leg
  by_cases v : j.sign = 1
  · simp only [leg,if_pos v]
    exact continuous_fst
  simp only [leg,if_neg v]
  exact continuous_snd

theorem leg_mem (m : p ∈ band 1) : leg j p ∈ Ioo (base j p) (base j p+1) := by
  obtain ⟨x,y⟩ := m
  by_cases v : j.sign = 1 <;> simp [base,leg,v] <;> constructor <;> linarith

theorem leg_actual (p : Plane) : γ (leg j p) = atPair γ j.Y p := by
  cases j <;> norm_num [leg,atPair,sign,Y]

include h

theorem base_actual (p : Plane) : γ (base j p) = atPair γ j.X p := by
  have e : γ (p.2-1) = γ p.2 := h.periodic.sub_eq _
  cases j <;> norm_num [base,atPair,sign,X,e]

theorem apart (m : p ∈ band 1) :
    prediction j γ p ≠ γ (base j p) ∧ prediction j γ p ≠ γ (leg j p) := by
  rw [base_actual j h,leg_actual (γ := γ) j p]
  have e := j.shot (mem_range_self _) (mem_range_self _) (h.ne m.1 m.2)
  exact ⟨e.zx,e.zy⟩

theorem read (m : p ∈ live j γ) :
    reading j a p ∈ Ioo (base j p) (base j p+1) ∧
    prediction j γ p = γ (reading j a p) ∧ reading j a p ≠ leg j p := by
  have u := apart j h m.1
  have e : prediction j γ p = γ (reading j a p) := by
    rw [reading,← base_actual j h,h.seek m.2 u.1.symm]
  refine ⟨?_,e,fun v => u.2 (by rw [e,v])⟩
  have t := a.positive _ (mem_range_self _) _ m.2 u.1.symm
  rw [reading,← base_actual j h]
  exact ⟨lt_add_of_pos_right _ t.1,add_lt_add_left t.2 _⟩

end SquarePeg.Transport
