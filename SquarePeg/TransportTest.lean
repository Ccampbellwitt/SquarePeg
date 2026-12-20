import SquarePeg.TransportUnit

/-! A symmetric connected test set forces two families over one old mark. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {d : ℝ}

open Encounter Exchange

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s : ℝ}

def Both (A : Reading) (k : Sectors A.γ) (b s d : ℝ) :=
  ∃ z ∈ ({A.r,A.c} : Set ℝ), joint k b A.r A.c s d z

def wall (A : Reading) (b s d : ℝ) :=
  range (plus A.γ d b A.r) ∪ range (minus A.γ d A.c s)

theorem UnitPair.test (u : UnitPair A k b s d T) (miss : ¬ HasCenteredSquare (range A.γ))
    {S : Set ℂ} (c : IsPreconnected S) (m : Complex.I ∈ S) (n : 0 ∈ S)
    (a : MapsTo (swap A.R) S S) (g : Disjoint S (wall A b s d)) : Both A k b s d := by
  have e := u.calibrated
  have cw : Continuous (plus A.γ d b A.r) := probe_cont _ e _ _
  have cv : Continuous (minus A.γ d A.c s) := probe_cont _ e _ _
  have x := u.interior
  have h := disjoint_union_right.mp g
  obtain ⟨z,mz,w,y⟩ := choose_cut x.1.le x.2.le u.origin cw cv u.start_plus u.finish_plus
    u.start_minus u.finish_minus c m n a h.1 h.2
  obtain ⟨i,j⟩ := u.parents.both e u.left u.right
  refine ⟨z,mz,together e miss i j ?_ (disjoint_left.mp h.1 w) (disjoint_left.mp h.2 w) y⟩
  have r := u.axes
  have br := u.br
  have cs := u.cs
  simp only [mem_insert_iff,mem_singleton_iff] at mz
  rcases mz with rfl|rfl <;> constructor <;> linarith [r.1,r.2.1,r.2.2]

def barrier (A : Reading) (b s d : ℝ) :=
  wall A b s d ∪ swap A.R ⁻¹' wall A b s d

theorem swap_cont (R : ℂ) : Continuous (swap R) :=
  continuous_const.mul Complex.continuous_conj

theorem UnitPair.join (u : UnitPair A k b s d T) (miss : ¬ HasCenteredSquare (range A.γ))
    {S : Set ℂ} (c : IsPreconnected S) (m : Complex.I ∈ S) (n : 0 ∈ S)
    (g : Disjoint S (barrier A b s d)) : Both A k b s d := by
  have o : swap A.R 0 = 0 := by simp [Mirror.swap]
  let U := S ∪ swap A.R '' S
  have cu : IsPreconnected U :=
    c.union 0 n ⟨0,n,o⟩ (c.image _ (swap_cont _).continuousOn)
  apply u.test miss cu (.inl m) (.inl n)
  · rintro _ (x | ⟨y,h,rfl⟩)
    · exact .inr ⟨_,x,rfl⟩
    rw [swap_twice A.unit]
    exact .inl h
  apply disjoint_left.mpr
  rintro _ (x | ⟨y,h,rfl⟩) v
  · exact disjoint_left.mp g x (.inl v)
  exact disjoint_left.mp g h (.inr v)

end SquarePeg.Transport
