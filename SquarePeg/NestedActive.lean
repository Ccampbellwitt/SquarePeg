import SquarePeg.NestedCover

/-! All readings where the relative counts on both sides are active, including a central one unless blocked. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Exchange Metric

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s : ℝ}

def Qualifies (A : Reading) (k : Sectors A.γ) (b s d z : ℝ) :=
  z ∈ Ioo d (d+1) ∧ A.γ z ∉ wall A b s d ∧
    Active k (plus A.γ d b A.r) (minus A.γ d A.c s) d z

theorem central (u : UnitPair A k b s d T)
    {S : Set ℂ} (c : IsPreconnected S) (m : Complex.I ∈ S) (n : 0 ∈ S)
    (g : Disjoint S (barrier A b s d)) :
    ∃ z ∈ ({A.r,A.c} : Set ℝ), Qualifies A k b s d z := by
  have o : swap A.R 0 = 0 := by simp [Mirror.swap]
  let U := S ∪ swap A.R '' S
  have cu : IsPreconnected U :=
    c.union 0 n ⟨0,n,o⟩ (c.image _ (swap_cont _).continuousOn)
  have a : MapsTo (swap A.R) U U := by
    rintro _ (x | ⟨y,h,rfl⟩)
    · exact .inr ⟨_,x,rfl⟩
    rw [swap_twice A.unit]
    exact .inl h
  have j : Disjoint U (wall A b s d) := by
    apply disjoint_left.mpr
    rintro _ (x | ⟨y,h,rfl⟩) v
    · exact disjoint_left.mp g x (.inl v)
    exact disjoint_left.mp g h (.inr v)
  have l : Continuous (plus A.γ d b A.r) := probe_cont _ u.calibrated _ _
  have r : Continuous (minus A.γ d A.c s) := probe_cont _ u.calibrated _ _
  have h := disjoint_union_right.mp j
  have x := u.interior
  obtain ⟨z,mz,w,y⟩ := choose_cut x.1.le x.2.le u.origin l r u.start_plus u.finish_plus
    u.start_minus u.finish_minus cu (.inl m) (.inl n) a h.1 h.2
  refine ⟨z,mz,?_,disjoint_left.mp j w,y⟩
  obtain ⟨db,rc,sd⟩ := u.axes
  simp only [mem_insert_iff,mem_singleton_iff] at mz
  rcases mz with rfl|rfl <;> constructor <;> linarith [u.br,u.cs]

theorem dichotomy (u : UnitPair A k b s d T) :
    (∃ z ∈ ({A.r,A.c} : Set ℝ), Qualifies A k b s d z) ∨ Separates A b s := by
  by_cases h : Complex.I ∈ connectedComponentIn (barrier A b s d)ᶜ 0
  · left
    exact central u isPreconnected_connectedComponentIn h (mem_connectedComponentIn u.avoids)
      (disjoint_left.mpr fun _ t v => connectedComponentIn_subset _ _ t v)
  obtain ⟨f,cf,p,q,en⟩ := signed u.closed u.avoids h
  obtain ⟨K,c,i,m,l⟩ := restrict_sign (convex_closedBall (0:ℂ) (1:ℝ))
    (isCompact_closedBall _ _) (by simp) (by simp) cf p q
  right
  refine ⟨K,c,i,?_,l⟩
  intro x hx
  obtain ⟨a,w⟩ := m x hx
  have v := en x w
  have r : ‖x‖ ≤ 1 := by simpa using a
  refine ⟨norm_pos_iff.mpr (fun b => u.avoids (b ▸ v)),r,?_⟩
  rcases v with t|t
  · exact .inl (u.mark t r)
  exact .inr (u.mark t (by rwa [swap_norm A.unit]))

end SquarePeg.Nested
