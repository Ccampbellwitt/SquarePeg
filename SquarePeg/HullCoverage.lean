import SquarePeg.HullArc
import SquarePeg.HullWindow

/-!
# Actual opposite-arc coverage from one collapsing sequence

Use lifted parameters b < c < d < b + 1 for the vertices B,C,D.
The two windows test open PC on the arc D to B and open PB on the
arc C to D. At a collapse with long D to B gap, only the first
window needs a remote limit.
-/
noncomputable section
namespace SquarePeg.Hull
open Set Filter Topology

variable {T : Type*} [TopologicalSpace T] {γ : ℝ → ℂ}
  {b c d : T → ℝ} {p : T → ℂ} {f : ℕ → T} {A : ℝ}

structure Sweep (γ : ℝ → ℂ) (b c d : T → ℝ) (p : T → ℂ) where
  bc : ∀ t, b t < c t
  turns : ∀ t, Turns γ (b t) (c t) (p t)
  F : Window γ (fun t => d t - 1) b p (γ ∘ c)
  G : Window γ c d p (γ ∘ b)
  low : ∀ t, |F.angle t (d t - 1)| < 1/2
  high : ∀ t, |G.angle t (d t)| < 1/2

namespace Sweep
variable (s : Sweep γ b c d p)

structure Collapse (f : ℕ → T) (A : ℝ) : Prop where
  atB : Tendsto (b ∘ f) atTop (𝓝 A)
  atC : Tendsto (c ∘ f) atTop (𝓝 A)
  atD : Tendsto (d ∘ f) atTop (𝓝 A)
  remote : ∀ z ∈ Ioo (A-1) A, Tendsto (fun j => s.F.angle (f j) z) atTop (𝓝 0)

theorem before_small (e : s.Collapse f A) {z : ℝ} (za : z < A) (ne : z ≠ A-1) :
    ∃ t, |s.F.read z t| < 1/2 := by
  rcases lt_or_gt_of_ne ne with hz|hz
  · obtain ⟨j,hj⟩ := ((e.atD.sub_const 1).eventually (lt_mem_nhds hz)).exists
    change z < d (f j) - 1 at hj
    exact ⟨f j,by rw [s.F.read_left hj.le]; exact s.low _⟩
  have ee := (e.remote z ⟨hz,za⟩).abs
  rw [abs_zero] at ee
  obtain ⟨j,hj,hb,hd⟩ := ((ee.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
    ((e.atB.eventually (lt_mem_nhds za)).and
      ((e.atD.sub_const 1).eventually (gt_mem_nhds hz)))).exists
  refine ⟨f j,?_⟩
  rw [s.F.read_mid (show z ∈ Icc (d (f j)-1) (b (f j)) from
    ⟨le_of_lt hd,le_of_lt hb⟩)]
  exact hj

theorem after_small (e : s.Collapse f A) {z : ℝ} (az : A < z) :
    ∃ t, |s.G.read z t| < 1/2 := by
  obtain ⟨j,hj⟩ := (e.atD.eventually (gt_mem_nhds az)).exists
  change d (f j) < z at hj
  exact ⟨f j,by rw [s.G.read_right hj.le]; exact s.high _⟩

variable [PreconnectedSpace T]

theorem before (e : s.Collapse f A) (cg : Continuous γ)
    (x : ∀ t, 1/2 < |s.F.angle t (b t)|)
    {z : ℝ} (za : z < A) (ne : z ≠ A-1) {u : T} (lt : b u < z) :
    ∃ t, z < b t ∧ Behind γ (Icc (b t) (c t)) (γ z) := by
  obtain ⟨v,hv⟩ := s.before_small e za ne
  have hu : 1/2 < |s.F.read z u| := by rw [s.F.read_right lt.le]; exact x _
  obtain ⟨t,ht,r,hr,eq⟩ := s.F.crossing hv hu
  refine ⟨t,ht.2,?_⟩
  rw [eq]
  exact ((s.turns t).behind cg (s.bc t).le).segment (right_mem_Icc.mpr (s.bc t).le) hr

theorem after (e : s.Collapse f A) (cg : Continuous γ)
    (y : ∀ t, 1/2 < |s.G.angle t (c t)|)
    {z : ℝ} (az : A < z) {u : T} (lt : z < c u) :
    ∃ t, c t < z ∧ Behind γ (Icc (b t) (c t)) (γ z) := by
  obtain ⟨v,hv⟩ := s.after_small e az
  have hu : 1/2 < |s.G.read z u| := by rw [s.G.read_left lt.le]; exact y _
  obtain ⟨t,ht,r,hr,eq⟩ := s.G.crossing hv hu
  refine ⟨t,ht.1,?_⟩
  rw [eq]
  exact ((s.turns t).behind cg (s.bc t).le).segment (left_mem_Icc.mpr (s.bc t).le) hr

end Sweep
end SquarePeg.Hull
