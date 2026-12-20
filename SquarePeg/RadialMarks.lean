import SquarePeg.AxialSelection
import SquarePeg.RadialTest

/-!
# The second reading on the same family of lifted curves

The central parameter X lies between b and c. Only the real lower
or upper endpoint of the outside arcs is needed on the respective
sequence. Distances on the ray use a common unit, the length PD.
-/
noncomputable section
namespace SquarePeg.RadialWord
open Axial Hull Set Filter Topology Zone

variable {T : Type*} [TopologicalSpace T] {γ : ℝ → ℂ}

structure Cut (γ : ℝ → ℂ) (T : Type*) [TopologicalSpace T] where
  g : Axial.Chart γ T
  x : T → ℝ
  k : ℤ
  j : ℤ
  mid : At g ((k,true),true) x
  d : T → ℝ
  remote : ∀ t, g.D t = γ (d t)
  up : ∀ t, 1/2 < |g.θ t (x t) - g.θ t (g.start t)|
  down : ∀ t, 1/2 < |g.θ t (g.stop t) - g.θ t (x t)|
  leftD : Tendsto (fun n => d (g.seq n) - 1) atTop (𝓝 g.tip)
  seq : ℕ → T
  rightD : Tendsto (d ∘ seq) atTop (𝓝 g.tip)
  rightB : Tendsto (g.start ∘ seq) atTop (𝓝 g.tip)
  rightC : Tendsto (g.stop ∘ seq) atTop (𝓝 g.tip)

structure Mark (T : Type*) where
  zone : Zone
  pos : T → ℝ
  r : T → ℝ

def Earlier (z : Zone) := z = a ∨ z = A
def Later (z : Zone) := z = t ∨ z = Zone.T
def Small (z : Zone) := z = a ∨ z = t

structure On (s : Cut γ T) (m : Mark T) : Prop where
  cont : Continuous m.pos
  level : m.zone = A ∨ m.zone = Zone.T → ∀ o,
    s.g.θ o (m.pos o) = s.g.α o + (s.j : ℝ)
  rad : ∀ o, m.r o ∈ Ioo (0:ℝ) 1
  atRay : ∀ o, γ (m.pos o) = s.g.P o + (m.r o : ℂ) * (s.g.D o - s.g.P o)
  low : Small m.zone → ∀ o, m.r o < 1/2
  high : m.zone = A ∨ m.zone = Zone.T → ∀ o, 1/2 < m.r o
  early : Earlier m.zone → ∀ o, m.pos o ∈ Ioo (s.g.start o) (s.x o)
  late : Later m.zone → ∀ o, m.pos o ∈ Ioo (s.x o) (s.g.stop o)
  first : m.zone = U → ∀ o, m.pos o ∈ Ioo (s.d o - 1) (s.g.start o)
  last : m.zone = V → ∀ o, m.pos o ∈ Ioo (s.g.stop o) (s.d o)

def Before (m n : Mark T) := ∀ o, m.r o < n.r o

def Joint (s : Cut γ T) (u : Reading) :=
  ∃ l : List (Mark T), u.map Prod.fst = l.map Mark.zone ∧
    (∀ m ∈ l, On s m) ∧ l.Pairwise Before

variable {s : Cut γ T} {m n : Mark T}

theorem Cut.first (s : Cut γ T) (o : T) :
    Behind γ (Icc (s.g.start o) (s.x o)) (s.g.P o) := by
  have sub := Icc_subset_Icc (le_refl (s.g.start o)) (s.mid.mem o).2
  exact angle_behind (s.mid.mem o).1 (fun _ h => s.g.off o _ (sub h))
    ((s.g.ct o).mono sub) (fun _ h => s.g.lift o _ (sub h)) (s.up o)

theorem Cut.last (s : Cut γ T) (o : T) :
    Behind γ (Icc (s.x o) (s.g.stop o)) (s.g.P o) := by
  have sub := Icc_subset_Icc (s.mid.mem o).1 (le_refl (s.g.stop o))
  exact angle_behind (s.mid.mem o).2 (fun _ h => s.g.off o _ (sub h))
    ((s.g.ct o).mono sub) (fun _ h => s.g.lift o _ (sub h)) (s.down o)

theorem On.smaller (q : On s n) (o : T) {J : Set ℝ} (h : Behind γ J (s.g.P o))
    (a : n.pos o ∈ J) {r : ℝ} (l : 0 < r) (u : r < n.r o) :
    Behind γ J (s.g.P o + (r:ℂ) * (s.g.D o - s.g.P o)) := by
  have e := (q.rad o).1
  have c : r / n.r o ∈ Ioo (0:ℝ) 1 := ⟨div_pos l e,(div_lt_one e).mpr u⟩
  convert h.segment a c using 1
  rw [q.atRay,add_sub_cancel_left,Complex.ofReal_div,← mul_assoc,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr e.ne')]

theorem On.central (q : On s n) (e : n.zone = A ∨ n.zone = Zone.T)
    (o : T) {J : Set ℝ} (h : Behind γ J (s.g.P o)) (a : n.pos o ∈ J) :
    Behind γ J (γ (s.x o)) := by
  obtain ⟨r,hr,f,eq⟩ := s.mid.ray o
  simp only [if_true] at f
  rw [eq]
  exact q.smaller o h a hr.1 (f.trans (q.high e o))

theorem On.inner (p : On s m) (q : On s n) (lt : Before m n)
    (o : T) {J : Set ℝ} (h : Behind γ J (s.g.P o)) (a : n.pos o ∈ J) :
    Behind γ J (γ (m.pos o)) := by
  rw [p.atRay]
  exact q.smaller o h a (p.rad o).1 (lt o)

end SquarePeg.RadialWord
