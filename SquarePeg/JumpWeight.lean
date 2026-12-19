import SquarePeg.JumpExtension
import SquarePeg.ClopenSupport

/-!
# Compatible integer weights on clopens of the full zero locus

Only the prescribed jump on the chosen clopen is used. The charged
part may be strictly smaller than this clopen. This formulation
permits both orders of crossing and arbitrary cancellation.
-/
noncomputable section
namespace SquarePeg.LocalDegree
open Set

variable {X Y : Type*} [MetricSpace X] [NormalSpace X] [PreconnectedSpace X]
    [MetricSpace Y] [NormalSpace Y] [PreconnectedSpace Y] {r : X → ℝ} {s : Y → ℝ}

structure Test (r : X → ℝ) where
  cont : Continuous r
  lifts : Liftable X
  j : Zeros r → ℤ
  cj : Continuous j
  p : X
  q : X

namespace Test
variable (t : Test r) (u : Test s)

def piece (U : Set (Zeros r)) (h : IsClopen U) : Potential r :=
  (t.lifts.realize t.cont (h.continuous_indicator t.cj)).choose

omit [PreconnectedSpace X] in
theorem prescribed (U : Set (Zeros r)) (h : IsClopen U) (z : Zeros r) :
    (t.piece U h).jump z = U.indicator t.j z :=
  (t.lifts.realize t.cont (h.continuous_indicator t.cj)).choose_spec z

def count (U : Set (Zeros r)) : ℤ := by
  classical
  exact if h : IsClopen U then (t.piece U h).index t.p t.q else 0

theorem evaluate {U : Set (Zeros r)} (h : IsClopen U)
    (P : Potential r) (hj : ∀ z, P.jump z = U.indicator t.j z) :
    t.count U = P.index t.p t.q := by
  rw [count,dif_pos h]
  exact Potential.unique _ _ t.cont _ _ fun z => (t.prescribed U h z).trans (hj z).symm

theorem off {U : Set (Zeros r)} (h : IsClopen U)
    {S : Set X} (hs : IsPreconnected S) (hp : t.p ∈ S) (hq : t.q ∈ S)
    (hz : ∀ z : Zeros r, z.val ∈ S → z ∈ U → t.j z = 0) : t.count U = 0 := by
  rw [t.evaluate h _ (t.prescribed _ h)]
  apply Potential.index_zero _ t.cont hs hp hq
  intro z m
  rw [t.prescribed]
  by_cases v : z ∈ U
  · exact (indicator_of_mem v t.j).trans (hz z m v)
  exact indicator_of_notMem v t.j

theorem disjoint_add {V W : Set (Zeros r)} (v : IsClopen V) (w : IsClopen W)
    (d : Disjoint V W) : t.count (V ∪ W) = t.count V + t.count W := by
  rw [t.evaluate v _ (t.prescribed _ v),t.evaluate w _ (t.prescribed _ w),
      ← Potential.index_add]
  apply t.evaluate (v.union w)
  intro z
  have e : ((t.piece V v).add (t.piece W w)).jump z =
      (t.piece V v).jump z + (t.piece W w).jump z := by
    simp only [Potential.add, Potential.jump]
    omega
  rw [e,t.prescribed,t.prescribed]
  by_cases x : z ∈ V
  · simp [x, disjoint_left.mp d x]
  by_cases y : z ∈ W
  · simp [x,y,show z ∈ V ∪ W from .inr y]
  simp [x,y,show z ∉ V ∪ W from fun h => y (h.resolve_left x)]

def weight : Weight (Zeros r) ℤ where
  val := t.count
  empty := t.off isClopen_empty isPreconnected_univ (mem_univ _) (mem_univ _)
    (fun _ _ h => h.elim)
  add := fun _ _ => t.disjoint_add

theorem total (P : Potential r) (hj : ∀ z, P.jump z = t.j z) :
    t.weight.val univ = P.index t.p t.q :=
  t.evaluate isClopen_univ P (by simpa using hj)

theorem compatible (f : X → Y) (c : Continuous f) (e : ∀ x, s (f x) = r x)
    (p : f t.p = u.p) (q : f t.q = u.q)
    (g : Zeros r → Zeros s) (cg : Continuous g) (ge : ∀ z, (g z).val = f z.val)
    (j : ∀ z, u.j (g z) = t.j z) (U : Set (Zeros s)) (h : IsClopen U) :
    u.weight.val U = t.weight.val (g ⁻¹' U) := by
  let L := u.piece U h
  let P : Potential r := ⟨L.neg ∘ f,L.pos ∘ f,
    L.cn.comp c.continuousOn (fun x hx => (e x).trans_le hx),
    L.cp.comp c.continuousOn (fun x hx => le_trans hx (e x).ge)⟩
  have he (z : Zeros r) : P.jump z = (g ⁻¹' U).indicator t.j z := by
    calc
      P.jump z = L.jump (g z) := by simp [Potential.jump, P, ge]
      _ = U.indicator u.j (g z) := u.prescribed U h _
      _ = _ := by
        by_cases a : g z ∈ U
        · simp [a, show z ∈ g ⁻¹' U from a, j]
        simp [a, show z ∉ g ⁻¹' U from a]
  change u.count U = t.count _
  rw [t.evaluate (h.preimage cg) P he,u.evaluate h L (u.prescribed _ h),← p,← q]
  simp [Potential.index,Potential.value,P,e]

end Test
end SquarePeg.LocalDegree
