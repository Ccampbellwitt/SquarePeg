import SquarePeg.JointBoundary
import SquarePeg.PhysicalCells

/-! The three-equation cubical index. Its definition uses just the
original two base residuals, the determinant and an isolating function
on the physical cube. No rim index or precomputed weights occur in it. -/
noncomputable section
namespace SquarePeg.JointGrid
open Set Filter Real LocalDegree FoldTransport PhysicalSideIndex
  DiagonalFibers JointSlice JointBoundary PhysicalCells
open scoped unitInterval

variable {D : Collar} {H : Kept D × I → ℝ} {U : Set (Zeros H)}

/-- Angular circulation of each base cell, times the signed change
of the positive determinant test down its selected marker column. -/
def sample (D : Collar) (h b : Window × I → ℝ) (n : ℕ) : ℝ :=
  grid D (fun x => column h b x n) n / (2 * π)

def HasDegree (D : Collar) (h b : Window × I → ℝ) (j : ℤ) :=
  ∀ᶠ n : ℕ in atTop, sample D h b n = (j : ℝ)

theorem unique {h b : Window × I → ℝ} {j k : ℤ} (a : HasDegree D h b j)
    (c : HasDegree D h b k) : j = k := by
  obtain ⟨_,p,q⟩ := (Filter.Eventually.and a c).exists
  exact Int.cast_injective (p.symm.trans q : (j:ℝ) = (k:ℝ))

theorem product (ch : Continuous H) (cl : IsClopen U)
    (ends : ∀ x ∈ U, x.val.2 ≠ 0 ∧ x.val.2 ≠ 1)
    (B : JointBoundary.Gate U) {h : Window × I → ℝ} (c : Continuous h)
    (same : ∀ z : Kept D, ∀ t, h (z.val.val,t) = H (z,t))
    (L : Label D) (agree : ∀ z : Kept D, D.g z.val.val = 0 → L.m z = mass ch z U) :
    HasDegree D h B.b L.index := by
  have cells := physical_cells L (fun n x => column h B.b x n) (by
    intro z hz
    rw [agree z hz]
    exact gate_column ch cl ends B c same z hz)
  unfold HasDegree
  filter_upwards [cells] with n e
  unfold sample
  rw [e,mul_div_cancel_left₀ _ two_pi_pos.ne']

open JordanSide JordanCarrier ChartBundle

variable {γ : ℝ → ℂ} {A : ChartData γ} (w : JordanRows.Collar)
  {d : ℝ} {hd : 0 < d} {Y : Type*} [MetricSpace Y]

def determinant (γ : ℝ → ℂ) (x : Window × I) : ℝ :=
  let C := γ (w.c x.1)
  let B := γ (prior w x.1)
  let a := vertex w γ x.1
  let Q := B + C - a
  let X := γ (JordanRows.line (prior w x.1) (w.c x.1) x.2)
  (Q-a).re * (X-a).im - (Q-a).im * (X-a).re

theorem continuous_det (A : ChartData γ) : Continuous (determinant w γ) := by
  have a := A.cont
  have b := w.cc
  have c := prior_cont w
  have v := vertex_cont A w
  unfold determinant JordanRows.line
  fun_prop


variable {w} (T : Data A w hd Y) {V : Set Y}

abbrev Selector (V : Set Y) :=
  JointBoundary.Gate (inside A w hd (T.restrict V))

theorem selector_exists (v : IsClopen V) : Nonempty (Selector T V) :=
  JointBoundary.exists_gate (H_cont A w hd) (T.ic v)

/-- Every physical selector on the given clopen piece gives the same
eventual integer. In particular the gate can be chosen before the rows. -/
theorem jordan_degree (v : IsClopen V) (B : Selector T V) :
    HasDegree (inner A w hd) (determinant w γ) B.b (T.weight.val V) := by
  rw [T.value v]
  exact product (H_cont A w hd) (T.ic v) (fun z h => T.ei z h.1)
    B (continuous_det w A) (fun _ _ => rfl) (T.label v) (fun _ _ => rfl)

theorem both_rows (v : IsClopen V) (B : Selector T V) {j : ℤ}
    (e : HasDegree (inner A w hd) (determinant w γ) B.b j) :
    j = ((T.rows v).diagonal A).row ∧ j = ((T.rows v).lateral A).row := by
  rw [unique e (jordan_degree T v B),T.value v]
  exact T.compare v

/-- Support tested solely by positive samples on all sufficiently fine
meshes. Neither a total charge nor a transversal root is required. -/
def Supported (p : Y) :=
  ∀ N : Set Y, IsOpen N → connectedComponent p ⊆ N →
    ∃ V : Set Y, IsClopen V ∧ V ⊆ N ∧ ∃ B : Selector T V,
      ∀ᶠ n : ℕ in atTop, 0 < sample (inner A w hd) (determinant w γ) B.b n


theorem supported_iff (p : Y) : Supported T p ↔ AnglePassage.PositiveAt T.weight p := by
  constructor
  · intro hp N o sub
    obtain ⟨V,v,m,B,h⟩ := hp N o sub
    obtain ⟨_,a,b⟩ := (h.and (jordan_degree T v B)).exists
    rw [b] at a
    exact ⟨V,v,m,by exact_mod_cast a⟩
  intro hp N o sub
  obtain ⟨V,v,m,h⟩ := hp N o sub
  obtain ⟨B⟩ := selector_exists T v
  refine ⟨V,v,m,B,?_⟩
  have q := jordan_degree T v B
  unfold HasDegree at q
  filter_upwards [q] with n e
  rw [e]
  exact_mod_cast h

theorem prescribed {p : Y} (hp : Supported T p) :
    (connectedComponent p ∩ T.physical).Nonempty ∧
    (connectedComponent p ∩ T.rowImage (range (Data.dk (w := w) (γ := γ)))).Nonempty ∧
    (connectedComponent p ∩ T.rowImage (range (Data.sk (w := w) (γ := γ)))).Nonempty :=
  T.same_component ((supported_iff T p).mp hp)

end SquarePeg.JointGrid
