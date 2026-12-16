import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A trace obstruction for the two positive side crossings. The forward
blocks are y⁻¹x and yx⁻¹. Every backward block is xy⁻¹ or trivial in the
quotient used in the paper. Repeated blocks and arbitrary orders are allowed. -/

namespace SquarePeg.SideWord

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
abbrev Word := FreeGroup Bool

def x : Word := FreeGroup.of false
def y : Word := FreeGroup.of true

def upper : Word := y⁻¹ * x
def lower : Word := y * x⁻¹

def forward (w : List Bool) : Word :=
  (w.map fun b => if b then lower else upper).prod

def backward (n : ℕ) : Word := (x * y⁻¹) ^ n

private def X : Matˣ :=
  ⟨!![0, -1; 1, 1], !![1, 1; -1, 0],
    by rw [Matrix.one_fin_two, Matrix.mul_fin_two]; norm_num,
    by rw [Matrix.one_fin_two, Matrix.mul_fin_two]; norm_num⟩

private def Y : Matˣ :=
  ⟨!![0, -1; 1, 0], !![0, 1; -1, 0],
    by rw [Matrix.one_fin_two, Matrix.mul_fin_two]; norm_num,
    by rw [Matrix.one_fin_two, Matrix.mul_fin_two]; norm_num⟩

def rep : Word →* Matˣ := FreeGroup.lift fun b => if b then Y else X

def value (w : Word) : Mat := ↑(rep w)

theorem value_mul (u v : Word) : value (u * v) = value u * value v := by
  simp [value]

theorem value_upper : value upper = !![1, 1; 0, 1] := by
  simp only [value, upper, x, y, rep, map_mul, map_inv, FreeGroup.lift.of, Units.val_mul]
  change !![0, 1; -1, 0] * (!![0, -1; 1, 1] : Mat) = _
  norm_num [Matrix.mul_fin_two]

theorem value_lower : value lower = !![1, 0; 1, 1] := by
  simp only [value, lower, x, y, rep, map_mul, map_inv, FreeGroup.lift.of, Units.val_mul]
  change !![0, -1; 1, 0] * (!![1, 1; -1, 0] : Mat) = _
  norm_num [Matrix.mul_fin_two]

theorem value_backward (n : ℕ) : value (backward n) = !![1, 0; -(n : ℤ), 1] := by
  have step : value (x * y⁻¹) = !![1, 0; -1, 1] := by
    simp only [value, x, y, rep, map_mul, map_inv, FreeGroup.lift.of, Units.val_mul]
    change !![0, -1; 1, 1] * (!![0, 1; -1, 0] : Mat) = _
    norm_num [Matrix.mul_fin_two]
  induction n with
  | zero => simp [backward, value, Matrix.one_fin_two]
  | succ n ih =>
    unfold backward at *
    rw [pow_succ, value_mul, ih, step, Matrix.mul_fin_two]
    simp [neg_add, sub_eq_add_neg, add_comm]

theorem trace_invariant {u v : Word} (h : IsConj u v) :
    (value u).trace = (value v).trace := by
  obtain ⟨z, rfl⟩ := isConj_iff.mp h
  rw [value_mul, Matrix.trace_mul_comm, value_mul, ← mul_assoc,
    ← value_mul, inv_mul_cancel]
  simp [value]

/-- Every ordered pair of unlike shears contributes at least one to
the trace, even when the expanded word has long constant runs. -/
theorem growth (w : List Bool) :
    let m := value (forward w)
    1 ≤ m 0 0 ∧ 1 ≤ m 1 1 ∧
    (w.count false : ℤ) ≤ m 0 1 ∧ (w.count true : ℤ) ≤ m 1 0 ∧
    2 + (w.count false : ℤ) * (w.count true : ℤ) ≤ m.trace := by
  induction w with
  | nil => norm_num [forward, value, Matrix.trace_fin_two]
  | cons b w ih =>
    dsimp only at ih ⊢
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ih
    rw [Matrix.trace_fin_two] at h₅
    have ha : 0 ≤ (w.count false : ℤ) := Int.ofNat_nonneg _
    have hb : 0 ≤ (w.count true : ℤ) := Int.ofNat_nonneg _
    have step : forward (b :: w) = (if b then lower else upper) * forward w := by
      simp [forward]
    rw [step, value_mul, Matrix.trace_fin_two]
    cases b <;>
      simp [value_upper, value_lower, Matrix.mul_apply, Fin.sum_univ_two, List.count_cons] <;>
      constructor <;> repeat' first | constructor | linarith

/-- No mixed forward word can be freely homotopic to a backward power. -/
theorem obstruction (w : List Bool) (n : ℕ) (p : false ∈ w) (q : true ∈ w) :
    ¬ IsConj (forward w) (backward n) := by
  intro h
  have he := trace_invariant h
  rw [value_backward, Matrix.trace_fin_two] at he
  have hb := (growth w).2.2.2.2
  rw [Matrix.trace_fin_two, he, Matrix.trace_fin_two] at hb
  have hp : 0 < (w.count false : ℤ) := by exact_mod_cast List.count_pos_iff.mpr p
  have hq : 0 < (w.count true : ℤ) := by exact_mod_cast List.count_pos_iff.mpr q
  simp at hb
  exact (not_lt.mpr hb) (mul_pos hp hq)

end SquarePeg.SideWord
