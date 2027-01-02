import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A restriction from the branched cover of two crossing sheets

This module checks the integer bounds once the braid data, Euler
characteristic and slice inequality are supplied. The incoming
multiplicity is h, the total outgoing strand count is R and their
total writhe is W. The two coordinates have common cover order n.
-/
namespace SquarePeg.PegScale.Node

def liftWrithe (h W n : ℤ) := (h*n)*(h*n-1) + n^2 * W

def liftStrands (h R n : ℤ) := h*n + n*R - 1

def sliceTest (h R W D n : ℤ) : Prop :=
  liftWrithe h W n - liftStrands h R n ≤ n^2 * D - 1

theorem expand (h R W n : ℤ) :
    liftWrithe h W n - liftStrands h R n =
    n^2*(h^2+W) - n*(2*h+R) + 1 := by
  unfold liftWrithe liftStrands
  ring

theorem cover_bound {h R W D n : ℤ} (pn : 0 < n) (size : 2*h+R ≤ n)
    (test : sliceTest h R W D n) : h^2+W ≤ D := by
  unfold sliceTest at test
  rw [expand] at test
  by_contra! q
  have b := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt q) (sq_nonneg n)
  have c := mul_le_mul_of_nonneg_left size pn.le
  linarith

theorem incompatible {h R W D n : ℤ} (pn : 0 < n) (size : 2*h+R ≤ n)
    (pr : 0 < R) (adj : D = h^2+W-R) : ¬sliceTest h R W D n := by
  intro s
  linarith [cover_bound pn size s]

theorem obstruction {h R W D : ℤ} (pr : 0 < R) (adj : D = h^2+W-R)
    (covers : ∀ k : ℤ, ∃ n > k, sliceTest h R W D n) : False := by
  obtain ⟨n,u,s⟩ := covers (max 0 (2*h+R))
  exact incompatible ((le_max_left _ _).trans_lt u) ((le_max_right _ _).trans u.le)
    pr adj s

end SquarePeg.PegScale.Node
